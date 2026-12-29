using System;
using System.Drawing;
using System.IO;
using Cosmos.Kernel.System.FileSystem;
using Cosmos.Kernel.System.FileSystem.Fat;
using Cosmos.Kernel.System.Storage;
using System.Threading;
using Cosmos.Kernel.System.Graphics;
using Cosmos.Kernel.System.Graphics.Fonts;
using Cosmos.Kernel.System.Input;
using Sys = Cosmos.Kernel.System;

namespace MyOS
{
    public class Kernel : Sys.Kernel
    {
        private const int Bar = 40, W = 420, H = 320, Title = 32;
        private static readonly string[] Apps = { "Notepad", "Calc", "Paint", "Web", "Cmd", "Clock", "Settings", "Snake", "Delver", "Files" };
        private static readonly Color[] Walls = { Color.FromArgb(30, 60, 114), Color.FromArgb(0, 105, 110), Color.FromArgb(35, 37, 46), Color.FromArgb(90, 40, 120) };
        private static readonly Color[] IconColours =
            { Color.Goldenrod, Color.SeaGreen, Color.Crimson, Color.RoyalBlue, Color.DimGray,
              Color.DarkOrange, Color.SlateGray, Color.ForestGreen, Color.Sienna, Color.DarkCyan };
        private int _mode, _wall, _frame; // mode: 0 desktop, 1 phone, 2 tablet

        private string _command = "";
        private readonly System.Collections.Generic.List<string> _term = new() { "Type help" };
        private readonly System.Diagnostics.Stopwatch _watch = new();

        // Snake lives on a 26 x 18 grid; the head is the last item
        private readonly System.Collections.Generic.List<Point> _snake = new();
        private readonly Random _random = new();
        private Point _food, _dir;
        private bool _dead;

        // Sky Delver: 0 air, 1 moss, 2 clay, 3 slate, 4 glowshard
        private const int Wide = 26, High = 15;
        private static readonly Color[] Blocks =
            { Color.LightSkyBlue, Color.MediumAquamarine, Color.Sienna, Color.SlateGray, Color.Gold };
        private readonly int[,] _world = new int[Wide, High];
        private readonly int[] _bag = new int[5];
        private int _px, _py, _jump, _pick = 1;
        private bool _wasRight, _placing;
        private static readonly string[] Keys = { "789/", "456*", "123-", "C0=+" };

        private Canvas _screen, _paint;
        private Font _font;

        // The web window is bigger than the others
        private const int Rows = 13;
        private int Cols => (WinW - 16) / 16;
        private int WinW => _app == 3 && _mode != 1 ? 720 : W;
        private int WinH => _app == 3 ? 520 : _app == 6 ? 340 : _app == 8 ? 320 : _app == 0 && _running ? 520 : H;

        private readonly System.Collections.Generic.List<string> _lines = new();
        private readonly System.Collections.Generic.Stack<string> _history = new();
        private string _current = "";
        private int _scroll;
        private readonly System.Collections.Generic.List<string> _marks = new() { "http://example.com/" };
        private readonly System.Collections.Generic.List<string> _links = new();

        private int _app = -1; // -1 means no window is open
        private int _winX = 180, _winY = 80, _dragX, _dragY;
        private bool _menuOpen, _wasDown, _dragging, _painting;

        private string _note = "title My app\ncolour yellow\ntext Hello!\nbutton Tap me = It works";
        private bool _running; // true while an .eeoa app is showing
        private readonly System.Collections.Generic.Dictionary<string, string> _vars = new();
        private string _appColour = "";
        private string _section = "", _typing = ""; // current screen and active input box
        private bool _lastIf;
        private readonly System.Collections.Generic.Queue<string> _queue = new();
        private readonly System.Diagnostics.Stopwatch _delay = new();
        private int _waitSeconds;
        private readonly System.Diagnostics.Stopwatch _shown = new(); // time on this screen
        private string _reply = "";
        private Color _pageBack = Color.White, _pageInk = Color.Black;
        private bool _disk; // true when the disk is mounted at /mnt
        private string _url = "http://example.com/";
        private string _status = "Type an address and press Enter";
        private string _calc = "0";
        private long _stored;
        private char _op;
        private bool _fresh = true;

        protected override void BeforeRun()
        {
            _screen = Canvas.GetFullScreen();
            _font = PCScreenFont.DefaultFont;
            _paint = new Canvas(W, H - Title);
            _paint.Clear(Color.White);
            MouseManager.SetScreenSize(_screen.Width, _screen.Height);

            NewGame();
            NewWorld();
            MountDisk();
            AddStarterApps();
            StartAnimation();
            Sound("start");

            // Ask the network for an IP address
            var dhcp = new Cosmos.Kernel.System.Network.DhcpClient();
            if (dhcp.SendDiscoverPacket() == -1) _status = "No network (DHCP timed out)";
        }

        protected override void Run()
        {
            if (_mode != 0)
            {
                // Phone and tablet apps sit in the middle of the screen
                _winX = ((int)_screen.Width - WinW) / 2;
                _winY = 40;
            }
            HandleKeyboard();
            HandleMouse();
            if (_app == 7 && ++_frame % 9 == 0) MoveSnake();
            if (_app == 8) UpdateDelver();
            if (_app == 9 && _lastApp != 9) RefreshFiles();
            _lastApp = _app;
            if (_running && _queue.Count > 0) RunQueue();
            if (_app == 3 && MouseManager.ScrollDelta != 0) Scroll(MouseManager.ScrollDelta > 0 ? 3 : -3);
            if (_app == 0 && !_running && MouseManager.ScrollDelta != 0)
                ScrollNote(MouseManager.ScrollDelta > 0 ? 3 : -3);
            MouseManager.ResetScrollDelta();
            Draw();
            Thread.Sleep(16);
        }

        private static int Mx => (int)MouseManager.X;
        private static int My => (int)MouseManager.Y;

        private static bool Inside(int x, int y, int w, int h) =>
            Mx >= x && Mx < x + w && My >= y && My < y + h;

        private void HandleKeyboard()
        {
            while (Console.KeyAvailable)
            {
                ConsoleKeyInfo key = Console.ReadKey(true);
                if (_app == 3) { TypeUrl(key); continue; }
                if (_app == 4) { TypeCommand(key); continue; }
                if (_app == 7) { Steer(key.Key); continue; }
                if (_app == 8) { DelverKey(key); continue; }
                if (_app != 0) continue;
                if (_running) { TypeEeoa(key); continue; }

                TypeNote(key);
            }
        }

        private const int NoteCols = 25, NoteRows = 8;
        private int _cursor, _noteTop;
        private readonly System.Collections.Generic.List<string> _files = new();
        private int _filePage, _askDelete = -1, _lastApp = -1;
        private bool _picking; // true while the list of saved apps is showing
        private readonly System.Collections.Generic.List<string> _saved = new();

        // Where each screen row of the note starts
        private System.Collections.Generic.List<int> NoteStarts()
        {
            var starts = new System.Collections.Generic.List<int> { 0 };
            int col = 0;
            for (int i = 0; i < _note.Length; i++)
            {
                if (_note[i] == '\n') { starts.Add(i + 1); col = 0; continue; }
                if (col == NoteCols) { starts.Add(i); col = 0; }
                col++;
            }
            return starts;
        }

        private static int RowOf(System.Collections.Generic.List<int> starts, int position)
        {
            int row = starts.Count - 1;
            while (row > 0 && starts[row] > position) row--;
            return row;
        }

        // Put the cursor on a given row and column, as near as the text allows
        private void MoveTo(System.Collections.Generic.List<int> starts, int row, int col)
        {
            row = Math.Max(0, Math.Min(row, starts.Count - 1));
            int end = row + 1 < starts.Count ? starts[row + 1] - 1 : _note.Length;
            _cursor = Math.Min(starts[row] + Math.Max(col, 0), end);
        }

        private void ScrollNote(int amount)
        {
            int last = Math.Max(0, NoteStarts().Count - NoteRows);
            _noteTop = Math.Max(0, Math.Min(_noteTop + amount, last));
        }

        private void TypeNote(ConsoleKeyInfo key)
        {
            _reply = "";
            _picking = false;
            _cursor = Math.Min(_cursor, _note.Length);
            var starts = NoteStarts();
            int row = RowOf(starts, _cursor), col = _cursor - starts[row];

            if (key.Key == ConsoleKey.LeftArrow) _cursor = Math.Max(0, _cursor - 1);
            else if (key.Key == ConsoleKey.RightArrow) _cursor = Math.Min(_note.Length, _cursor + 1);
            else if (key.Key == ConsoleKey.UpArrow) MoveTo(starts, row - 1, col);
            else if (key.Key == ConsoleKey.DownArrow) MoveTo(starts, row + 1, col);
            else if (key.Key == ConsoleKey.PageUp) MoveTo(starts, row - NoteRows, col);
            else if (key.Key == ConsoleKey.PageDown) MoveTo(starts, row + NoteRows, col);
            else if (key.Key == ConsoleKey.Home) MoveTo(starts, row, 0);
            else if (key.Key == ConsoleKey.End) MoveTo(starts, row, NoteCols);
            else if (key.Key == ConsoleKey.Backspace)
            {
                if (_cursor > 0) { _note = _note.Remove(_cursor - 1, 1); _cursor--; }
            }
            else if (key.Key == ConsoleKey.Delete)
            {
                if (_cursor < _note.Length) _note = _note.Remove(_cursor, 1);
            }
            else if (_note.Length < 1000 && (key.Key == ConsoleKey.Enter || !char.IsControl(key.KeyChar)))
            {
                string typed = key.Key == ConsoleKey.Enter ? "\n" : key.KeyChar.ToString();
                _note = _note.Insert(_cursor, typed);
                _cursor++;
            }

            // Scroll so the cursor stays on screen
            row = RowOf(NoteStarts(), _cursor);
            if (row < _noteTop) _noteTop = row;
            if (row >= _noteTop + NoteRows) _noteTop = row - NoteRows + 1;
        }

        // Click in the text to move the cursor there
        private void ClickNote()
        {
            if (My < _winY + Title || My >= _winY + Title + NoteRows * 32) return;
            MoveTo(NoteStarts(), _noteTop + (My - _winY - Title) / 32, (Mx - _winX - 8 + 8) / 16);
        }

        private void DrawNote()
        {
            var starts = NoteStarts();
            _cursor = Math.Min(_cursor, _note.Length);
            _noteTop = Math.Max(0, Math.Min(_noteTop, starts.Count - 1));

            for (int i = 0; i < NoteRows && _noteTop + i < starts.Count; i++)
            {
                int row = _noteTop + i;
                int end = row + 1 < starts.Count ? starts[row + 1] : _note.Length;
                string line = _note.Substring(starts[row], end - starts[row]).Replace("\n", "");
                Text(line, _winX + 8, _winY + Title + i * 32, Color.Black);
            }

            int cursorRow = RowOf(starts, _cursor);
            if (cursorRow >= _noteTop && cursorRow < _noteTop + NoteRows)
                Box(Color.Blue, _winX + 8 + (_cursor - starts[cursorRow]) * 16,
                    _winY + Title + (cursorRow - _noteTop) * 32 + 2, 2, 28);
        }

        private void TypeUrl(ConsoleKeyInfo key)
        {
            bool box = _focus >= 0 && _focus < _fields.Count;
            if (box && key.Key == ConsoleKey.Enter) Submit(_fields[_focus].Form);
            else if (box && key.Key == ConsoleKey.Backspace)
            {
                string t = _fields[_focus].Text;
                if (t.Length > 0) _fields[_focus].Text = t.Substring(0, t.Length - 1);
            }
            else if (box && !char.IsControl(key.KeyChar)) _fields[_focus].Text += key.KeyChar;
            else if (key.Key == ConsoleKey.Enter) Go(_url);
            else if (key.Key == ConsoleKey.UpArrow) Scroll(-1);
            else if (key.Key == ConsoleKey.DownArrow) Scroll(1);
            else if (key.Key == ConsoleKey.Backspace)
            {
                if (_url.Length > 0) _url = _url.Substring(0, _url.Length - 1);
            }
            else if (!char.IsControl(key.KeyChar)) _url += key.KeyChar;
        }

        private void Scroll(int amount) =>
            _scroll = Math.Max(0, Math.Min(_scroll + amount, _lines.Count - Rows));

        private void ClickWeb()
        {
            int y = _winY + Title;
            if (Inside(_winX + 164, y, WinW - 224, 40)) _focus = -1;
            int bottom = _winY + WinH - 32;
            if (Inside(_winX + WinW - 168, bottom, 72, 32) && _current != "")
            {
                if (!_marks.Contains(_current)) _marks.Add(_current);
                _status = Save("marks.txt", string.Join("\n", _marks)) ? "Saved" : "Kept";
            }
            else if (Inside(_winX + WinW - 88, bottom, 88, 32)) ShowMarks();
            else if (Inside(_winX, y, 80, 40) && _history.Count > 0) Load(_history.Pop());
            else if (Inside(_winX + 80, y, 80, 40)) Go("http://example.com/");
            else if (Inside(_winX + WinW - 56, y, 56, 40)) Go(_url);
            else if (Inside(_winX + 8, y + 40, Cols * 16, Rows * 32))
                ClickRow(_scroll + (My - y - 40) / 32);
        }

        // The bookmark list reuses the clickable link numbers
        private void ShowMarks()
        {
            _links.Clear();
            _links.AddRange(_marks);
            _focus = -1;
            ReadCss("");
            _lines.Clear();
            _scroll = 0;
            _lines.Add("Bookmarks (click one)");
            for (int i = 0; i < _marks.Count; i++)
                _lines.Add("\u0001L" + i + "|" + _marks[i].Replace("https://", "").Replace("http://", ""));
            _status = _marks.Count + " saved";
        }

        private void ClickRow(int row)
        {
            _focus = -1;
            if (row >= _lines.Count || !_lines[row].StartsWith("\u0001")) return;
            string line = _lines[row];
            char kind = line[1];
            if (!int.TryParse(line.Substring(2, line.IndexOf('|') - 2), out int id)) return;

            if (kind == 'I') _focus = id;
            else if (kind == 'S') Submit(id);
            else Follow(_links[id]);
        }

        private void Follow(string link)
        {
            try
            {
                Go(link.Contains("://") ? link : new Uri(new Uri(_current), link).ToString());
            }
            catch (Exception)
            {
                _status = "That link cannot be opened";
            }
        }

        // Send a form by putting its text boxes on the end of the address
        private void Submit(int form)
        {
            if (form < 0) { _status = "Not part of a form"; return; }
            if (_posts[form]) { _status = "POST forms do not work"; return; }

            string query = "";
            foreach (Field f in _fields)
                if (f.Form == form && f.Name != "")
                    query += (query == "" ? "?" : "&") + Uri.EscapeDataString(f.Name)
                             + "=" + Uri.EscapeDataString(f.Text);

            string action = _actions[form] == "" ? _current : _actions[form];
            int mark = action.IndexOf('?');
            if (mark >= 0) action = action.Substring(0, mark);
            Follow(action + query);
        }

        // Visit a new address and remember the old one for Back
        private void Go(string url)
        {
            if (!url.Contains("://")) url = "http://" + url;
            if (_current != "" && _current != url) _history.Push(_current);
            Load(url);
        }

        private void Load(string url)
        {
            _url = url;
            _status = "Loading...";
            Draw();
            try
            {
                using var client = new Cosmos.Network.Http.HttpClient { Timeout = TimeSpan.FromSeconds(15) };

                // Follow up to 5 redirects
                for (int hop = 0; hop < 5; hop++)
                {
                    using var response = client.Get(_url);
                    int status = (int)response.StatusCode;

                    if (status < 300 || status >= 400)
                    {
                        _current = _url;
                        _links.Clear();
                        string html = response.Content.ReadAsString();
                        ReadCss(html);
                        ShowText(ToText(html));
                        _status = "Status " + status + " - click a button to open";
                        return;
                    }

                    string next = "";
                    foreach (var value in response.Headers.GetValues("Location")) next = value;
                    _url = next.StartsWith("http") ? next : new Uri(new Uri(_url), next).ToString();
                }
                _status = "Too many redirects";
            }
            catch (Exception e)
            {
                while (e.InnerException != null) e = e.InnerException;
                _links.Clear();
                ReadCss("");
                ShowText(e.GetType().Name + ": " + e.Message);
                _status = "Could not load the page";
                Sound("error");
            }
        }

        private class Field
        {
            public int Form;
            public string Name = "", Text = "";
        }
        private readonly System.Collections.Generic.List<Field> _fields = new();
        private readonly System.Collections.Generic.List<string> _actions = new(); // one per form
        private readonly System.Collections.Generic.List<bool> _posts = new();
        private int _focus = -1; // the text box being typed in, or -1 for the address bar

        private static string Decode(string t) =>
            t.Replace("&nbsp;", " ").Replace("&lt;", "<").Replace("&gt;", ">")
             .Replace("&quot;", "\"").Replace("&#39;", "'").Replace("&amp;", "&");

        // Reads name="value", name='value' or name=value from inside a tag
        private static string Attr(string tag, string name)
        {
            string low = tag.ToLower();
            int at = low.IndexOf(" " + name + "=");
            if (at < 0) return "";
            int start = at + name.Length + 2;
            if (start >= tag.Length) return "";

            char quote = tag[start];
            bool quoted = quote == '"' || quote == '\'';
            if (quoted) start++;
            int end = start;
            while (end < tag.Length && (quoted ? tag[end] != quote : !char.IsWhiteSpace(tag[end]))) end++;
            return Decode(tag.Substring(start, end - start));
        }

        // The words between a tag and its closing tag
        private static string Inner(string html, ref int i, string closing)
        {
            int end = html.IndexOf(closing, i + 1, StringComparison.OrdinalIgnoreCase);
            if (end < 0) return "";
            var words = new System.Text.StringBuilder();
            bool inTag = false;
            for (int j = i + 1; j < end; j++)
            {
                char c = html[j];
                if (c == '<') inTag = true;
                else if (c == '>') inTag = false;
                else if (!inTag) words.Append(char.IsWhiteSpace(c) ? ' ' : c);
            }
            i = end + closing.Length - 1;
            return Decode(words.ToString()).Trim();
        }

        private string ToText(string html)
        {
            var result = new System.Text.StringBuilder();
            _links.Clear();
            _fields.Clear();
            _actions.Clear();
            _posts.Clear();
            int form = -1;
            string skip = null;
            bool space = false;

            void NewLine()
            {
                if (result.Length > 0 && result[result.Length - 1] != '\n') result.Append('\n');
                space = false;
            }
            void Row(char kind, int id, string label)
            {
                NewLine();
                result.Append("\u0001" + kind + id + "|" + label + "\n");
            }

            for (int i = 0; i < html.Length && result.Length < 20000; i++)
            {
                char c = html[i];
                if (c == '<')
                {
                    int end = html.IndexOf('>', i);
                    if (end < 0) break;
                    string raw = html.Substring(i + 1, end - i - 1).Replace('\n', ' ').Replace('\r', ' ').Replace('\t', ' ');
                    string name = raw.ToLower().Split(' ')[0];
                    i = end;

                    if (skip != null) { if (name == "/" + skip) skip = null; }
                    else if (name == "script" || name == "style") skip = name;
                    else if (name == "a" && Attr(raw, "href") != "")
                    {
                        _links.Add(Attr(raw, "href"));
                        string label = Inner(html, ref i, "</a>");
                        Row('L', _links.Count - 1, label == "" ? "link" : label);
                    }
                    else if (name == "form")
                    {
                        _actions.Add(Attr(raw, "action"));
                        _posts.Add(Attr(raw, "method").ToLower() == "post");
                        form = _actions.Count - 1;
                    }
                    else if (name == "/form") form = -1;
                    else if (name == "input")
                    {
                        string type = Attr(raw, "type").ToLower();
                        string value = Attr(raw, "value");
                        if (type == "submit") Row('S', form, value == "" ? "Submit" : value);
                        else if (type == "" || type == "text" || type == "search" || type == "hidden")
                        {
                            _fields.Add(new Field { Form = form, Name = Attr(raw, "name"), Text = value });
                            if (type != "hidden") Row('I', _fields.Count - 1, "");
                        }
                    }
                    else if (name == "button")
                    {
                        string label = Inner(html, ref i, "</button>");
                        if (form >= 0) Row('S', form, label == "" ? "Submit" : label);
                    }
                    else if (name is "p" or "/p" or "br" or "br/" or "div" or "/div" or "li"
                             or "h1" or "/h1" or "h2" or "/h2" or "tr" or "/title") NewLine();
                    else space = true;
                }
                else if (skip != null) continue;
                else if (char.IsWhiteSpace(c)) space = true;
                else
                {
                    if (space && result.Length > 0 && result[result.Length - 1] != '\n') result.Append(' ');
                    result.Append(c);
                    space = false;
                }
            }
            return Decode(result.ToString());
        }

        // Wrap whole words to the width of the window
        private void ShowText(string text)
        {
            _lines.Clear();
            _scroll = 0;
            _focus = -1;
            foreach (string paragraph in text.Split('\n'))
            {
                if (paragraph.StartsWith("\u0001")) { _lines.Add(paragraph); continue; }
                string line = "";
                foreach (string word in paragraph.Split(' '))
                {
                    string w = word;
                    if (line.Length > 0 && line.Length + 1 + w.Length > Cols) { _lines.Add(line); line = ""; }
                    while (w.Length > Cols) { _lines.Add(w.Substring(0, Cols)); w = w.Substring(Cols); }
                    line += (line.Length > 0 ? " " : "") + w;
                }
                _lines.Add(line);
            }
        }

        private void HandleMouse()
        {
            bool down = MouseManager.LeftButton;
            bool clicked = down && !_wasDown;
            _wasDown = down;

            if (!down) { _dragging = false; _painting = false; }
            if (_dragging) { _winX = Mx - _dragX; _winY = My - _dragY; }
            if (_painting && Inside(_winX, _winY + Title, W, H - Title))
                _paint.DrawFilledCircle(Color.Blue, Mx - _winX, My - _winY - Title, 4);
            if (!clicked) return;

            int barY = (int)_screen.Height - Bar;

            if (_menuOpen)
            {
                int top = barY - (Apps.Length + 2) * 40;
                for (int i = 0; i < Apps.Length; i++)
                    if (Inside(0, top + i * 40, 200, 40)) _app = i;
                if (Inside(0, barY - 80, 200, 40)) Sys.Power.Reboot();
                if (Inside(0, barY - 40, 200, 40)) Sys.Power.Shutdown();
                _menuOpen = false;
                return;
            }

            if (_mode == 0 && Inside(0, barY, 100, Bar)) { _menuOpen = true; return; }
            if (_mode != 0 && My >= barY) { _app = -1; return; } // Home button

            // The window sits on top of the icons, so check it first
            if (_app >= 0 && Inside(_winX, _winY, WinW, WinH))
            {
                if (Inside(_winX + WinW - 32, _winY, 32, Title)) _app = -1;
                else if (_app == 0 && Inside(_winX + W - 120, _winY, 80, Title))
                {
                    _picking = false;
                    _running = !_running;
                    if (_running) StartEeoa();
                    else _reply = "";
                }
                else if (_app == 0 && Inside(_winX + W - 200, _winY, 72, Title))
                    SaveApp();
                else if (_app == 0 && Inside(_winX + W - 280, _winY, 72, Title))
                    ListApps();
                else if (_mode == 0 && Inside(_winX, _winY, WinW, Title))
                {
                    _dragging = true;
                    _dragX = Mx - _winX;
                    _dragY = My - _winY;
                }
                else if (_app == 0 && _running) ShowEeoa(true);
                else if (_app == 0 && _picking) PickApp();
                else if (_app == 0) ClickNote();
                else if (_app == 1) ClickCalc();
                else if (_app == 2) _painting = true;
                else if (_app == 3) ClickWeb();
                else if (_app == 5) ClickClock();
                else if (_app == 6) ClickSettings();
                else if (_app == 7) ClickSnake();
                else if (_app == 8) ClickDelver(_placing);
                else if (_app == 9) ClickFiles();
                return;
            }

            if (_mode != 0 && _app >= 0) return; // icons are hidden behind the app
            for (int i = 0; i < Apps.Length; i++)
            {
                Rectangle icon = Icon(i);
                if (Inside(icon.X, icon.Y, icon.Width, icon.Height)) _app = i;
            }
        }

        private void ClickCalc()
        {
            for (int r = 0; r < 4; r++)
                for (int c = 0; c < 4; c++)
                    if (Inside(_winX + c * 105, _winY + 96 + r * 56, 105, 56))
                        Press(Keys[r][c]);
        }

        private void Press(char k)
        {
            if (char.IsDigit(k))
            {
                if (_fresh) _calc = k.ToString();
                else if (_calc.Length < 9) _calc += k;
                _fresh = false;
                return;
            }

            if (k == 'C') { _calc = "0"; _op = '\0'; _fresh = true; return; }

            long value;
            if (!long.TryParse(_calc, out value)) value = 0;

            if (_op != '\0' && (!_fresh || k == '='))
            {
                if (_op == '+') value = _stored + value;
                if (_op == '-') value = _stored - value;
                if (_op == '*') value = _stored * value;
                if (_op == '/') value = value == 0 ? 0 : _stored / value;
                _calc = value.ToString();
            }

            _stored = value;
            _op = k == '=' ? '\0' : k;
            _fresh = true;
        }

        private Rectangle Icon(int i)
        {
            if (_mode == 0) return new Rectangle(20 + i / 4 * 150, 20 + i % 4 * 100, 140, 90);
            int columns = _mode == 1 ? 2 : 4;
            int left = ((int)_screen.Width - columns * 190) / 2;
            return new Rectangle(left + i % columns * 190 + 5, 40 + i / columns * 120, 180, 100);
        }

        private void TypeCommand(ConsoleKeyInfo key)
        {
            if (key.Key == ConsoleKey.Backspace)
            {
                if (_command.Length > 0) _command = _command.Substring(0, _command.Length - 1);
            }
            else if (key.Key == ConsoleKey.Enter) RunCommand();
            else if (!char.IsControl(key.KeyChar) && _command.Length < 22) _command += key.KeyChar;
        }

        private void RunCommand()
        {
            string[] parts = _command.Trim().Split(' ', 2);
            string arg = parts.Length > 1 ? parts[1] : "";
            _term.Add("> " + _command);
            _command = "";

            switch (parts[0].ToLower())
            {
                case "": break;
                case "help":
                    _term.Add("help ver echo time date");
                    _term.Add("cls open reboot shutdown");
                    _term.Add("dir save load del");
                    break;
                case "ver": _term.Add("Erono OS 1.0"); break;
                case "sound": TestSound(); break;
                case "dir":
                case "save":
                case "load":
                case "del":
                    FileCommand(parts[0].ToLower(), arg);
                    break;
                case "echo": _term.Add(arg); break;
                case "time": _term.Add(DateTime.Now.ToString("HH:mm:ss")); break;
                case "date": _term.Add(DateTime.Now.ToString("dd/MM/yyyy")); break;
                case "cls": _term.Clear(); break;
                case "open":
                    int found = Array.FindIndex(Apps, a => a.ToLower() == arg.ToLower());
                    if (found >= 0) _app = found; else _term.Add("No app called " + arg);
                    break;
                case "reboot": Sys.Power.Reboot(); break;
                case "shutdown": Sys.Power.Shutdown(); break;
                default: _term.Add("Unknown command"); Sound("error"); break;
            }
        }

        private void ClickClock()
        {
            if (Inside(_winX + 40, _winY + 200, 150, 48))
            {
                if (_watch.IsRunning) _watch.Stop(); else _watch.Start();
            }
            if (Inside(_winX + 230, _winY + 200, 150, 48)) _watch.Reset();
        }

        private void ClickSettings()
        {
            for (int i = 0; i < Walls.Length; i++)
                if (Inside(_winX + 20 + i * 100, _winY + 80, 80, 48)) _wall = i;
            for (int i = 0; i < 3; i++)
                if (Inside(_winX + 20, _winY + 160 + i * 52, 380, 44))
                {
                    _mode = i;
                    _menuOpen = false;
                    if (i == 0) { _winX = 320; _winY = 80; }
                }
        }

        private void NewGame()
        {
            _snake.Clear();
            _snake.Add(new Point(5, 9));
            _dir = new Point(1, 0);
            _food = new Point(15, 9);
            _dead = false;
        }

        private void Steer(ConsoleKey key)
        {
            if (_dead) { NewGame(); return; }
            if (key == ConsoleKey.UpArrow && _dir.Y == 0) _dir = new Point(0, -1);
            if (key == ConsoleKey.DownArrow && _dir.Y == 0) _dir = new Point(0, 1);
            if (key == ConsoleKey.LeftArrow && _dir.X == 0) _dir = new Point(-1, 0);
            if (key == ConsoleKey.RightArrow && _dir.X == 0) _dir = new Point(1, 0);
        }

        // Tap to turn towards the pointer (for phone and tablet)
        private void ClickSnake()
        {
            Point head = _snake[_snake.Count - 1];
            int dx = (Mx - _winX) / 16 - head.X, dy = (My - _winY - Title) / 16 - head.Y;
            if (_dir.X != 0) Steer(dy < 0 ? ConsoleKey.UpArrow : ConsoleKey.DownArrow);
            else Steer(dx < 0 ? ConsoleKey.LeftArrow : ConsoleKey.RightArrow);
        }

        private void MoveSnake()
        {
            if (_dead) return;
            Point head = _snake[_snake.Count - 1];
            var next = new Point(head.X + _dir.X, head.Y + _dir.Y);
            if (next.X < 0 || next.Y < 0 || next.X >= 26 || next.Y >= 18 || _snake.Contains(next))
            {
                _dead = true;
                Sound("error");
                return;
            }
            _snake.Add(next);
            if (next == _food) _food = new Point(_random.Next(26), _random.Next(18));
            else _snake.RemoveAt(0);
        }

        private void NewWorld()
        {
            Array.Clear(_bag, 0, _bag.Length);
            for (int x = 0; x < Wide; x++)
            {
                int ground = 7 + _random.Next(2);
                for (int y = 0; y < High; y++)
                {
                    if (y < ground) _world[x, y] = 0;
                    else if (y == ground) _world[x, y] = 1;
                    else if (y < ground + 3) _world[x, y] = 2;
                    else _world[x, y] = 3;
                }
            }
            // Hide 12 glowshards underground
            for (int placed = 0; placed < 12; )
            {
                int x = _random.Next(Wide), y = 10 + _random.Next(High - 10);
                if (_world[x, y] != 4) { _world[x, y] = 4; placed++; }
            }
            _px = 13;
            _py = 0;
        }

        private bool Open(int x, int y) =>
            x >= 0 && x < Wide && y >= 0 && y < High && _world[x, y] == 0;

        private void DelverKey(ConsoleKeyInfo key)
        {
            if (key.Key == ConsoleKey.LeftArrow && Open(_px - 1, _py)) _px--;
            if (key.Key == ConsoleKey.RightArrow && Open(_px + 1, _py)) _px++;
            if (key.Key == ConsoleKey.UpArrow && !Open(_px, _py + 1)) _jump = 2;
            if (key.KeyChar >= '1' && key.KeyChar <= '4') _pick = key.KeyChar - '0';
            if (key.KeyChar == 'n') NewWorld();
        }

        // Jumping and falling
        private void UpdateDelver()
        {
            bool right = MouseManager.RightButton;
            if (right && !_wasRight) ClickDelver(true);
            _wasRight = right;

            if (++_frame % 6 != 0) return;
            if (_jump > 0 && Open(_px, _py - 1)) { _py--; _jump--; }
            else
            {
                _jump = 0;
                if (Open(_px, _py + 1)) _py++;
            }
        }

        private void ClickDelver(bool place)
        {
            int localX = Mx - _winX, localY = My - _winY - Title;
            if (localX < 0 || localX >= Wide * 16 || localY < 0) return;

            // Bottom bar: pick a block, or switch between Dig and Place
            if (localY >= High * 16)
            {
                if (localX < 288) _pick = 1 + localX / 72;
                else _placing = !_placing;
                return;
            }

            int x = localX / 16, y = localY / 16;
            if (Math.Abs(x - _px) > 4 || Math.Abs(y - _py) > 4) return; // too far

            if (!place && _world[x, y] != 0)
            {
                _bag[_world[x, y]]++;
                _world[x, y] = 0;
            }
            else if (place && _world[x, y] == 0 && _bag[_pick] > 0 && !(x == _px && y == _py))
            {
                _world[x, y] = _pick;
                _bag[_pick]--;
            }
        }

        private void DrawDelver()
        {
            int top = _winY + Title;
            Box(Blocks[0], _winX, top, W, High * 16);
            for (int x = 0; x < Wide; x++)
                for (int y = 0; y < High; y++)
                    if (_world[x, y] != 0)
                        Box(Blocks[_world[x, y]], _winX + x * 16, top + y * 16, 15, 15);

            _screen.DrawFilledCircle(Color.Crimson, _winX + _px * 16 + 8, top + _py * 16 + 8, 7);

            Box(Color.Black, _winX, top + High * 16, W, 48);
            for (int i = 1; i <= 4; i++)
            {
                int x = _winX + (i - 1) * 72;
                if (i == _pick) Box(Color.White, x + 2, top + High * 16 + 6, 36, 36);
                Box(Blocks[i], x + 6, top + High * 16 + 10, 28, 28);
                Text(Math.Min(_bag[i], 99).ToString(), x + 40, top + High * 16 + 8, Color.White);
            }
            Text(_placing ? "Place" : "Dig", _winX + 312, top + High * 16 + 8, Color.Yellow);
            if (_bag[4] >= 10) Text("You win! Press N", _winX + 80, top + 32, Color.Black);
        }

        // Mount the disk, formatting it only if it is completely blank
        private void MountDisk()
        {
            try
            {
                foreach (var device in StorageManager.Devices)
                {
                    if (!device.Name.StartsWith("sata")) continue;

                    var fat = new FatFileSystemType(device);
                    if (!VfsManager.RegisterFileSystem("fat", fat)) return;

                    _disk = VfsManager.TryMount("fat", "", MountFlags.None, "/mnt", out _);
                    if (!_disk)
                    {
                        var first = new byte[(int)device.BlockSize];
                        device.ReadBlock(0, 1, first);
                        if (Array.TrueForAll(first, b => b == 0)
                            && VfsManager.TryFormat("fat", "", new FatFormatOptions { Type = FatType.Fat16 }))
                            _disk = VfsManager.TryMount("fat", "", MountFlags.None, "/mnt", out _);
                    }
                    break;
                }

                if (_disk && File.Exists("/mnt/note.txt")) _note = File.ReadAllText("/mnt/note.txt");
                if (_disk && File.Exists("/mnt/marks.txt"))
                {
                    _marks.Clear();
                    _marks.AddRange(File.ReadAllText("/mnt/marks.txt").Split('\n'));
                }
            }
            catch (Exception e)
            {
                _disk = false;
                _term.Add("Disk: " + e.Message);
            }
        }

        private bool Save(string name, string text)
        {
            if (!_disk) { Sound("error"); return false; }
            try
            {
                File.WriteAllText("/mnt/" + name, text);
                Sound("ok");
                return true;
            }
            catch (Exception)
            {
                Sound("error");
                return false;
            }
        }

        // dir, save name, load name, del name
        private void FileCommand(string command, string name)
        {
            if (!_disk) { _term.Add("No disk"); return; }
            try
            {
                if (command == "dir")
                {
                    foreach (string path in Directory.GetFiles("/mnt"))
                        _term.Add(Path.GetFileName(path));
                }
                else if (name == "") _term.Add("Give a file name");
                else if (command == "save")
                    _term.Add(Save(name, _note) ? "Saved " + name : "Save failed");
                else if (!File.Exists("/mnt/" + name)) _term.Add("No such file");
                else if (command == "del")
                {
                    File.Delete("/mnt/" + name);
                    _term.Add("Deleted " + name);
                }
                else
                {
                    _note = File.ReadAllText("/mnt/" + name).Replace("\r", "");
                    _running = false;
                    _app = 0;
                }
            }
            catch (Exception)
            {
                _term.Add("File error");
            }
        }

        // An arrow with a black edge; its tip is the click point
        private void DrawPointer()
        {
            for (int i = 0; i < 18; i++)
            {
                int w = i < 13 ? i + 1 : 5;
                int x = i < 13 ? Mx : Mx + 4;
                Box(Color.Black, x, My + i, w, 1);
                if (w > 2 && i != 12 && i != 17) Box(Color.White, x + 1, My + i, w - 2, 1);
            }
        }

        // Basic CSS only: the page's background and text colour from its body rule
        private void ReadCss(string html)
        {
            _pageBack = Color.White;
            _pageInk = Color.Black;

            string css = html.ToLower();
            int at = css.IndexOf("body{");
            if (at < 0) at = css.IndexOf("body {");
            if (at < 0) return;
            int open = css.IndexOf('{', at), close = css.IndexOf('}', at);
            if (close < open) return;

            foreach (string rule in css.Substring(open + 1, close - open - 1).Split(';'))
            {
                string[] pair = rule.Split(':', 2);
                if (pair.Length < 2) continue;
                string name = pair[0].Trim(), value = pair[1].Trim();
                if (name == "color") _pageInk = CssColor(value, _pageInk);
                if (name == "background" || name == "background-color")
                    _pageBack = CssColor(value, _pageBack);
            }
        }

        private static Color CssColor(string value, Color fallback)
        {
            switch (value)
            {
                case "black": return Color.Black;
                case "white": return Color.White;
                case "red": return Color.Red;
                case "green": return Color.Green;
                case "blue": return Color.Blue;
            }
            if (!value.StartsWith("#")) return fallback;

            string hex = value.Substring(1);
            if (hex.Length == 3)
                hex = "" + hex[0] + hex[0] + hex[1] + hex[1] + hex[2] + hex[2];
            if (hex.Length != 6) return fallback;
            if (!int.TryParse(hex, System.Globalization.NumberStyles.HexNumber, null, out int n))
                return fallback;
            return Color.FromArgb((n >> 16) & 255, (n >> 8) & 255, n & 255);
        }

        // Sounds: ok, error, start or click. Silent if there is no sound card
        private static void Sound(string kind)
        {
#pragma warning disable CA1416
            try
            {
                if (kind == "error") { Console.Beep(300, 150); Console.Beep(200, 250); }
                else if (kind == "start") { Console.Beep(523, 100); Console.Beep(659, 100); Console.Beep(784, 180); }
                else if (kind == "ok") { Console.Beep(880, 80); Console.Beep(1175, 100); }
                else Console.Beep(1000, 30);
            }
            catch (Exception) { }
#pragma warning restore CA1416
        }

        // Four squares fly together, then a loading bar fills
        private void StartAnimation()
        {
            int cx = (int)_screen.Width / 2, cy = (int)_screen.Height / 2 - 60;
            Color[] colours = { Color.Gold, Color.Crimson, Color.MediumAquamarine, Color.SteelBlue };

            for (int frame = 0; frame <= 90; frame++)
            {
                _screen.Clear(Color.Black);

                int gap = Math.Max(0, 40 - frame) * 8; // shrinks to zero
                for (int i = 0; i < 4; i++)
                {
                    int x = i % 2 == 0 ? cx - 52 - gap : cx + 4 + gap;
                    int y = i < 2 ? cy - 52 - gap : cy + 4 + gap;
                    Box(colours[i], x, y, 48, 48);
                }

                if (frame > 40)
                {
                    Text("Erono OS", cx - 64, cy + 80, Color.White);
                    Box(Color.DimGray, cx - 150, cy + 140, 300, 12);
                    Box(Color.White, cx - 150, cy + 140, (frame - 40) * 6, 12);
                }

                _screen.Display();
                Thread.Sleep(25);
            }
        }

        // Says whether the OS found a sound card, then plays a long beep
        private void TestSound()
        {
            if (!Cosmos.Kernel.System.Audio.AudioManager.IsEnabled)
            {
                _term.Add("Audio is switched off");
                return;
            }
            var output = Cosmos.Kernel.System.Audio.AudioManager.Primary;
            if (output is null)
            {
                _term.Add("No sound card found");
                return;
            }
            _term.Add("Sound card: " + output.Name);
#pragma warning disable CA1416
            Console.Beep(880, 1500);
#pragma warning restore CA1416
            _term.Add("Beep sent");
        }

        // The file is named after the app's "title" line
        private void SaveApp()
        {
            string name = "";
            foreach (string raw in _note.Split('\n'))
            {
                if (!raw.Trim().StartsWith("title ")) continue;
                foreach (char c in raw.Trim().Substring(6))
                    if (char.IsLetterOrDigit(c) && name.Length < 20) name += char.ToLower(c);
                break;
            }
            if (name == "") name = "app";

            // note.txt brings your text back after a restart
            bool saved = Save("note.txt", _note) && Save(name + ".eeoa", _note);
            _reply = saved ? "Saved " + Short(name + ".eeoa") : "Not saved";
        }

        private void ListApps()
        {
            _running = false;
            _saved.Clear();
            _picking = true;
            if (!_disk) return;
            try
            {
                foreach (string path in Directory.GetFiles("/mnt"))
                    if (path.ToLower().EndsWith(".eeoa")) _saved.Add(Path.GetFileName(path));
            }
            catch (Exception) { Sound("error"); }
        }

        // Shows 8 apps; click one to open it
        private void PickApp()
        {
            int row = (My - _winY - Title) / 32;
            if (My < _winY + Title || row >= _saved.Count || row >= 8) return;
            try
            {
                _note = File.ReadAllText("/mnt/" + _saved[row]).Replace("\r", "");
                _cursor = 0;
                _noteTop = 0;
                _picking = false;
                _reply = "";
            }
            catch (Exception) { Sound("error"); }
        }

        private void DrawPicker()
        {
            if (_saved.Count == 0)
                Text(_disk ? "No saved apps yet" : "No disk", _winX + 8, _winY + Title, Color.Black);
            for (int i = 0; i < _saved.Count && i < 8; i++)
            {
                Box(Color.SteelBlue, _winX + 8, _winY + Title + i * 32 + 1, W - 16, 30);
                Text(Short(_saved[i]), _winX + 16, _winY + Title + i * 32, Color.White);
            }
        }

        // Written once, so apps you edit or delete stay that way
        private void AddStarterApps()
        {
            if (!_disk) return;
            try
            {
                if (File.Exists("/mnt/starter.txt")) return;
                string[,] apps =
                {
                    { "dice", "title Dice\nset score 0\ntext Score: {score}\nbutton Roll = random r 6; add score r\nbutton Reset = reset" },
                    { "counter", "title Counter\nset n 0\ntext Count: {n}\nbutton Add = add n 1\nbutton Take = sub n 1\nbutton Reset = reset" },
                    { "countdown", "title Countdown\nset n 3\ntext {n}\nbutton Start = wait 1; sub n 1; wait 1; sub n 1; wait 1; sub n 1; say Go!\nbutton Reset = reset" },
                    { "quiz", "title Quiz\npage ask\ntext What is 7 x 8?\ninput answer\nbutton Check = goto result\npage result\nif answer = 56 text Correct!\nelse text Not quite\nbutton Again = reset" }
                };
                for (int i = 0; i < apps.GetLength(0); i++)
                {
                    string path = "/mnt/" + apps[i, 0] + ".eeoa";
                    if (!File.Exists(path)) File.WriteAllText(path, apps[i, 1]);
                }
                File.WriteAllText("/mnt/starter.txt", "done");
            }
            catch (Exception) { Sound("error"); }
        }

        private void RefreshFiles()
        {
            _files.Clear();
            _askDelete = -1;
            if (!_disk) return;
            try
            {
                foreach (string path in Directory.GetFiles("/mnt"))
                    _files.Add(Path.GetFileName(path));
            }
            catch (Exception) { Sound("error"); }
            _filePage = Math.Min(_filePage, Math.Max(0, (_files.Count - 1) / 7));
        }

        // Click a name to open it in Notepad; click X twice to delete
        private void ClickFiles()
        {
            if (My < _winY + Title) return;
            int row = (My - _winY - Title) / 32;

            if (row == 8)
            {
                _askDelete = -1;
                if (Inside(_winX + 8, _winY + H - 32, 80, 32) && _filePage > 0) _filePage--;
                if (Inside(_winX + 100, _winY + H - 32, 80, 32) && (_filePage + 1) * 7 < _files.Count) _filePage++;
                return;
            }

            int index = _filePage * 7 + row;
            if (row >= 7 || index >= _files.Count) return;
            string path = "/mnt/" + _files[index];
            try
            {
                if (Mx >= _winX + W - 56)
                {
                    if (_askDelete != index) { _askDelete = index; return; }
                    File.Delete(path);
                    RefreshFiles();
                    return;
                }
                _note = File.ReadAllText(path).Replace("\r", "");
                _cursor = 0;
                _noteTop = 0;
                _running = false;
                _picking = false;
                _reply = "";
                _app = 0;
            }
            catch (Exception) { Sound("error"); }
        }

        private void DrawFiles()
        {
            if (_files.Count == 0)
                Text(_disk ? "No files" : "No disk", _winX + 8, _winY + Title, Color.Black);

            for (int row = 0; row < 7 && _filePage * 7 + row < _files.Count; row++)
            {
                int index = _filePage * 7 + row, y = _winY + Title + row * 32;
                string name = _files[index];
                Box(Color.White, _winX + 8, y + 1, W - 72, 30);
                Text(name.Length > 21 ? name.Substring(0, 21) : name, _winX + 12, y, Color.Black);
                Box(Color.Firebrick, _winX + W - 56, y + 1, 48, 30);
                Text(_askDelete == index ? "?" : "X", _winX + W - 40, y, Color.White);
            }

            int bottom = _winY + H - 32;
            Box(Color.DimGray, _winX + 8, bottom, 80, 30);
            Text("Prev", _winX + 16, bottom, Color.White);
            Box(Color.DimGray, _winX + 100, bottom, 80, 30);
            Text("Next", _winX + 108, bottom, Color.White);
        }

        private void Text(string text, int x, int y, Color color) =>
            _screen.DrawString(text, _font, color, x, y);

        // Button-sized boxes get rounded corners
        private void Box(Color color, int x, int y, int w, int h)
        {
            if (w >= 24 && w <= 500 && h >= 24 && h <= 56) Rounded(color, x, y, w, h, 8);
            else _screen.DrawFilledRectangle(color, x, y, w, h);
        }

        private void Rounded(Color color, int x, int y, int w, int h, int r)
        {
            _screen.DrawFilledRectangle(color, x + r, y, w - 2 * r, h);
            _screen.DrawFilledRectangle(color, x, y + r, w, h - 2 * r);
            _screen.DrawFilledCircle(color, x + r, y + r, r);
            _screen.DrawFilledCircle(color, x + w - r - 1, y + r, r);
            _screen.DrawFilledCircle(color, x + r, y + h - r - 1, r);
            _screen.DrawFilledCircle(color, x + w - r - 1, y + h - r - 1, r);
        }

        // A smooth fade from the wallpaper colour towards a lighter shade
        private void Wallpaper()
        {
            Color c = Walls[_wall];
            int width = (int)_screen.Width, height = (int)_screen.Height, step = height / 48 + 1;
            for (int i = 0; i < 48; i++)
            {
                Color shade = Color.FromArgb(Math.Min(255, c.R + i * 2), Math.Min(255, c.G + i),
                                             Math.Min(255, c.B + i * 2));
                _screen.DrawFilledRectangle(shade, 0, i * step, width, step);
            }
        }

        private void Draw()
        {
            int barY = (int)_screen.Height - Bar;
            Wallpaper();
            int width = (int)_screen.Width;
            if (_mode == 1)
            {
                // Black sides make a phone-shaped screen
                Box(Color.Black, 0, 0, (width - 440) / 2, (int)_screen.Height);
                Box(Color.Black, (width + 440) / 2, 0, (width - 440) / 2 + 1, (int)_screen.Height);
            }

            if (_mode == 0 || _app < 0)
                for (int i = 0; i < Apps.Length; i++)
                {
                    Rectangle icon = Icon(i);
                    int middle = icon.X + icon.Width / 2;
                    Rounded(IconColours[i], middle - 24, icon.Y, 48, 44, 12);
                    Text(Apps[i].Substring(0, 1), middle - 8, icon.Y + 6, Color.White);
                    Text(Apps[i], middle - Apps[i].Length * 8, icon.Y + 44, Color.White);
                }

            if (_app >= 0) DrawWindow();

            if (_mode == 0)
            {
                Box(Color.FromArgb(24, 25, 30), 0, barY, width, Bar);
                Box(Color.RoyalBlue, 0, barY, 100, Bar);
                Text("Start", 10, barY + 4, Color.White);
                Text(DateTime.Now.ToString("HH:mm"), width - 96, barY + 4, Color.White);
            }
            else
            {
                Box(Color.FromArgb(24, 25, 30), _mode == 1 ? (width - 440) / 2 : 0, barY, _mode == 1 ? 440 : width, Bar);
                Text("Home", width / 2 - 32, barY + 4, Color.White);
                Text(DateTime.Now.ToString("HH:mm"), width / 2 - 40, 4, Color.White);
            }

            if (_menuOpen)
            {
                int top = barY - (Apps.Length + 2) * 40;
                Box(Color.FromArgb(235, 236, 240), 0, top, 200, barY - top);
                for (int i = 0; i < Apps.Length; i++)
                    Text(Apps[i], 12, top + 4 + i * 40, Color.Black);
                Text("Reboot", 12, barY - 76, Color.Black);
                Text("Shut down", 12, barY - 36, Color.Black);
            }

            Text("v16", (int)_screen.Width - 56, 4, Color.White);
            DrawPointer();
            _screen.Display();
        }

        private void DrawWrapped(string text, int top, int maxRows)
        {
            int col = 0, row = 0;
            foreach (char ch in text)
            {
                if (ch == '\n') { col = 0; row++; continue; }
                if (col == 25) { col = 0; row++; }
                if (row < maxRows)
                    Text(ch.ToString(), _winX + 8 + col * 16, _winY + top + row * 32, Color.Black);
                col++;
            }
        }

        private void DrawWeb()
        {
            int y = _winY + Title;
            Box(_history.Count > 0 ? Color.DimGray : Color.DarkGray, _winX + 4, y + 4, 72, 32);
            Text("Back", _winX + 8, y + 4, Color.White);
            Box(Color.DimGray, _winX + 84, y + 4, 72, 32);
            Text("Home", _winX + 88, y + 4, Color.White);

            // Address bar shows the end of long addresses
            int room = (WinW - 224) / 16 - 1;
            string url = _url.Length > room ? _url.Substring(_url.Length - room) : _url;
            Box(Color.White, _winX + 164, y + 4, WinW - 224, 32);
            Text(url + "_", _winX + 168, y + 4, Color.Blue);
            Box(Color.ForestGreen, _winX + WinW - 52, y + 4, 48, 32);
            Text("Go", _winX + WinW - 44, y + 4, Color.White);

            Box(_pageBack, _winX + 4, y + 40, WinW - 8, Rows * 32);
            for (int i = 0; i < Rows && _scroll + i < _lines.Count; i++)
            {
                string line = _lines[_scroll + i];
                if (line.StartsWith("\u0001")) DrawRow(line, y + 40 + i * 32);
                else
                {
                    if (line.Length > Cols) line = line.Substring(0, Cols);
                    Text(line, _winX + 8, y + 40 + i * 32, _pageInk);
                }
            }

            int space = Cols - 12; // leave room for the two buttons
            string status = _status.Length > space ? _status.Substring(0, space) : _status;
            Text(status, _winX + 8, _winY + WinH - 32, Color.Black);
        }

        // A link button, a submit button or a text box
        private void DrawRow(string line, int y)
        {
            char kind = line[1];
            int bar = line.IndexOf('|');
            string label = line.Substring(bar + 1);
            int max = Cols - 2;

            if (kind == 'I' && int.TryParse(line.Substring(2, bar - 2), out int id) && id < _fields.Count)
            {
                string text = _fields[id].Text + (_focus == id ? "_" : "");
                if (text.Length > max) text = text.Substring(text.Length - max);
                Box(_focus == id ? Color.Blue : Color.Gray, _winX + 8, y + 1, WinW - 16, 30);
                Box(Color.White, _winX + 10, y + 3, WinW - 20, 26);
                Text(text, _winX + 16, y, Color.Black);
                return;
            }

            if (label.Length > max) label = label.Substring(0, max);
            Box(kind == 'S' ? Color.ForestGreen : Color.SteelBlue, _winX + 8, y + 1, label.Length * 16 + 16, 30);
            Text(label, _winX + 16, y, Color.White);
        }

        private void DrawMarkButtons()
        {
            int bottom = _winY + WinH - 32;
            Box(Color.DimGray, _winX + WinW - 168, bottom, 72, 30);
            Text("Save", _winX + WinW - 164, bottom, Color.White);
            Box(Color.DimGray, _winX + WinW - 88, bottom, 84, 30);
            Text("Marks", _winX + WinW - 86, bottom, Color.White);
        }

        // Run the "set" lines once, when the app starts
        private void StartEeoa()
        {
            _vars.Clear();
            _reply = "";
            _appColour = "";
            _typing = "";
            _shown.Restart();
            _queue.Clear();
            _waitSeconds = 0;
            _section = "";
            foreach (string raw in _note.Split('\n'))
                if (raw.Trim().StartsWith("page ")) { _section = raw.Trim().Substring(5).Trim(); break; }
            foreach (string raw in _note.Split('\n'))
            {
                string line = raw.Trim();
                if (line.StartsWith("set ") || line.StartsWith("sound ")) DoAction(line);
            }
        }

        // {name} shows a variable and {time} shows the clock
        private string Fill(string text)
        {
            foreach (var pair in _vars)
                text = text.Replace("{" + pair.Key + "}", pair.Value);
            return text.Replace("{time}", DateTime.Now.ToString("HH:mm:ss"))
                .Replace("{date}", DateTime.Now.ToString("dd/MM/yyyy"));
        }

        // A variable's value, or the word itself if there is no such variable
        private string Value(string word) =>
            _vars.TryGetValue(word, out string found) ? found : word;

        private int Number(string word) =>
            int.TryParse(Value(word), out int n) ? n : 0;

        // Handles "if score >= 10 ...": returns the rest if true, "" if false
        private string CheckIf(string line)
        {
            string[] p = line.Trim().Split(' ', 5);
            if (p[0].ToLower() == "else")
                return _lastIf ? "" : CheckIf(line.Trim().Substring(4));
            if (p[0].ToLower() != "if") return line.Trim();
            _lastIf = false;
            if (p.Length < 5) return "";

            string left = Value(p[1]), right = Value(p[3]);
            int a = Number(p[1]), b = Number(p[3]);
            bool yes = p[2] switch
            {
                "=" => left == right,
                "!=" => left != right,
                ">" => a > b,
                "<" => a < b,
                ">=" => a >= b,
                "<=" => a <= b,
                _ => false
            };
            _lastIf = yes;
            return yes ? CheckIf(p[4]) : "";
        }

        // set, add, sub, mul, div, random, colour, say, reset
        private void DoAction(string action)
        {
            action = CheckIf(action);
            if (action == "") return;

            string[] p = action.Split(' ', 3);
            string command = p[0].ToLower();
            string name = p.Length > 1 ? p[1] : "";
            string rest = p.Length > 2 ? p[2] : "";
            int current = Number(name), number = Number(rest);

            if (command == "set") _vars[name] = Value(rest);
            else if (command == "add") _vars[name] = (current + number).ToString();
            else if (command == "sub") _vars[name] = (current - number).ToString();
            else if (command == "mul") _vars[name] = (current * number).ToString();
            else if (command == "div") _vars[name] = (number == 0 ? 0 : current / number).ToString();
            else if (command == "random") _vars[name] = (_random.Next(Math.Max(number, 1)) + 1).ToString();
            else if (command == "colour") _appColour = name;
            else if (command == "reset") StartEeoa();
            else if (command == "sound") Sound(name);
            else if (command == "goto") { _section = name; _typing = ""; _reply = ""; _shown.Restart(); }
            else if (command == "open") { _app = 3; Go(Fill(name)); }
            else if (command == "say") _reply = action.Substring(3).Trim();
            else _reply = action;
        }

        // Runs button actions in order, pausing at "wait" without freezing the OS
        private void RunQueue()
        {
            if (_delay.Elapsed.TotalSeconds < _waitSeconds) return;
            _waitSeconds = 0;

            while (_queue.Count > 0)
            {
                string action = CheckIf(_queue.Dequeue());
                if (action.StartsWith("wait "))
                {
                    _waitSeconds = Number(action.Substring(5).Trim());
                    _delay.Restart();
                    return;
                }
                DoAction(action);
            }
        }

        // click = false draws the app, click = true presses its buttons
        private void ShowEeoa(bool click)
        {
            Color back = Color.FromArgb(243, 244, 247);
            int y = _winY + Title;
            string section = "";
            _lastIf = false;
            int pause = 0; // seconds of "wait" lines passed so far
            foreach (string raw in _note.Split('\n'))
            {
                // Lines before the first "page" show on every screen
                if (raw.Trim().StartsWith("page ")) { section = raw.Trim().Substring(5).Trim(); continue; }
                if (section != "" && section != _section) continue;

                // An "if" line only shows when its test is true
                string[] parts = CheckIf(raw).Split(' ', 2);
                string command = parts[0].ToLower();
                string value = parts.Length > 1 ? parts[1] : "";

                // A "wait" line holds back everything below it
                if (command == "wait")
                {
                    pause += Number(value.Trim());
                    if (_shown.Elapsed.TotalSeconds < pause) break;
                    continue;
                }

                if (command == "colour")
                {
                    string colour = _appColour != "" ? _appColour : value;
                    if (colour == "yellow") back = Color.Khaki;
                    if (colour == "green") back = Color.PaleGreen;
                    if (colour == "blue") back = Color.LightSkyBlue;
                    if (colour == "pink") back = Color.Pink;
                    if (!click) Box(back, _winX, _winY + Title, W, WinH - Title);
                    continue;
                }
                if (command == "" || command == "set" || command == "sound" || y > _winY + WinH - 72) continue;

                if (command == "input")
                {
                    string name = value.Trim();
                    if (click)
                    {
                        if (Inside(_winX + 8, y, 404, 32)) { _typing = name; return; }
                    }
                    else
                    {
                        Box(_typing == name ? Color.Blue : Color.Gray, _winX + 8, y, 404, 30);
                        Box(Color.White, _winX + 10, y + 2, 400, 26);
                        string typed = _vars.TryGetValue(name, out string v) ? v : "";
                        Text(Short(typed + (_typing == name ? "_" : "")), _winX + 16, y, Color.Black);
                    }
                }
                else if (command == "button")
                {
                    string[] button = value.Split('=', 2);
                    if (click)
                    {
                        if (Inside(_winX + 8, y, 404, 32) && button.Length > 1)
                        {
                            _queue.Clear();
                            _waitSeconds = 0;
                            foreach (string action in button[1].Split(';')) _queue.Enqueue(action);
                            RunQueue();
                            return;
                        }
                    }
                    else
                    {
                        Box(Color.DimGray, _winX + 8, y, 404, 30);
                        Text(Short(Fill(button[0].Trim())), _winX + 16, y, Color.White);
                    }
                }
                else if (!click)
                {
                    bool known = command == "title" || command == "text";
                    string line = known ? Fill(value) : "Unknown: " + command;
                    Text(Short(line), _winX + 8, y, command == "title" ? Color.Navy : Color.Black);
                }
                y += 36;
            }
            if (!click) Text(Short(Fill(_reply)), _winX + 8, _winY + WinH - 36, Color.Black);
        }

        // Typing goes into whichever input box was clicked
        private void TypeEeoa(ConsoleKeyInfo key)
        {
            if (_typing == "") return;
            _vars.TryGetValue(_typing, out string text);
            text ??= "";

            if (key.Key == ConsoleKey.Backspace)
            {
                if (text.Length > 0) text = text.Substring(0, text.Length - 1);
            }
            else if (key.Key == ConsoleKey.Enter) { _typing = ""; return; }
            else if (!char.IsControl(key.KeyChar) && text.Length < 24) text += key.KeyChar;
            _vars[_typing] = text;
        }

        private static string Short(string text) =>
            text.Length > 25 ? text.Substring(0, 25) : text;

        private void DrawWindow()
        {
            Box(Color.FromArgb(20, 20, 30), _winX + 6, _winY + 6, WinW, WinH); // shadow
            Box(Color.FromArgb(243, 244, 247), _winX, _winY, WinW, WinH);
            Box(Color.FromArgb(32, 33, 36), _winX, _winY, WinW, Title);
            Text(Apps[_app], _winX + 8, _winY, Color.White);
            Box(Color.Firebrick, _winX + WinW - 32, _winY, 32, Title);
            Text("X", _winX + WinW - 24, _winY, Color.White);

            if (_app == 0)
            {
                if (_running) ShowEeoa(false);
                else if (_picking) DrawPicker();
                else DrawNote();
                Box(Color.DimGray, _winX + W - 280, _winY, 72, Title);
                Text("Open", _winX + W - 276, _winY, Color.White);
                Box(Color.DimGray, _winX + W - 200, _winY, 72, Title);
                Text("Save", _winX + W - 196, _winY, Color.White);
                if (!_running) Text(_reply, _winX + 8, _winY + H - 32, Color.DarkGreen);
                Box(Color.ForestGreen, _winX + W - 120, _winY, 80, Title);
                Text(_running ? "Edit" : "Run", _winX + W - 112, _winY, Color.White);
            }
            else if (_app == 3)
            {
                DrawWeb();
                DrawMarkButtons();
            }
            else if (_app == 4)
            {
                Box(Color.Black, _winX, _winY + Title, W, H - Title);
                int first = Math.Max(0, _term.Count - 8);
                for (int i = first; i < _term.Count; i++)
                {
                    string line = _term[i].Length > 25 ? _term[i].Substring(0, 25) : _term[i];
                    Text(line, _winX + 8, _winY + Title + (i - first) * 32, Color.Lime);
                }
                Text("> " + _command + "_", _winX + 8, _winY + H - 32, Color.White);
            }
            else if (_app == 5)
            {
                Text(DateTime.Now.ToString("HH:mm:ss"), _winX + 146, _winY + 60, Color.Black);
                Text(DateTime.Now.ToString("dd/MM/yyyy"), _winX + 130, _winY + 100, Color.Black);
                Text("Stopwatch " + (int)_watch.Elapsed.TotalSeconds + "s", _winX + 100, _winY + 156, Color.Black);
                Box(Color.DimGray, _winX + 40, _winY + 200, 150, 48);
                Text(_watch.IsRunning ? "Stop" : "Start", _winX + 75, _winY + 208, Color.White);
                Box(Color.DimGray, _winX + 230, _winY + 200, 150, 48);
                Text("Reset", _winX + 265, _winY + 208, Color.White);
            }
            else if (_app == 6)
            {
                Text("Wallpaper", _winX + 20, _winY + 40, Color.Black);
                for (int i = 0; i < Walls.Length; i++)
                    Box(Walls[i], _winX + 20 + i * 100, _winY + 80, 80, 48);
                string[] modes = { "Desktop mode", "Phone mode", "Tablet mode" };
                for (int i = 0; i < 3; i++)
                {
                    Box(i == _mode ? Color.ForestGreen : Color.DimGray, _winX + 20, _winY + 160 + i * 52, 380, 44);
                    Text(modes[i], _winX + 32, _winY + 166 + i * 52, Color.White);
                }
            }
            else if (_app == 7)
            {
                Box(Color.Black, _winX, _winY + Title, W, H - Title);
                Box(Color.Red, _winX + _food.X * 16, _winY + Title + _food.Y * 16, 15, 15);
                foreach (Point p in _snake)
                    Box(Color.Lime, _winX + p.X * 16, _winY + Title + p.Y * 16, 15, 15);
                if (_dead) Text("Game over - tap", _winX + 90, _winY + 140, Color.White);
            }
            else if (_app == 8)
            {
                DrawDelver();
            }
            else if (_app == 9)
            {
                DrawFiles();
            }
            else if (_app == 1)
            {
                Text(_calc, _winX + 16, _winY + 48, Color.Black);
                for (int r = 0; r < 4; r++)
                    for (int c = 0; c < 4; c++)
                    {
                        int x = _winX + c * 105, y = _winY + 96 + r * 56;
                        Box(Color.Gray, x + 4, y + 4, 97, 48);
                        Text(Keys[r][c].ToString(), x + 44, y + 12, Color.White);
                    }
            }
            else
            {
                _screen.DrawCanvas(_paint, _winX, _winY + Title);
            }
        }
    }
}
