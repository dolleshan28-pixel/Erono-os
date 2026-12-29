# Erono OS
v0.1-beta.17 2026.0.15

A small hobby operating system written in C# with [Cosmos](https://github.com/CosmosOS/Cosmos). It runs in a virtual machine.

> **Beta:** built for learning and fun. It has not been tested on real hardware and has no real security. Don't type passwords or private information into it.

## Features

- Desktop, phone and tablet layouts, with a start-up animation
- Apps: Notepad, Calc, Paint, Web, Cmd, Clock, Settings, Snake, Sky Delver and Files
- A simple web browser with links, bookmarks and basic GET forms
- Saving to a virtual disk
- `.eeoa`, a tiny language for making your own apps
- Sound effects (needs a detected sound card)

## Build and run (Windows)

You need the .NET 10 SDK and the [Cosmos tools](https://github.com/CosmosOS/Cosmos/releases). Open cmd in the project folder.

```
dotnet add package Cosmos.Network.Http --version 3.0.0
fsutil file createnew disk.img 67108864
cosmos build
cosmos run --disk disk.img --audio intel-hda
```

The package and disk steps are only needed once. If the package is already listed in the `.csproj` file, skip the first line. The OS formats the disk if its first sector is blank.

## Writing .eeoa apps

Type one command per line in Notepad, click **Save**, then **Run**.

```
title Dice
set score 0
text Score: {score}
button Roll = random r 6; add score r
button Reset = reset
```

| Command | What it does |
| --- | --- |
| `title`, `text` | Show a heading or a line of text |
| `colour` | Background: yellow, green, blue or pink |
| `button Label = actions` | Runs actions, separated by `;` |
| `input name` | A text box, read with `{name}` |
| `set`, `add`, `sub`, `mul`, `div` | Variables and whole-number maths |
| `random x 6` | A number from 1 to 6 |
| `if a > b ...`, `else ...` | Conditions |
| `page name`, `goto name` | Multiple screens |
| `wait 3` | Pause for 3 seconds |
| `say`, `reset` | Show a message or restart |
| `sound ok`, `sound error`, `sound click` | Play a sound |
| `open address` | Open a website (use in a button) |

## Known limits

- The browser has no JavaScript, images, POST forms or full CSS
- Pages freeze the desktop while loading
- One window at a time
- Apps made for Android or Windows will not run

## Licence

Add your chosen licence in a `LICENSE` file. Cosmos and other packages have their own licences.
