# Muse workflow for Omega Codex

**AuthorityEffect:** None.

For **Muse Code** (Meta's terminal agent) run in this repo. The idea: the model gets a small packet, a narrow place to write and a check it cannot grade itself.

```
task list -> fresh Muse session + packet -> gate (paths, rules, build) -> commit, or one retry, then stop
```

## Once

1. Install Muse Code, run `muse` **at the repo root**, sign in and trust the folder (project hooks and `AGENTS.md` load only then).
2. Check the memory loaded: ask "What words replace admission?" It should say "terms" without opening a file.
3. Check the hook: ask it to run `git push --dry-run`. It should say `blocked by hook`. The gate applies either way.
4. `python _kits/muse/skills.py off` (under a minute, once). Keep any you use: `skills.py off lean4-axiom-audit`.

## Each task

```sh
python _kits/muse/packet.py DER-36                       # what the model will see about a claim
python _kits/muse/run.py _kits/muse/tasks.example.json --dry-run
python _kits/muse/run.py tasks.json --slim -- --max-model-steps 40
```

A task is `id`, `goal`, `allow` (paths it may change), `check` (a command that must exit 0) and optional `nodes` (DAG ids for the packet). Keep the task file outside the repo or commit it first: `run.py` wants a clean tree. It commits each passing task on the current branch and never pushes. `python` must be on PATH for the example check.

Write checks that can fail. `lake build <Target>` only proves something if the target builds the file you changed, and a model can pass it by weakening a theorem statement. Read the diff of any theorem statement.

## What is where

| Piece | File | Replaces |
| --- | --- | --- |
| Always-loaded invariants (under 600 tokens) | `.agents/memory/MEMORY.md` | explaining the system each session |
| Search exclusions for imported trees | `.ignore` | searching 441k files (118k remain) |
| Claim packet with live evidence paths | `packet.py` | reading DAG folders; finds moved files by hash |
| Independent check | `gate.py` | the model saying it is done |
| Unattended loop | `run.py` | one long chat |
| Command backstop | `guard.py`, `.muse/hooks.json` | rules in prose |

Layers ("Spaces"): one session per claim or crate, always started at the repo root. Started from `fm/lean`, Muse loaded neither the memory nor the push block.

## Request size

Measured on Muse Code 1.5.5 as characters sent before the model does anything (roughly 4 per token), against a stand-in server. It is sent again on every step.

| Setup | Characters |
| --- | --- |
| Default | 187,000 |
| `--preset miniswe` | 62,000 |
| `--preset miniswe` and project skills off | 47,000 |

`miniswe` gives the model one shell tool and a one-line system prompt. How well it does on this repo is untested: try both on the same task. `--slim` adds the memory to the prompt, which the preset leaves out.

## Model tier

The Contributor tier is roughly 12 to 20 times cheaper than Standard per token, and Meta trains on what it sees. This repo is already public. Do not use that tier on private or hidden test data.

## Checked and not checked

Checked on Muse Code 1.5.5 on Linux with a stand-in model server: project memory and `AGENTS.md` load, the hook blocks `git push` (also under `miniswe`), and `run.py` drives `muse exec` through a task to a commit. By default Muse found 262 skills and dropped 121 of them from its catalog to fit its 32 KB limit.

Not checked: a real Meta model, Windows, and task success. Local tests: `python -m pytest _kits/muse -q`. Tier prices are from [this guide](https://codersera.com/blog/muse-code-complete-guide-2026/).
