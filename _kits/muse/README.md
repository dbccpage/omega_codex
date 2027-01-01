# Muse workflow for Omega Codex

**AuthorityEffect:** None.

For **Muse Code** (Meta's terminal agent) run in this repo. The idea: the model gets a small packet, a narrow place to write and a check it cannot grade itself.

```
task list -> fresh Muse session + packet -> gate (paths, rules, build) -> commit, or one retry, then stop
```

## Once

1. Install Muse Code, run `muse` in the repo, sign in and trust the folder (project hooks and `AGENTS.md` load only then).
2. Check the memory loaded: ask "What words replace admission?" It should say "terms" without opening a file.
3. Check the hook: ask it to run `git push --dry-run`. It should be refused. If it is not, the hook is not loading; the gate still applies.

## Each task

```sh
python _kits/muse/packet.py DER-36                       # what the model will see about a claim
python _kits/muse/run.py _kits/muse/tasks.example.json --dry-run
python _kits/muse/run.py tasks.json -- --max-model-steps 40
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

Layers ("Spaces"): start `muse` for one claim or crate at a time. Muse reads the `AGENTS.md` files between the folder you start in and the repo root.

## Settings worth changing

- **Skills.** Muse also scans `.agents/skills`, `.claude/skills` and `.codex/skills` here (about 227 skills each), and their descriptions cost context. Run `muse skills list`, then disable what you do not use.
- **Model tier.** The Contributor tier is roughly 12 to 20 times cheaper than Standard per token, and Meta trains on what it sees. This repo is already public. Do not use that tier on private or hidden test data.

## Not verified

Nothing here has run against a real Muse install. The gate, loop, packet and guard are tested locally (`python -m pytest _kits/muse -q`). The hook file format, tool names and `muse exec` flags come from these pages:
[extending](https://dev.meta.ai/docs/muse-code/extending), [configuration](https://dev.meta.ai/docs/muse-code/configuration), [hook payload report](https://github.com/Dicklesworthstone/destructive_command_guard/issues/572), [tier prices](https://codersera.com/blog/muse-code-complete-guide-2026/).
