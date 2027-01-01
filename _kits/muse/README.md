# Muse workflow for Omega Codex

**AuthorityEffect:** None.

A workflow is only as good as its gate. The idea: the model gets a small
packet, a narrow place to write, and a check it cannot grade itself.

```
task list -> fresh session + packet -> gate (spec, paths, rules, statements, build) -> commit, or one retry, then stop
```

There are two ways to run it. **Mode A is the one Jeremy actually uses**:
Arlo (Muse in chat) is the executor. Mode B is the unattended terminal loop.
Both use the same task file, packet and gate, so work done one way can be
checked the other way.

## Mode A — with Arlo in Muse chat (no install, no terminal)

You never run these scripts yourself. Per task:

1. You give Arlo a one-line commission in chat ("next task: …"), or point at
   an item in a plan or backlog.
2. Arlo writes the task into a `tasks.json` (id, goal, `allow`, `check`,
   optional `nodes`) and shows it to you if you ask. Specs are validated
   before anything runs: no empty `allow`, no protected paths, no check that
   cannot fail (`true`, `exit 0`, … are rejected — they prove nothing).
3. Arlo builds the packet (`packet.py <ID>`) so the working session sees the
   claim, its dependencies and which evidence files actually exist — not the
   whole repo.
4. Arlo runs the task in a **fresh session per task** (a subagent or a Muse
   Workflow run), with the prompt `run.py --dry-run` prints: only `allow`
   paths may change, no committing, no weakening a statement, and
   `MUSE-KIT-BLOCKED: <what is unclear>` as an honourable exit. A blocked
   report stops the task; it is never retried into a change.
5. Arlo runs `gate.py` himself against the diff — the working session never
   grades itself — and, on a pass, commits locally on the task branch with
   the check and the packet hash in the commit body.
6. Arlo reports a one-line receipt per task: id, verdict, check run, commit.
   **Pushing, opening and merging PRs stays Jeremy's**, as everywhere in
   this estate.

To try it: pick the next real task, say "run it through the Muse kit", and
Arlo does steps 2–6 and shows you the receipt. That is the whole interface.

## Mode B — unattended, with Muse Code in a terminal

For running a prepared task list without Arlo in the loop.

### Once

1. Install Muse Code, run `muse` **at the repo root**, sign in and trust the
   folder (project hooks and `AGENTS.md` load only then).
2. Check the memory loaded: ask "What words replace admission?" It should
   say "terms" without opening a file.
3. Check the hook: ask it to run `git push --dry-run`. It should be refused.
   If it is not, the hook is not loading; the gate still applies.
4. `python3 _kits/muse/skills.py off` (under a minute, once). Keep any you
   use: `skills.py off lean4-axiom-audit`.

### Each task

```sh
python3 _kits/muse/packet.py DER-36                       # what the model will see about a claim
python3 _kits/muse/run.py _kits/muse/tasks.example.json --dry-run
python3 _kits/muse/run.py tasks.json --slim -- --max-model-steps 40
```

Keep the task file outside the repo or commit it first: `run.py` wants a
clean tree. It commits each passing task on the current branch and never
pushes. Each run writes `receipt.jsonl` (task, attempt, executor exit,
packet hash, verdict, commit) to a folder under the system temp dir and
prints the path.

A different executor can replace Muse Code: set `MUSE_KIT_EXECUTOR` to a
command template containing `{prompt}`, e.g.
`MUSE_KIT_EXECUTOR="myagent run --prompt-file {prompt}" python3 _kits/muse/run.py tasks.json`.
A non-zero executor exit is reported as its own failure, never silently
retried as if the model had merely failed the gate.

## The task file

| Field | Meaning |
| --- | --- |
| `id` | Unique, short. Used in commits and receipts. |
| `goal` | One outcome, stated so a stranger could check it. |
| `allow` | The only paths the session may change. Protected paths (below) are refused here, not just in the diff. |
| `check` | A command that must exit 0 **and can fail**. `lake build <Target>` only proves something if the target builds the file you changed. |
| `nodes` | Optional DAG ids; their packets are prepended to the prompt. |
| `timeout` | Optional seconds for the check and one executor session (default 1800). |
| `allow_statement_change` | Optional, default false. Set true only when the task's job really is to restate a theorem. |

Write checks that can fail. A model can pass a build by weakening a theorem
statement, so the gate also compares Lean declaration headers in the diff:
a changed or deleted header fails the task unless `allow_statement_change`
is set. Read the diff anyway on anything the gate cannot see — the gate is
evidence about the diff, not proof the work is right.

## What is where

| Piece | File | Replaces |
| --- | --- | --- |
| Always-loaded invariants | `.agents/memory/MEMORY.md` | explaining the system each session |
| Search exclusions for imported trees | `.ignore` | searching 441k files (118k remain) |
| Claim packet with live evidence paths | `packet.py` | reading DAG folders; finds moved files by hash |
| Spec validation + independent check | `gate.py` | the model saying it is done; also catches bad task files before any model runs |
| Unattended loop (Mode B) | `run.py` | one long chat |
| Command backstop | `guard.py`, `.muse/hooks.json` | rules in prose — a backstop only; it pattern-matches one command string and cannot see inside scripts |

Layers ("Spaces"): one session per claim or crate, always started at the repo
root. Started from `fm/lean`, Muse Code loaded neither the memory nor the push
block.

## Request size

Measured on Muse Code 1.5.5 as characters sent before the model does anything
(roughly 4 per token), against a stand-in server. It is sent again on every
step.

| Setup | Characters |
| --- | --- |
| Default | 187,000 |
| `--preset miniswe` | 62,000 |
| `--preset miniswe` and project skills off | 47,000 |

`miniswe` gives the model one shell tool and a one-line system prompt. How well
it does on this repo is untested: try both on the same task. `--slim` adds the
memory to the prompt, which the preset leaves out.

## Model tier

The Contributor tier is roughly 12 to 20 times cheaper than Standard per token,
and Meta trains on what it sees. This repo is already public. Do not use that
tier on private or hidden test data.

## Checked and not checked

Checked on Muse Code 1.5.5 on Linux with a stand-in model server: project
memory and `AGENTS.md` load, the hook blocks `git push` (also under `miniswe`),
and `run.py` drives `muse exec` through a task to a commit. By default Muse
found 262 skills and dropped 121 of them from its catalog to fit its 32 KB
limit.

Not checked: a real Meta model, Windows, task success, and Mode A. Local tests:
`python3 -m pytest _kits/muse -q`. Tier prices are from
[this guide](https://codersera.com/blog/muse-code-complete-guide-2026/).
