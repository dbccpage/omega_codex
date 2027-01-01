# Omega Codex invariants

## Terms
A result counts only "on terms": what must hold between the parties. No outside viewer; the list may stay open.
Code: type `Terms`, link `supplies_terms`, node list `holds_on`. A receipt records what was checked against terms.
Say "terms", never "admission" in new text. Never claim certainty, knowledge, axiom, first principles or transcendental for this idea. Old names keep "admission" until their own rename PR.

## Do not assume
- Never assume textbook defaults for an undefined symbol. Read the packet, then the exact imports. If still unclear, stop and ask.
- A passing build shows the stated theorem only. No broader math or physics claim.
- Evidence paths in DAG nodes are often stale. The packet says which exist.

## Layout (AGENTS.md is older than the tree)
- `code/rust` is gone. Rust workspace: `omega_engine/crates_rs`. Some crates under `src/` do not build.
- Lean 4.35.0. Root `lakefile.toml` builds the roots it lists under `fm/lean` and `lean4`; `fm/lean/lakefile.toml` is a second package.
- `fm/lean/Math` is mostly imported. Do not browse it. `.ignore` hides it from search; use `rg --no-ignore <path>` for one folder.
- DAG: `dag/v2/nodes`, one file per claim. CI on main is already red.

## Never
- Edit, move or rename anything under `dag/v2` (hashes bind the paths). Delete repo files.
- Create git worktrees. Copy code from outside the repo or from `src/_archive*`. Push, merge or open a PR.
- Add `sorry`, `admit`, `axiom` or `native_decide`. Rebuild what already exists: search for it first.

## Work
One claim or module per session. Start from `python _kits/muse/packet.py <ID>`. Smallest check that covers the change (`lake build <Target>`, `cargo test -p <crate>`), one heavy build at a time.

## Muse kit
Push, merge and opening PRs are a person's, never the agent's. A session that reports itself blocked or unclear has produced a valid result: stop, do not retry it into a change. Changing a Lean declaration header needs an explicit task flag (`allow_statement_change`), not a quiet edit.
