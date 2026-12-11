# Woland compressed document set

**AuthorityEffect: None**

This directory is the merged reading set for three source trees. It adds files only. It does not modify those trees. Counts and commit ids copied from the review series are inherited claims about other checkouts. They were not re-measured on this worktree.

The checker is `experiments/anomalon/omega_engine_moscow/woland_v0001/tests/test_woland_documentation_set.py`. It walks the three trees, skips generated build and cache directories (`__pycache__`, `.pytest_cache`, and `.lake`), reads `01_coverage_ledger.md`, and checks this set. Ledger byte sizes are LF-normalized lengths, so a CRLF checkout and an LF checkout name the same source. That test file lives outside this directory, so the ledger lists it as a source.

## Teams and roles

Three teams wrote the set. Each team had four roles: researchers, dev python, dev lean, and opponent. Opponent text is kept in each team file and again in `06_opponent_open.md`. The load-bearing merge does not close opponent items.

| Team label | Source tree | Role file |
| --- | --- | --- |
| 005_oewoland | `experiments/anomalon/omega_engine_moscow/woland_v0000/005_oewoland` | `02_team_005_oewoland.md` |
| woland_v0001 | `experiments/anomalon/omega_engine_moscow/woland_v0001` outside this directory | `03_team_woland_v0001.md` |
| woland_swarm | `experiments/anomalon/omega_engine_moscow/woland_v0000/woland_swarm` | `04_team_woland_swarm.md` |

| Role | What the pass keeps |
| --- | --- |
| researchers | Claims, subjects, and open residuals, each with a source path |
| dev python | What Python files in that tree actually bind, or an explicit absence |
| dev lean | What Lean files in that tree actually bind, or an explicit absence |
| opponent | Contradictions left open |

## How to read

1. `01_coverage_ledger.md` names every in-scope source file once and the compressed document that recomposes it.
2. `02_team_005_oewoland.md`, `03_team_woland_v0001.md`, and `04_team_woland_swarm.md` are the twelve role passes.
3. `05_load_bearing.md` keeps WOL-01 through WOL-14, the v0001 review boundaries, and the woland_swarm winning stack, with source paths.
4. `06_opponent_open.md` keeps the stage lists and the identity lists unmerged.
5. `07_roadmap_v013_v025.md` is the active continuation: woland_v013 as the maintained implementation of the v001–v012 contracts, and one bounded milestone per version through v025.
6. `08_op18_review.md` records the OP-18 prototype-oracle vs live Moscow operads mismatches.
7. `09_moscow_coverage_retirement.md` records Moscow source coverage and the retirement disposition; retirement itself is a separate later change.

`file_coverage_ledger.md` in the v0001 review and `file_inventory.tsv` in woland_swarm stay one source row each. Their external path bodies are not copied.
