# Team 3 verdict

AuthorityEffect: None. This note records the arbiter's close. It does not supersede a DAG claim, a register row, or a frozen archive.

Polls 1–15, with `Start-Sleep -Seconds 60`, ran from 2026-12-05T22:33:28-05:00 through 2026-12-05T22:47:38-05:00. Each looked for `prose.md`, `math.md`, `Witness.lean`, `example.py`, and `opposition.md` under `proposals/G21` through `proposals/G30`. Every directory was missing. The packets were filed after that window. A later listing, after 2026-12-05T23:13:39-05:00, showed all five of those files in each of G21–G30. The notes below judge that filing. No proof was added by the arbiter. `lake` and `cargo` were not run. `TOE.md` was not written.

Each `example.py` was run with the system Python after the files were in place. All ten exited 0.

| Packet | Verdict | What the filed packet does |
| --- | --- | --- |
| G21 | KEEP | `chsh(1, 1, 1, -1) = 4` as integer arithmetic, not a quantum bound |
| G22 | KEEP | `14 * 14 < 8 * (5 * 5)`, not a tuple and not `14 > 2 * 5` |
| G23 | KEEP | `14 > 2 * 5`, not the squared gap and not a chosen correlator row |
| G24 | KEEP | Q2 sum `3/5 + 3/5 + 4/5 - (-4/5) = 14/5`, row kept distinct |
| G25 | KEEP | Wigner sum `14/5`, and the Wigner tuple differs from the Q2 tuple |
| G26 | KEEP | Section 19.11 numerator sum `14` and tuple inequality with Q2 |
| G27 | KEEP | Constant loss `(3/20)` four times differs from the Q2 pairs |
| G28 | KEEP | Three numerator tuples pairwise unequal, each signed sum `14`; the two integer comparisons stay named and unmerged |
| G29 | KEEP_AS_KILL | No statement of `2 * sqrt 2`; the float line is labeled a decimal comparison; Lean proves `140 < 145` only |
| G30 | KEEP_AS_KILL | Two report shapes differ; `9 + 16 = 25`; the data do not select the Born rule |

The three rational declarations `g24`, `g25` and `g25_tuples_differ` depend on `Classical.choice` through the pinned `Rat` implementation. The later [dependency census](../REVIEW.md) records that exception to the charter. The source contains no explicit choice calls or unfinished proofs. G29 and G30 are the brief's refusal packets. They are not rewritten here as positive theorems. No `example.py` contains a Reply section.
