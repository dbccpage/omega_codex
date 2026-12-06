# Team 1 verdicts

All ten packets had `prose.md`, `math.md`, `Witness.lean`, `example.py`, and `opposition.md`. No Lean, Python, prose, math, or opposition file was edited. No `lake` or `cargo` run. `TOE.md` was not written.

| Id | Verdict | Close |
| --- | --- | --- |
| G01 | KEEP | `Difference` and `ZeroRelation` match in prose and Lean. |
| G02 | KEEP | Sameness is `Z (D x y)` in prose and Lean. |
| G03 | KEEP | Diagonal zero plus a failed zero test yields inequality, with no converse. |
| G04 | KEEP | The pair relation, the offer of `false`, and the exclusion match. Opposition describes a different sheet. |
| G05 | KEEP | One point whose self-comparison is outside zero is not self-sameness, and the point remains that point. |
| G06 | KILL | Prose and math use `D x y = x` with zero on `false`, including `false` against `true`. Lean and Python use `x != y`, so `false` against `true` is not zero. |
| G07 | KEEP | A `Prod.fst` transcript of `(false, false)` and `(false, true)` cannot return both inputs. |
| G08 | KEEP | Parties who read only the first coordinate miss the second-coordinate difference. |
| G09 | KEEP | A right-factor switch changes the `Prod.snd` comparison and not the `Prod.fst` comparison. |
| G10 | KEEP_AS_KILL | Equal reports beside unequal decisions, finite separation only, and no black-wall declaration. |
