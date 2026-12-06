# 14. Seam

AuthorityEffect: None. Finite tables from the `KEEP` packets G31–G35. Not `TOE.md`. Not a new theorem.

| bound | in this section |
| --- | --- |
| source | `grok/team_4_seam/TEAM_VERDICT.md` |
| packets | G31–G35, each `KEEP` |
| `Reply` | none |
| `sorry`, `Classical.choice` | none |
| lake, cargo, `decide`, `omega` | not run |
| new theorem | no |
| wall, handover, hash law, `H1` | no |
| institutional standing | no |
| OWE-4264, O01–O05, DER-9304 | not discharged |
| Tsirelson attainment, Born uniqueness | not discharged |
| CODA, Prime, DDC | not executed |

## G31

Two carriers, one report, opposite decisions. No function of the report returns both decisions. Not a wall, a handover, or standing.

| sheet | row | carrier | report | decision |
| --- | --- | --- | --- | --- |
| prose.md, math.md | 0 | 0 | `r` | `no` |
| prose.md, math.md | 1 | 1 | `r` | `yes` |
| `Witness.lean`, `example.py` | 0 | 0 | `true` | `true` |
| `Witness.lean`, `example.py` | 1 | 1 | `true` | `false` |

| check | result |
| --- | --- |
| carriers differ | yes |
| report entries equal | yes |
| decisions differ | yes |
| a function of the report matches both decisions | no |
| code decision order | `true` then `false` |
| prose decision order | `no` then `yes` |
| those two orders | not the same writing |
| wall, handover, or standing | no |

## G32

Evaluation stays `true` while authorization flips. No function of the evaluation bit recovers both authorization bits. Not a hash law and not standing.

| sheet | row | carrier | evaluation | authorization |
| --- | --- | --- | --- | --- |
| prose.md, math.md | 0 | `false` | `true` | `false` |
| prose.md, math.md | 1 | `true` | `true` | `true` |
| `Witness.lean`, `example.py` | 0 | none | `true` | `true` |
| `Witness.lean`, `example.py` | 1 | none | `true` | `false` |

| check | result |
| --- | --- |
| evaluation on both rows | `true` |
| authorization bits | two different values |
| a function of the evaluation bit recovers both | no |
| code has a carrier column | no |
| code authorization order | `true` then `false` |
| math authorization order | `false` then `true` |
| hash law | no |
| standing | no |

## G33

A coboundary sums to `0` on the triangle. `e(0,0) = 1` is not that shape. The zero-elsewhere loop table stays in `math.md` and is not a separate Lean declaration. Not an `H1` theorem.

| sheet | `g(0)` | `g(1)` | `g(2)` | `e(0,1)` | `e(1,2)` | `e(2,0)` | `e(0,0)` | triangle |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `Witness.lean`, `example.py` sample | 0 | 2 | 5 | −2 | −3 | 5 | 0 | 0 |

| fact | where | value |
| --- | --- | --- |
| `e(x,y) = g(x) − g(y)` implies the triangle sum is `0` | Lean, for every `g : Fin 3 → Int` | `0` |
| Python box `gx, gy, gz` each in `−3..3` | `example.py` only | triangle `0`, diagonal `≠ 1` |
| `g(0) − g(0) = 1` | Lean | no such `g` |
| `H1` | none | not this packet |

Loop table in `math.md` only. Not a Lean declaration.

| `e(x,y)` | `y = 0` | `y = 1` | `y = 2` |
| --- | --- | --- | --- |
| `x = 0` | 1 | 0 | 0 |
| `x = 1` | 0 | 0 | 0 |
| `x = 2` | 0 | 0 | 0 |

| check on that math table | result |
| --- | --- |
| distinct-vertex triangle sums | `0` |
| equal to `g(x) − g(y)` for an integer `g` | no |
| integer repair of the coboundary shape | no |

## G34

Three edges, face count `0` then `1`, plus the arithmetic count `edges − vertices + 1 − faces`. A count, not a homology theorem.

| sheet | vertices | edges | open faces | filled face |
| --- | --- | --- | --- | --- |
| math.md | `{0, 1, 2}` | `01`, `12`, `02` | none | `012` |
| `Witness.lean`, `example.py` | `(0, 1, 2)` | `(0, 1)`, `(1, 2)`, `(2, 0)` | `()` | `(0, 1, 2)` |

| stage | vertices | edges | faces | `edges − vertices + 1 − faces` |
| --- | --- | --- | --- | --- |
| open | 3 | 3 | 0 | 1 |
| filled | 3 | 3 | 1 | 0 |

| numeral | what the packet says it is |
| --- | --- |
| the `1` inside `g34Count` | the one vertex list written there |
| open result `1` | that arithmetic count |
| filled result `0` | that arithmetic count |
| face-count rise | `1` |
| count drop | `1` |
| homology theorem | no |
| kernel, image, or Betti number | not computed |

Math.md writes the third edge as `02`. The code writes `(2, 0)`. This section does not identify those two writings.

## G35

Five Bool fields do not determine a standing bit. The bit may be stored `false` or `true` beside the same packet. That storage is not institutional standing. The math file's bit pattern is not the code's all-true five.

| sheet | report | jurisdiction | permission | procedure | appeal | standing |
| --- | --- | --- | --- | --- | --- | --- |
| math.md | `true` | `false` | `true` | `false` | `false` | `false` |
| code packet | `true` | `true` | `true` | `true` | `true` | not a field of the packet |
| code held without | `true` | `true` | `true` | `true` | `true` | `false` |
| code held with | `true` | `true` | `true` | `true` | `true` | `true` |

| check | result |
| --- | --- |
| five fields present in the code packet | yes |
| `standing` is a key of that five-field packet | no |
| the two code holdings have the same five fields | yes |
| the two code standing bits | `false` and `true` |
| a function of the five fields returns both standing bits | no |
| math pattern equals the code's all-true five | no |
| math.md applies an operation that sends standing to `true` | no |
| institutional standing granted | no |
| appeal, CODA, Prime, or DDC | no |
