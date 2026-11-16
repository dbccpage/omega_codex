# Checked accounts for the remaining archive-seed fragments

Pin `dbccpage/H3V7N5QF` at `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Core Lean only. No Mathlib. These modules are Lake roots. They are not DAG nodes.
Seventeenth is `recovery=full` by the DER-503 refutation. No other `derivations.tsv` row is `recovery=full`.

The ninth Rust census is `relation_orbit_counts` and `relation_burnside_counts` in `checks_g10::h3_accounts`.
For `n = 2` and two relations, that walk matches `two_term_count` through total 10, including totals 7 and 8 past the shipped bound.
`two_term_orbits` is the L1 four-tuple reversal walk. At total 2 it is a different count from `two_term_count`.
`comb(15, 7) / 2` drops the swap-fixed term and is not `two_term_count(8)`.

`cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g10` passed on `h3_accounts` (10), `h3_remaining_accounts` (8), `h3_seed_ninth_tenth` (3), `h3_seed_seventh_eighth` (3), `h3_seed_third_fourth` (2), `h3_seed_twentyfourth_fifth` (4), `h3_seed_twentysecond` (5), and `h3_seed_twentythird` (3).
`lake build` of these ten modules completed before this census fix. The Lean sources were not edited after that build.
Named theorem axioms are `propext` and `Quot.sound`, or none. There is no `sorryAx`, no `Classical.choice`, and no `Lean.ofReduceBool`.

| Seed | Module | Task, class, and cost | What this fragment does not discharge |
| --- | --- | --- | --- |
| base | `H3AccountBase` | Separate the two anchors from a loop. Class: `givenA`, `givenB`, `looped`. Cost: explored rounds. Anchors cost 0. | The full pin orbit census. |
| second | `H3AccountSecond` | One swap of the arb edge is not a return. Class: names 0 and 1. Cost: number of renames. | The bound-3 pair search. |
| third | `H3AccountThird` | Later writing contains the earlier marks. Class: lists of marks. Cost: appended marks. | The whole third seed. |
| fourth | `H3AccountFourth` | Ordered count `r + 1`, and bra-once through `r = 100`. Class: indices `i ≤ r`. Cost: number of writings. Sum is 5151. | The whole fourth seed. |
| eighth | `H3SeedSeventhEighth` | Cost factors through the r-part. A zero name never reaches a positive name. Class: counted atoms and the name bit. Cost: `size + 2 * lost`. | `Eighth/Rename.lean` as a whole, and OWE-42. |
| ninth | `H3AccountNinth` | Closed form at totals 7 and 8. Class: two-term orbits with the fixed term. Cost: the displayed binomial quotient. | Identifying that count with the L1 four-tuple walk. |
| sixteenth | `H3AccountSixteenth` | Identify keeps the r count, s count, and recorded pairs, and loses one term. Class: four one-term states. Cost: recorded pairs. 16 pairs. | The committed Rust census of 27889. |
| twenty-second | `H3SeedTwentysecond` | Merge loses a term. A missing seventh read-back costs at least 2. Class: partner pairs and atoms below `n`. Cost: `phi = n + plain length`. | The full pair search. OWE-41 stays the DER-503 refutation. |
| twenty-third | `H3SeedTwentythird` | Ordered phi1 on the triangle is the shift sum 2. Cycle holonomy is 0. Class: the forward triangle and the map-back images. Cost: `n +` the least ordered shift sum. | Equality with Phi_1. |
| twenty-fourth | `H3AccountTwentyfourth` | A bystander survives identification. The supported series at 4 is not the dropped-fixed count. Class: three terms, and two-term norms through 5. Cost: a filled mark, and the orbit count. | The whole twenty-fourth seed. |

Seventh in `H3SeedSeventhEighth` repeats the counted seventh carrier already in `H3AccountSeventh`. It is the same task, class, and cost, kept so the eighth file can name both sources.
