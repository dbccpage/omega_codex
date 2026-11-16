# Checked accounts for the remaining archive-seed fragments

Pin `dbccpage/H3V7N5QF` at `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Core Lean only. No Mathlib.
Fragment files for these seeds are not Lake roots and not DAG nodes. They have no receipt.
The node below is the registered carrier.
Fifteen blocking rows of `derivations.tsv` are `recovery=full`. Ten stay `partial`: base, second, third, fourth, fifth, sixth, eighth, sixteenth, twentythird, and twentyfifth. Seventeenth is `recovery=full` by the DER-503 refutation.

The ninth Rust census is `relation_orbit_counts` and `relation_burnside_counts` in `checks_g10::h3_accounts`.
For `n = 2` and two relations, that walk matches `two_term_count` through total 10, including totals 7 and 8 past the shipped bound.
`two_term_orbits` is the L1 four-tuple reversal walk. At total 2 it is a different count from `two_term_count`.
`comb(15, 7) / 2` drops the swap-fixed term and is not `two_term_count(8)`.

`cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g10` passed on `h3_accounts` (10), `h3_remaining_accounts` (8), `h3_seed_ninth_tenth` (3), `h3_seed_seventh_eighth` (3), `h3_seed_third_fourth` (2), `h3_seed_twentyfourth_fifth` (4), `h3_seed_twentysecond` (5), and `h3_seed_twentythird` (3).
| Seed | Node | Task, class, and cost | What this fragment does not discharge |
| --- | --- | --- | --- |
| base | DER-9303 | Separate the two anchors from a loop. Class: `givenA`, `givenB`, `looped`. Cost: explored rounds. Anchors cost 0. | The full pin orbit census. |
| second | DER-9304 | One swap of the arb edge is not a return. Class: names 0 and 1. Cost: number of renames. | The bound-3 pair search. |
| third | DER-9305 | Later writing contains the earlier marks. Class: lists of marks. Cost: appended marks. | The whole third seed. |
| fourth | DER-9306 | Ordered count `r + 1`, and bra-once through `r = 100`. Class: indices `i ≤ r`. Cost: number of writings. Sum is 5151. | The whole fourth seed. |
| eighth | DER-9310 | Cost factors through the r-part. A zero name never reaches a positive name. Class: counted atoms and the name bit. Cost: `size + 2 * lost`. | `Eighth/Rename.lean` as a whole, and OWE-42. |
| ninth | DER-9311 | Closed form at totals 7 and 8. Class: two-term orbits with the fixed term. Cost: the displayed binomial quotient. | Identifying that count with the L1 four-tuple walk. |
| sixteenth | DER-9318 | Identify keeps the r count, s count, and recorded pairs, and loses one term. Class: four one-term states. Cost: recorded pairs. 16 pairs. | The committed Rust census of 27889. |
| twenty-second | DER-9323 | Merge loses a term. A missing seventh read-back costs at least 2. Class: partner pairs and atoms below `n`. Cost: `phi = n + plain length`. | The full pair search. OWE-41 stays the DER-503 refutation. |
| twenty-third | DER-9324 | Ordered phi1 on the triangle is the shift sum 2. Cycle holonomy is 0. Class: the forward triangle and the map-back images. Cost: `n +` the least ordered shift sum. | Equality with Phi_1. |
| twenty-fourth | DER-9325 | A bystander survives identification. The supported series at 4 is not the dropped-fixed count. Class: three terms, and two-term norms through 5. Cost: a filled mark, and the orbit count. | The whole twenty-fourth seed. |

The seventh carrier named beside the eighth fragment is not a separate node. DER-9309 is the registered seventh account.
