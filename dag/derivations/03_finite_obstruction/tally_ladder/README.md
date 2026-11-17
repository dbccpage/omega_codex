# DER-11100 · Tally ladder: exact gluing of two- and three-run tallies

Source: the c-cap tournament of 2026-11-17 (question: which independently motivated rule caps the isotropic CHSH correlator at 1/√2 and allows every value below it). Its winner, "shadow gluing", asks the DER-9165 gluing question of tallies of repeated runs instead of single runs. Two OpenAI referee and swarm rounds returned the exact two- and three-run values; this node books the parts that close in core Lean with integers only.

## Claim

Isotropic report: correlators c, c, c, -c on the contexts (A0,B0), (A0,B1), (A1,B0), (A1,B1), uniform singles, c = p/d with 0 ≤ p and 0 < d. A reader who keeps only the tally of each test over N independent runs sees, for each context, the N-fold convolution of the single-run table (1 + s·a·b·c)/4. The tallies **glue** when one nonnegative joint of the four tallies has exactly those four pair tables.

| N | tally values | gluing holds iff | value of c at the rung |
| --- | --- | --- | --- |
| 1 | ±1 | 2p ≤ d (DER-9161, DER-9165) | 1/2 |
| 2 | -2, 0, 2 | p² + 4pd ≤ 3d² | √7 − 2 ≈ 0.64575 |
| 3 | -3, -1, 1, 3 | forces p³ + 3pd² ≤ 2d³ (necessity only here) | root of c³ + 3c = 2 ≈ 0.59607 |

Fixtures: c = 3/5 glues at two runs and is refused at three; c = 13/20 is refused at two runs although 2·13² < 20², so the two-run rung is strictly below 1/√2.

## Proof

**Tables.** Two-run tables are stated by integer coefficient vectors on the atoms X = d², Y = p², Z = pd at scale 256X; three-run tables on U = d³, V = d²p, W = dp², Q = p³ at scale 64U. `tab2_conv` and `tab3_conv` prove that these are the convolutions of the single-run table d + s·a·b·p.

**Two-run necessity.** On every one of the 81 assignments of tallies, 2·#{contexts with (a,b) ≠ (0,0)} − S ≥ 0, where S is the CHSH sum of the tallies (`two_run_form`, `two_run_pointwise`, by kernel decision). Written on the pair tables and paired with the convolution tables it becomes Y + 4Z ≤ 3X (`two_run_cap`).

**Two-run sufficiency.** Two joints constant on the orbits of the sixteen relabelings that keep S: family A (zero tally, three-equal, mixed and pair orbits) for X ≥ 3Y, family B (zero, full, three-equal, mixed) for X ≤ 3Y. `famA_tables` and `famB_tables` check, coefficient by coefficient, that each reproduces every pair table; their weights are nonnegative exactly under the cap and (d − p)² ≥ 0, (d − p)(d + 3p) ≥ 0 (`two_run_joint`, `two_run_iff`).

**Three-run necessity.** On every one of the 256 assignments, 4 − 2·S(sign) ≥ 0, since the signs of odd tallies are four values ±1 (`three_run_form`, `three_run_pointwise`). This is CHSH on majority votes. Paired with the three-run tables it gives 3V + Q ≤ 2U, that is p³ + 3pd² ≤ 2d³ (`three_run_cap`).

## Receipts

What these results are booked against: independent repetition inside each context (that is what makes the observed tables convolutions), one nonnegative joint of the four tallies, and integer scaling. No Gaussian, limit, real number or inner product enters. √7 − 2 and the cubic root appear only through the integer inequalities.

## Not claimed here

- The three-run converse. A primal certificate at the cubic root was returned by the referee swarm (weights in t with t³ + 3t = 2); it is not yet checked here.
- c_N < 1/√2 for every N. A written proof exists (variance square plus irrationality of 1/√2) and is owed as Lean.
- c_N → 1/√2. Open. Numerically, for odd N the exact value matches the majority-vote CHSH threshold, and Sheppard's arcsine law would then give the limit, but sufficiency is not proved. Linear-programming values for N ≥ 4 are not booked.
- That the limit rule is new: in the limit, tally gluing is macroscopic locality (NPA level 1).

## Exact Lean and Rust correspondence

| Lean | Statement | Rust replay (`test_tally_ladder.rs`) |
| --- | --- | --- |
| `grid2_length`, `grid3_length` | 81 and 256 assignments | `grids_have_81_and_256_assignments` |
| `tab2_conv`, `tab3_conv` | coefficient tables are the convolutions | `tables_are_the_convolutions_of_one_run` (single runs enumerated, d ≤ 7, all p in [−d, d]) |
| `two_run_form`, `two_run_pointwise`, `three_run_form`, `three_run_pointwise` | certificates on every assignment | `certificates_are_nonnegative_on_every_assignment` |
| `two_run_cap`, `three_run_cap_atoms`, `three_run_cap` | certificate paired with the tables | `certificates_on_the_tables_are_the_caps`: 512(3d² − p² − 4pd) and 128(2d³ − 3d²p − p³), d ≤ 40 |
| `famA_tables`, `famB_tables`, `cell_lin` | both families reproduce the tables | `symmetric_families_reproduce_the_two_run_tables` |
| `two_run_joint`, `two_run_iff`, `famA_values`, `famB_values` | joint nonnegative exactly under the cap | `two_run_joint_is_nonnegative_exactly_below_the_cap` (d ≤ 60, pair tables exact) |
| `fixture_*` | 1/2, 3/5, 13/20, 59/100 | `fixtures_mark_the_two_rungs` (plus 1 < 2 < cap ordering for d ≤ 200) |

The remaining theorems are list-sum bookkeeping (`sum_map_add`, `sum_map_mul_left`, `sum_map_zero`, `sum_nonneg`, `pairing_eq`, `pairing_nonneg`, `pairing_tables`, `mul_lin2`, `mul_lin3`, `sq_self_nonneg`, `sq_expand`, `lowfac_expand`). All 36 theorems use no axioms beyond `propext` and `Quot.sound`. `test_tally_ladder_mutations.rs` holds eight statement mutations (cap moved to 2p² ≤ d², loosened caps, weakened certificates, a wrong family weight, a wrong table cell, 3/5 accepted at three runs); each fails to compile.
