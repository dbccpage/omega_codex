# DER-11100 · Tally ladder: exact gluing of two- and three-run tallies, and the cap at every N ≥ 1

Source: the c-cap tournament of 2026-11-17 (question: which independently motivated rule caps the isotropic CHSH correlator at 1/√2 and allows every value below it). Its winner, "shadow gluing", asks the DER-9165 gluing question of tallies of repeated runs instead of single runs. Two OpenAI referee and swarm rounds returned the exact two- and three-run values; this node books the parts that close in core Lean with integers only: both rungs as exact iffs, and the bound 2p² < d² on every gluing rational c at every number of runs N ≥ 1 (at N = 0 every report glues, `zero_runs_glue`).

## Claim

Isotropic report: correlators c, c, c, -c on the contexts (A0,B0), (A0,B1), (A1,B0), (A1,B1), uniform singles, c = p/d with 0 ≤ p and 0 < d. A reader who keeps only the tally of each test over N independent runs sees, for each context, the N-fold convolution of the single-run table (1 + s·a·b·c)/4. The tallies **glue** when one nonnegative joint of the four tallies has exactly those four pair tables.

| N | tally values | gluing holds iff | value of c at the rung |
| --- | --- | --- | --- |
| 1 | ±1 | 2p ≤ d (DER-9161, DER-9165) | 1/2 |
| 2 | -2, 0, 2 | p² + 4pd ≤ 3d² | √7 − 2 ≈ 0.64575 |
| 3 | -3, -1, 1, 3 | p³ + 3pd² ≤ 2d³ | root of c³ + 3c = 2 ≈ 0.59607 |
| every N ≥ 1 | every integer in [−N, N] (wrong-parity cells are 0) | forces 2p² < d² | at most 1/√2; every rational gluing c is strictly below |

Fixtures: c = 3/5 glues at two runs and is refused at three; c = 13/20 is refused at two runs although 2·13² < 20², so the two-run rung is strictly below 1/√2.

## Proof

**Tables.** Two-run tables are stated by integer coefficient vectors on the atoms X = d², Y = p², Z = pd at scale 256X; three-run tables on U = d³, V = d²p, W = dp², Q = p³ at scale 64U. `tab2_conv` and `tab3_conv` prove that these are the convolutions of the single-run table d + s·a·b·p.

**Two-run necessity.** On every one of the 81 assignments of tallies, 2·#{contexts with (a,b) ≠ (0,0)} − S ≥ 0, where S is the CHSH sum of the tallies (`two_run_form`, `two_run_pointwise`, by kernel decision). Written on the pair tables and paired with the convolution tables it becomes Y + 4Z ≤ 3X (`two_run_cap`).

**Two-run sufficiency.** Two joints constant on the orbits of the sixteen relabelings that keep S: family A (the zero tally and the orbits `orbThree`, `orbMixed`, `orbPair`) for X ≥ 3Y, family B (the zero tally and `orbFull`, `orbThree`, `orbMixed`) for X ≤ 3Y. `famA_tables` and `famB_tables` check, coefficient by coefficient, that each reproduces every pair table; their weights are nonnegative exactly under the cap and (d − p)² ≥ 0, (d − p)(d + 3p) ≥ 0 (`two_run_joint`, `two_run_iff`).

**Three-run necessity.** On every one of the 256 assignments, 4 − 2·S(sign) ≥ 0, since the signs of odd tallies are four values ±1 (`three_run_form`, `three_run_pointwise`). This is CHSH on majority votes. Paired with the three-run tables it gives 3V + Q ≤ 2U, that is p³ + 3pd² ≤ 2d³ (`three_run_cap`).

**Three-run sufficiency.** Two joints at eight times the table scale, constant on the orbits of the same sixteen relabelings: the low family (13 orbits) for 2p ≤ d, the high family (9 orbits) for d ≤ 2p under the cubic cap. Each orbit weight is a nonnegative combination of products of the factors d, p, d − 2p (low) or d, d − p, 2p − d (high), plus, for the high family, the cap 2d³ − 3d²p − p³ itself. `famLow_tables` and `famHigh_tables` check every pair table cell by kernel decision; `famLow_values`, `famHigh_values`, `famLow_nonneg`, `famHigh_nonneg` (with `lin3`, `fact3`, `le_of_cap`), `three_run_joint` and `three_run_iff` close the converse; its necessity half is `three_run_cap_scaled`, the cap applied to 8·tab3: a nonnegative joint with cells 8·tab3 exists iff p³ + 3pd² ≤ 2d³.

**Every N.** For N runs the tables are built by summing over all 4^N lists of single-run outcomes (`tabN`); `tabN_two` and `tabN_three` show they agree with the two- and three-run tables on the right-parity cells, and `tabN_parity` that every other cell is 0. With A0, A1, B0, B1 the tallies, the square (dA0 − p(B0 + B1))² + (dA1 − p(B0 − B1))² is nonnegative on every assignment (`sum_sq_form`, `cellForm_KN`). Paired with the tables it is a combination of the second moment R of one tally and the cross moments P_s (`table_pairing`, `mom_KN`), with d·P_s = s·p·R and R > 0 (`pp_ra`, `ra_pos`). Inside `all_runs_cap` this gives 0 ≤ 2dR(d² − 2p²); the value 2R(d² − 2p²) of the pairing itself is checked by the Rust replay and is not stated as a Lean theorem. So gluing forces d² ≥ 2p², and d² = 2p² has no integer solution with d ≠ 0 (`sq_two_zero`, by descent on |d|). Hence `all_runs_cap`: 2p² < d² for every N ≥ 1. N ≥ 1 is needed: at zero runs the only assignment is (0, 0, 0, 0) (`mem_vsN`) and every report glues, c = 1 included (`zero_runs_glue`). The strictness comes only from the irrationality of √2: it bounds every rational gluing c below 1/√2, but the supremum over c at a fixed N ≥ 4 could still equal 1/√2 as far as this node goes.

**The two rungs in the form of the every-N cap.** Because wrong-parity cells of `tabN` are 0, a nonnegative joint on {−N, …, N}⁴ with the N-run tables puts no weight on an assignment with a wrong-parity coordinate (`off_grid_zero`), and a joint on the right-parity grid extends by zero (`glue_parity`). `tabN` is homogeneous of degree N (`tabN_scale`), so `tabN 2` at (4d, 4p) is the two-run table at scale 256d² and `tabN 3` at (2d, 2p) is eight times the three-run table. Hence `two_run_iff_tabN` and `three_run_iff_tabN`: with the hypothesis of `all_runs_cap` read at (4d, 4p) for N = 2 and at (2d, 2p) for N = 3, the tallies glue iff p² + 4pd ≤ 3d², respectively iff p³ + 3pd² ≤ 2d³.

## Receipts

What these results are booked against: independent repetition inside each context (that is what makes the observed tables convolutions), one nonnegative joint of the four tallies, and integer scaling. The iffs are stated for integer joints at fixed scales: 256d² at two runs and 8·64d³ at three. `all_runs_cap` takes an integer joint at the scale (4d)^N of `tabN`, and `two_run_iff_tabN` and `three_run_iff_tabN` restate the two iffs in that form at those same two scales. The tables are homogeneous of degree N (`tabN_scale`; with `tabN_three`, 8·tab3 at (d, p) is tab3 at (2d, 2p)). Passing from a rational joint to one of these fixed scales, by clearing denominators and using this homogeneity, is the integer-scaling receipt and is not a separate Lean theorem. No Gaussian, limit, real number or inner product enters. √7 − 2 and the cubic root appear only through the integer inequalities.

## Not claimed here

- That the supremum of gluing c at a given N ≥ 4 is strictly below 1/√2: `all_runs_cap` gives this only for each rational c.
- The exact value of the rung for N ≥ 4. Linear-programming values are not booked.
- That the maximum over real c is attained at the cubic root. Everything here is stated for rational c = p/d.
- c_N → 1/√2. Open. Numerically, for odd N the exact value matches the majority-vote CHSH threshold, and Sheppard's arcsine law would then give the limit, but sufficiency is not proved.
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
| `three_run_joint`, `three_run_iff`, `famLow_tables`, `famHigh_tables`, `famLow_nonneg`, `famHigh_nonneg` | three-run joint at 8× scale, nonnegative exactly under the cubic cap | `three_run_families_reproduce_eight_times_the_tables`, `three_run_joint_is_nonnegative_exactly_below_the_cubic_cap` (d ≤ 60) |
| `mom_succ`, `ra_eq`, `ra_pos`, `pp_ra` | n-run moments: M = (4d)^n, R = nM, d·P_s = s·p·R | `n_run_moments_follow_the_square_moment` (n ≤ 6, d ≤ 6; it also assembles the pairing 2R(d² − 2p²) from these moments) |
| `grid_coord`, `sum_sq_form`, `cellForm_KN` | the square written on the pair tables is the sum of two squares on every assignment | `the_square_on_every_assignment_and_its_pairing_with_the_n_run_tables` (every assignment of {−n, …, n}⁴, n ≤ 3, d ≤ 4) |
| `table_pairing`, `mom_KN` | the square paired with the n-run tables is its moment over run lists; 2R(d² − 2p²) over the four contexts | `the_square_on_every_assignment_and_its_pairing_with_the_n_run_tables` (tables rebuilt from run lists, n ≤ 4, d ≤ 5) |
| `tabN_two`, `tabN_three`, `tabN_parity`, `seqs_parity` | n-run tables extend the two- and three-run tables and are 0 on wrong-parity cells | `n_run_tables_extend_the_two_and_three_run_tables` (tables rebuilt from all 4^n run lists, as `tabN` builds them, for n ≤ 4) |
| `sq_two_zero`, `all_runs_cap` | d² = 2p² only at d = 0, so 2p² < d² at every N ≥ 1 | `two_p_squared_is_never_d_squared` (d ≤ 20000) |
| `zero_runs_glue` | at zero runs every report glues | `the_two_and_three_run_joints_extend_by_zero_to_n_run_joints` (every table is 1 at (0, 0), d ≤ 5) |
| `tabN_scale`, `wt_scale`, `seqs_length`, `off_grid_zero`, `glue_parity`, `two_run_iff_tabN`, `three_run_iff_tabN` | the two- and three-run iffs in the form of `all_runs_cap` | `the_two_and_three_run_joints_extend_by_zero_to_n_run_joints` (the right-parity part of {−n, …, n}⁴ is the small grid; the two- and three-run joints extended by zero have the tables `tabN` at (4d, 4p), d ≤ 8, and at (2d, 2p), d ≤ 9; all four families occur, the high three-run one at (7, 4) and (9, 5) only; the restriction direction is replayed only through the Lean proof) |
| `three_run_cap_scaled`, `cell_lin4`, `ev4_sc8`, `famLow_values`, `famHigh_values`, `lin3`, `fact3`, `le_of_cap` | the three-run converse's scaling, coefficient and factor steps | covered by the two three-run rows above |
| `fixture_*` | 1/2, 3/5, 13/20, 59/100 | `fixtures_mark_the_two_rungs` (plus 1 < 2 < cap ordering for d ≤ 200) |

The remaining theorems of the 97 are list-sum and moment bookkeeping: `sum_map_add`, `sum_map_mul_left`, `sum_map_zero`, `sum_nonneg`, `pairing_eq`, `pairing_nonneg`, `pairing_tables`, `mul_lin2`, `mul_lin3`, `sq_self_nonneg`, `sq_expand`, `lowfac_expand`, `sum_flatMap`, `sum_congr`, `sum_ite_zero`, `sum_ite`, `sum_ite2`, `sum_swap`, `mom_congr`, `mom_add`, `mom_mul`, `mom_shift`, `mom_zero`, `mm_succ`, `ra_succ`, `rb_succ`, `pp_succ`, `mm_pos`, `ra_nonneg`, `mem_ints`, `ints_nodup`, `mem_vsN`, `vsN_nodup`, `seqs_range`, `term_le_sum`, `sum_filter`. All use no axioms beyond `propext` and `Quot.sound`.

`test_tally_ladder_mutations.rs` holds eighteen mutations, each of which makes a definition or a stated theorem false: the two-run cap moved to 2p² ≤ d², the two-run cap tightened to Y + 5Z ≤ 3X (3/5 glues and breaks it), the three-run cap tightened to p³ + 3pd² ≤ d³ (1/2 glues and breaks it), two weakened certificates, wrong family weights at two and three runs, a wrong table cell, 3/5 accepted at three runs, the three-run iff loosened, the all-N cap moved to 1/√3, √1 called irrational, the all-N cap with N ≥ 0 in place of N ≥ 1 (zero runs glue at every c, `zero_runs_glue`), the cross moment without s, the two-run `tabN` identity at half its scale, the two-run iff in the form of `all_runs_cap` moved to 2p² ≤ d², and the wrong-parity lemma with parity replaced by the residue mod 3. Each fails to compile with a Lean error. A failed compile shows that the proof no longer goes through; it does not by itself show which statement is false. For the three iff rows (the two-run cap at 2p² ≤ d² in both forms and the loosened three-run iff) the first error is a type mismatch or an `omega` step in a part of the proof that does not depend on the truth of the new right side; that these three statements are false follows from `two_run_iff` with `fixture_thirteen_twentieths` and `fixture_below_cap` (c = 13/20) and from `three_run_iff` with `fixture_three_fifths_refused_at_three` (c = 3/5, where 177 ≤ 250), but the three refutations are not themselves theorems of the module. The compiling test runs only with `OMEGA_TEST_LEAN_MUTATIONS=1` and LEAN_PATH at the library build; the default run checks only that every anchor occurs once, and the gated receipt records the full run.
