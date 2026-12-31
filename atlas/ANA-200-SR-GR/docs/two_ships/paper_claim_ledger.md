# Paper Claim Ledger — `012_gr_sr_gm_bell_aleph_one`

**AuthorityEffect:** None.
**Primary source:** [paper.md](paper.md)
The following historical build counts are source receipts. The original Rust crate, Paper012Claims module and separate stage audits were absent at migration. See [current coverage](consolidation_crosswalk.md).

**Rust verifier crate:** code/src/lib.rs (historical source), code/tests/paper_claims.rs (historical source) (`cargo test --offline`: `14` passed, `0` failed, `std` only)
**Lean 4 module:** lean/Paper012Claims.lean (historical source) (`lean` `4.33.0`, `import Init` only, `28` theorems, zero `sorry`/`admit`/custom axioms, exit `0`)
**Integrated receipts:** [docs/nemotron_ultra_op35_op10_receipt.md](nemotron_ultra_op35_op10_receipt.md) (`chatcmpl-dc6c9312-bd0c-4f1c-ba09-62044b574a87`), docs/stage6_audit_20261218.md (historical source) (`gen-1797645086-PQKJB9EDCRyLuGLrghjn`)

Status labels follow `paper.md` §0: `PROVED`, `CHECKED`, `CONDITIONAL`, `ASSUMED`, `CONJECTURE`, `REFUTED`, `NOT DERIVED`. The `Rust / Lean` column lists only executed checks in this directory; `—` means prose-only in `paper.md`.

## 1. Established Core Claims (`A-01`–`A-30` from `paper.md`)

| ID | Claim | Paper Status | Rust / Lean Check |
|---|---|---|---|
| `A-01` | Echo bounds `a ≺ b ≺ a'` and non-privileged local record structure | PROVED as record algebra | — |
| `A-02` | Archimedean/no-crossing repetition group embeds in `(R, +)` up to unit | CONDITIONAL | — |
| `A-03` | Unit invariance of echo product `K` and multiplicativity on relays | PROVED | — |
| `A-04` | Lossless stationary `(R,S,W)` presentation, origin-gauge cycle sums, relay coupling | PROVED within affine model | Rust `op06_origin_gauge_preserves_r_s_and_cycle_holonomy`, `op06_incomplete_four_cycle_gauge_invariance`, `op06_slope_holonomy_and_relay_dominance_obstructions`, `op06_exp04_relay_bound_and_cm_p03_full_derivation`; Lean `cycleSum3_gauge_invariant`, `cycleSum4_gauge_invariant`, `exp04_relay_bound_witness`, `op06_relay_dominance_gap` |
| `A-05` | Exact bilinear lift `B^(o)` and three-ship determinant factorization | PROVED | Rust `op06_hidden_null_residual_block_determinant`, `op06_exp04_relay_bound_and_cm_p03_full_derivation`; Lean `cm_p03_five_ship_prediction` |
| `A-06` | Degeneracy-safe quadratic signature and hidden-null countermodel (`CM-P-03`) | CHECKED/CONDITIONAL | Rust `op06_hidden_null_residual_block_determinant`, `op06_exp04_relay_bound_and_cm_p03_full_derivation`; Lean `cm_p03_cross_residual_det_neg_one`, `cm_p03_five_ship_prediction` |
| `A-07` | Recoverability criterion by reconstruction maps and fiber collisions | PROVED | — |
| `A-08` | Nonaffine unforced transverse comparison and scalar information loss | CHECKED | Rust `op07_bearing_separation_and_stage6_cm4_symmetry_check` |
| `A-09` | Flat inertial quadratic delay law and finite algebraic feasibility test | CONDITIONAL | Rust `op07_bearing_separation_and_stage6_cm4_symmetry_check`; Lean `stage6_cm4_asymmetry_witness` |
| `A-10` | Correctly paired stationary-point identity | PROVED within model | — |
| `A-11` | Conditional `kappa`-transformation family and normalized Lorentz branch | CONDITIONAL | — |
| `A-12` | Indefinite invariant `Q` and invariant-only collision | PROVED/CHECKED | — |
| `A-13` | Accumulated histories not fixed by endpoint factors | PROVED by countermodels | — |
| `A-14` | Minkowski reconstruction from affine inertia, cones, clocks, global assumptions | CONDITIONAL | — |
| `A-15` | Rindler flat countermodel and ruler/optical distinction | CHECKED | — |
| `A-16` | Nonnegative second difference for flat inertial squared separation; `(4,4,1) -> -3` | PROVED | Rust `a16_second_difference_rejects_flat_inertial_record`; Lean `exp09_second_diff_witness`, `affine_sq_second_diff_nonneg` |
| `A-17` | Route/loop equivalence exactly for invertible comparisons | PROVED | — |
| `A-18` | Causal → conformal, free fall → projective, EPS → Weyl | CONDITIONAL | — |
| `A-19` | Clock integrability requires exactness, not merely closedness | CONDITIONAL | — |
| `A-20` | CHSH bound `|S| <= 2` and positive-joint obstruction | PROVED | Rust `op08_chsh_deterministic_bound_and_isotropic_signed_mass`, `op35_pr_box_no_signaling_and_signed_weights`; Lean `chsh_det_bound`, `prBox_norm`, `prBox_no_signaling_alice`, `prBox_no_signaling_bob` |
| `A-21` | Exact PR/isotropic signed residuals (`N*(4)=1/2`, `N*(12/5)=1/10`, weights `3/16`, `-1/16`) | PROVED/CHECKED | Rust `op08_chsh_deterministic_bound_and_isotropic_signed_mass`, `op35_pr_box_no_signaling_and_signed_weights`; Lean `prSignedWeight16_values`, `prSignedWeight16_sum_and_neg_mass` |
| `A-22` | Finite and measure-theoretic square-root identities | PROVED | — |
| `A-23` | Layer-cake `sqrt(d_1)` embedding and failure of ordinary `L^1` Hilbert isometry | PROVED | — |
| `A-24` | Nonnegative squared-amplitude forgetting cannot repair CHSH | PROVED | — |
| `A-25` | Signed-real and real-plane interference representations | CHECKED within additive model | — |
| `A-26` | Conditional polarization and tensor-product closure (real local-tomography failure) | CONDITIONAL | Rust `op08_real_local_tomography_failure_witness`; Lean `op08_real_local_tomography_indistinguishable`, `op08_nonlocal_yy_distinguishes` |
| `A-27` | Independence of unequal histories and Bell infeasibility | CHECKED | — |
| `A-28` | Microcausal local-algebra model gives no-signaling with Bell compatibility | CONDITIONAL | Rust `op35_pr_box_no_signaling_and_signed_weights` (no-signaling check) |
| `A-29` | Explicit joint relativistic/quantum realization | CHECKED as model | — |
| `A-30` | Einstein dynamics, unique QM, and joint backreaction | NOT DERIVED | — |

## 2. Integrated Open-Problem Claims (`OP-3.5`, `OP-06`–`OP-10`, `paper.md` §4)

Source: [docs/nemotron_ultra_op35_op10_receipt.md](nemotron_ultra_op35_op10_receipt.md) and [paper.md](paper.md) §4 (audited; LLM prose alone is not treated as proof).

| ID | Claim | Status after Audit | Evidence / Rust & Lean Checks |
|---|---|---|---|
| `OP-3.5` | Bounded `J_Q` and `J_NS` compatibility; PR box separates `J_NS` from `J_Q`; `J_0` and `J_delta` finite tidal-phase exclusions; unrestricted drift blocks backreaction attribution | CLOSED ON BOUNDED / FINITE MODELS; general joint obstruction NOT DERIVED | Rust `op35_pr_box_no_signaling_and_signed_weights`, `op35_and_op09_tidal_phase_j0_and_j_delta_obstructions`; Lean `prBox_norm`, `prBox_no_signaling_alice`, `prBox_no_signaling_bob`, `prSignedWeight16_values`, `prSignedWeight16_sum_and_neg_mass`, `op35_j0_witness_nonzero`, `op35_j_delta_k2_contradiction` |
| `OP-06` | Original stationary `(R,S,W)` realization, normalized gauge group, 3- and 4-cycle holonomy, `EXP-04` relay bound (`2`), relay-order gap (`-1/24`), full `CM-P-03` derivation (`d45^2_pred = 64`, `delta45 = 1`, `det = -1`) | CLOSED ON FINITE WITNESSES; general graph solver open | **Audit correction (`S6-04`):** normalized `u_i = h_i/a_i`, `b_{ij}' = b_{ij} + a_j(u_j - u_i)`. Rust `op06_origin_gauge_preserves_r_s_and_cycle_holonomy`, `op06_incomplete_four_cycle_gauge_invariance`, `op06_slope_holonomy_and_relay_dominance_obstructions`, `op06_exp04_relay_bound_and_cm_p03_full_derivation`, `op06_hidden_null_residual_block_determinant`; Lean `cycleSum3_gauge_invariant`, `cycleSum4_gauge_invariant`, `exp04_relay_bound_witness`, `op06_relay_dominance_gap`, `cm_p03_five_ship_prediction`, `cm_p03_cross_residual_det_neg_one` |
| `OP-07` | Single bearing at `t = t_*` distinguishes inertial `(0,1,0)` from twirled `(sin θ, 0, cos θ)` sharing identical `(r, tau, F_12, F_21)`; corrected acceleration formula nonzero (`769/15625` on `(3/5, 4/5)`) | CLOSED ON FINITE WITNESS | Rust `op07_twirled_acceleration_nonzero_at_closest_approach`, `op07_bearing_separation_and_stage6_cm4_symmetry_check`; Lean `op07_bearing_distinction_scaled`, `stage6_cm4_asymmetry_witness` |
| `OP-08` | Local 3-MUB certificate vs bipartite local-tomography certificate (`rho_0 = I/4`, `rho_1 = (I + Y⊗Y)/4`); local tomography alone does not force complex QM | PARTIALLY CLOSED (counts `6`/`11` are upper bounds; minimality lower bounds open) | Rust `op08_chsh_deterministic_bound_and_isotropic_signed_mass`, `op08_real_local_tomography_failure_witness`; Lean `chsh_det_bound`, `op08_real_local_tomography_indistinguishable`, `op08_nonlocal_yy_distinguishes` |
| `OP-09` | Calibration-invariant tidal-phase residual (`Delta_{kk'}` algebraic and linear-phase second difference `p1+p3-2*p2`); bounded-drift rejection `|R| > 2*eps` and unbounded-drift countermodel | PARTIALLY CLOSED (`arccos` formula limited to principal branch `[0, pi]`, `V = 1`) | Rust `op35_and_op09_tidal_phase_j0_and_j_delta_obstructions`, `op09_shift_invariance_and_drift_bounds`; Lean `op35_j0_witness_nonzero`, `op35_j_delta_k2_contradiction`, `phaseSecondDiff_shift_invariant`, `phaseSecondDiff_linear_zero`, `op09_unbounded_drift_reproduces` |
| `OP-10` | One-loop joint record `(K_{ab}, Δφ)` separates metric `(Rot90, π/4)` from fixed flat `(I, 0)` and flat+drift `(I, π/4)`, not from adjustable flat transport; no backreaction identified | CLOSED ON DISCRETE KINEMATIC MODEL (differential-geometric phase integral open) | Rust `op10_one_loop_joint_discriminator`; Lean `op10_metric_ne_fixed_flat`, `op10_metric_ne_flat_drift`, `op10_metric_eq_adjustable_flat` |

## 3. Stage 6 Audit & Reconciliation Claims (`S6-01`–`S6-05`, `paper.md` §5)

Source: docs/stage6_audit_20261218.md (historical source) and [paper.md](paper.md) §5.

| ID | Disposition | Summary | Rust / Lean Check |
|---|---|---|---|
| `S6-01` | CONFIRMED | Agreement across `A-20`/`A-21`/`CM-P-03`/`A-28`–`A-30`, including exact PR signed weights `3/16` (`8x`), `-1/16` (`8x`), sum `1`, `N* = 1/2` | Rust `op35_pr_box_no_signaling_and_signed_weights`; Lean `prSignedWeight16_values`, `prSignedWeight16_sum_and_neg_mass` |
| `S6-02` | REJECTED (formula) | Stage 6 Countermodel #4 `L(s) = 9/8 s + 15/8 sqrt(s^2+16)` gives `102/8 != 48/8` at `s = ±3` (asymmetric conflation with directed `F(e)` vs symmetric centered `L(m) = 2 sqrt(v^2 m^2 + b^2)`) | Rust `op07_bearing_separation_and_stage6_cm4_symmetry_check`; Lean `stage6_cm4_asymmetry_witness` |
| `S6-03` | HELD | Unverified Rindler `H^2` / Schwarzschild `(2,1)` `B^(1)` signature extensions lie outside `paper.md` `EXP-06`/`A-15` | — |
| `S6-04` | CORRECTED | Normalized origin-gauge shift `u_i = h_i/a_i` (`b_{ij}' = b_{ij} + a_j(u_j - u_i)`) preserves `R_{ij}`, `S_{ij}`, and cycle sums of `W_{ij}` | Rust `op06_origin_gauge_preserves_r_s_and_cycle_holonomy`, `op06_incomplete_four_cycle_gauge_invariance`; Lean `cycleSum3_gauge_invariant`, `cycleSum4_gauge_invariant` |
| `S6-05` | DOWNGRADED | `{O_1, O_2, O_3}` retained as an organizing taxonomy, not a proved minimal/independent theorem | — |

## 4. Compact Correction Receipts (`CR-01`–`CR-20`)

All twenty correction receipts from `paper.md` §P.3 remain active without weakening: `CR-01` (`K=1` stationarity scope), `CR-02` (reciprocity experimental), `CR-03` (conformal-only null coords), `CR-04` (Rindler delay residual), `CR-05` (unforced nonaffinity), `CR-06` (paired stationary-point identity), `CR-07` (cell vs angle), `CR-08` (tidal non-uniqueness), `CR-09` (no empirical GR dynamics core), `CR-10` (projective line preservation), `CR-11` (Lorentz non-uniqueness), `CR-12` (route/loop invertibility), `CR-13` (PR signed residual `N*=1/2`), `CR-14` (`L^1 -> L^2` reparameterization), `CR-15` (real-plane vs complex phase), `CR-16` (polarization vs `x^4`), `CR-17` (tensor composition conditions), `CR-18` (clock holonomy not stipulated), `CR-19` (free-fall nonaffinity), `CR-20` (missing-context caution vs supplied arithmetic).

## 5. Research-Nugget Integrations (`RN-025`–`RN-029`, `paper.md` §6, 2026-12-25)

Registered at the evidence level each atom earns. Lean/Python owners predate
this section; the 2026-12-25 receipts are re-runs from this registration pass
(Lean `4.35.0`, pinned toolchain; Python replay
`atlas/ANA-300-TFQM/docs/ir/check_two_ship_memory.py`, exit `0`).

| ID | Claim (atomized) | Paper Status | Rust / Lean Check |
|---|---|---|---|
| `RN-025a` | Abstract witness: on `Hist3 = {Gc, Gs, Gr}` with proper-time record `T = (2,2,3)` and spin record `Q = (false,true,true)`, neither record's kernel refines the other's; no two-element carrier exhibits both failures | PROVED | Lean `Aleph.Counterexamples.p4_three_history_clock_spin_underdetermination` (built 2026-12-25, axioms `[propext, Quot.sound]`) |
| `RN-025b` | Physical reading: physical proper-time and restricted spin-transport records vary independently in the sense of RN-025a | ASSUMED (context) | — (programme record taxonomy, `paper.md` §1; not finite-checked; RN-025a does not establish realizability for any specific protocol) |
| `RN-026` | `e^{iP} = e^{-imc²ΔT/ħ} Ξ(W₁,W₂)` for the reunion phase `P`, proper-time difference `ΔT`, and spin-transport factor `Ξ` | CONDITIONAL | — (sole hypothesis is the priced Term: semiclassical propagator factorization, `paper.md` §6.2; no derivation of the factorization is claimed) |
| `RN-027` | The quotient `Q8 → Q8/{±1}` (owner: `Q8.rotation`) preserves the conjugation/rotation action and erases the sign distinction read by coherent interference (`1` vs `-1`: same rotation, contrasts `+1`/`-1`); no homomorphic section repairs it | PROVED / CHECKED | Lean `Aleph.TwoShipMemory.Q8.sign_loss`, `sign_composition`, `no_homomorphic_section`, `Aleph.IndependentComparison.rotationToContrastCollision` (each `[propext]`, re-run 2026-12-25); Python replay sign-collision line. Cross-registration of ANA-000 `TS-04` / ANA-300 IR review `TS-04` — same owners, not a duplicate claim |
| `RN-028a` | Joint classes for the Q8 contrast model by control menu: `3` (`[0]/[0]`), `5` (`cyclicI/[0]`), `8` (`cyclicI/cyclicJ`), `8` (all/all) | PROVED / CHECKED | Lean `Aleph.TwoShipMemory.Q8.joint_counts` (axioms `[propext, Classical.choice, Quot.sound]`, re-run 2026-12-25); Python replay reproduces joint `3,5,8,8`. General-`T` formula is a paper proof in the ANA-300 IR review `TS-03`, not re-derived here |
| `RN-028b` | Independent participants against unrestricted partners: any exact independent encoding is injective on the 8 histories, so ≥ 8 messages per ship; sending the history attains 8 | PROVED / CHECKED | Lean `Aleph.TwoShipMemory.Q8.local_encoders_injective` (`[propext, Quot.sound]`), `diagonal_left`, `diagonal_right` (`[propext]`), `Aleph.IndependentComparison.q8_minimum_messages` (`[propext, Quot.sound]`); Python replay per-ship `A = B = 8` in all four menu rows |
| `RN-029` | Determine sufficient retention without assuming a complete externally supplied description of all future comparison demands | OPEN | — (registered in the ANA-300 claim ledger, Part 4 register, entry `RN-029`; trivial non-solutions named there and in `paper.md` §6.5; no result claimed) |

## 6. Video Comparison of Comparisons (`TS-V-01`–`TS-V-12`, `paper.md` §7, 2026-12-31, revised after review)

Lean `fm/lean/Aleph/TwoShipsVideos.lean` (library `TwoShipsVideosSource`, Lean
`4.35.0`, core only, `29` theorems, axioms at most `[propext, Quot.sound]`,
built 2026-12-31 with `lean` directly on the module and its one import
`Aleph.«0.4.0.0.0.CyclePeriod»`, exit `0`; two hand mutants of the quantum
realization fail as they should). Rust `src/physics/relativity/two_ships_videos`
(`cargo test --offline`, `12` passed, `0` failed, std only, checked `i128`
rationals, no floats).

| ID | Claim | Paper Status | Rust / Lean Check |
|---|---|---|---|
| `TS-V-01` | Each film holds exactly the other ship's tick count; both agree on who aged | PROVED | Lean `videos_count_the_other_clock`; Rust `films_hold_the_other_clock_and_the_same_doppler_pair` |
| `TS-V-02` | Both films show the same rates `1/k` out, `k` back | PROVED | Lean `same_doppler_pair`; Rust same test (rates measured from frames) |
| `TS-V-03` | Turner's switch fraction is smaller than home's: symmetric `1/2` vs `k²/(k²+1)`, and every two-leg reunion with `k_out > 1 > k_back`; readable from the films only under the sampling condition, divided by an explicit reunion timestamp | PROVED (trajectory, general two-leg) / CHECKED (films, under `sampling_condition`) | Lean `turner_sees_switch_first`, `turner_first_two_leg`, `switch_fractions_equal_without_motion`; Rust `films_alone_decode_the_switch_under_the_sampling_condition` (refuses the sub-tick trip, the late-reunion trip `(3/2,3),(1/2,5/3)` and stationary `k = 1`) |
| `TS-V-04` | Reverse triangle: corner path shorter by `(a−b)²` squared ticks | PROVED | Lean `reverse_triangle_sq`, `home_minus_traveller`, `mismatch_pos`, `no_mismatch_without_motion`; Rust `reverse_triangle_and_tick_holonomy_on_the_census` |
| `TS-V-05` | Elapsed-tick cochain on parting→turn→reunion has period `−(k−1)²j`, not exact | PROVED | Lean `tick_period`, `tick_cochain_not_exact` (reuses `Aleph.CyclePeriod.exact_iff_period_zero`) |
| `TS-V-06` | Displacement closure and frame closure (composed `k_next/k_prev` from home and back is `1` for every leg list); leg Doppler product is not a frame test (`(2,16),(1/3,9)`: product `2/3`, loop `1`) ; closure follows from the supplied Minkowski construction (all leg frames against one reference), it does not select flatness; contrast `metric_induced_loop_sep` | PROVED (corrected; direction stated) | Lean `loop_closes`, `frame_changes_telescope`, `frame_loop_closes`, `frame_loop_not_leg_product`, `leg_ticks_sq`; Rust `frame_closure_is_not_the_leg_doppler_product` |
| `TS-V-07` | No area law: mismatch linear, area quadratic; equal area `105` with mismatch `1` vs `3` | PROVED | Lean `mismatch_linear_area_quadratic`, `no_area_law_witness`, `equal_area_unequal_mismatch`; Rust `no_area_law` |
| `TS-V-08` | With the trial-ID join fixed, table invariant under reordering either log and retimestamping; `S = 12/5`; breaking the join (swap two Bob outcomes) keeps local counts and gives `S = 2` | PROVED (restated) | Lean `chsh_table_perm_invariant`, `chsh_table_retimestamp`, `eta_table_chsh`, `join_matters`; Rust `bell_tables_with_a_fixed_trial_id_join` |
| `TS-V-09` | Joined table blind to aging, timestamps inside the trips (`200`, `160` ticks); light-ray schedule in Rust. Two scopes: Lean `5i`/`4i` is an in-bounds retagging witness, Rust executes the light-ray schedule; events are null-separated, so this is a flat realization under a supplied channel, not a Bell-locality test (that needs EXP-12's spacelike-separation record) | PROVED (corrected witness; scope stated) | Lean `chsh_blind_to_aging`; Rust `bell_table_cannot_see_who_aged` |
| `TS-V-10` | Within the §7 terms nothing gravitational is forced: the whole joint record has one flat realization | NOT DERIVED (decisive negative on the stated terms) | follows from TS-V-06, TS-V-08, TS-V-09, TS-V-11 |
| `TS-V-11` | Rational quantum realization of the `η = 3/5` table: `7/8 Φ⁺ + 1/8 Φ⁻`, `Z`/`X` against `(3Z ± 4X)/5` | PROVED | Lean `eta_table_is_quantum`, `rho_is_mixture_of_projectors`, `measurements_are_projective`; Rust `eta_table_has_a_rational_quantum_realization` |
| `TS-V-12` | Owed discriminating experiments: metric-induced contractible loop (`metric_induced_loop_sep`) or EXP-09 tidal test; joint transport+phase with fixed transport class (OP-10 limit); RN-026 cross record (CONDITIONAL, `ħ`, `m`, no `G`); VI.5 `M₁` residual | OPEN | — |

## 7. Two Gravitating Clocks (`TS-C-01`–`TS-C-12`, `paper.md` §8, 2026-12-31)

AuthorityEffect: None. Lean = `fm/lean/Aleph/TwoShipsClocks.lean` (Lean 4.35.0, core, axioms ⊆ `[propext, Quot.sound]`). Rust = `src/physics/relativity/two_ships` (24 tests, exact). Theorems here are about a circuit or a lattice action. The coherent response of gravity to a superposed source is a supplied term.

| ID | Claim | Status | Owner |
|---|---|---|---|
| `TS-C-01` | Mixed phase unchanged by row and column resets; zero exactly when it splits | PROVED | Lean `mixed_reset`, `mixed_reset_mod`, `mixed_zero_iff`; Rust `local_resets_keep_the_mixed_phase_and_move_the_score`, `retained_records_do_not_see_the_joint_phase` |
| `TS-C-02` | Scores `2√2, −2√2, √2`; zero without aging or without interaction; two distinct half scores | PROVED | Lean `score_operator`, `score_alice_pi`, `score_bob_pi`, `score_quarter_pi`, `score_no_aging`, `score_no_interaction`, `score_half_dwell`, `half_scores_differ`; Rust `three_photograph_scores`, `nulls`, `score_law_on_every_phase` |
| `TS-C-03` | `⟨YZ⟩ = +sin χ/2` on the Alice itinerary (design-note sign corrected) | PROVED | Lean `yz_alice`, `yz_no_aging` |
| `TS-C-04` | `V² + S/(2√2) = 1` on the Alice itinerary, no coupling constant | PROVED | Lean `visibility_concurrence`, `visibility_score_link`; Rust `visibility_and_score_are_linked_without_a_coupling` |
| `TS-C-05` | Separable states give `S ≤ √2` with trusted analyzers; feedback attains it and matches the aging sign and the quarter-turn score | PROVED | Lean `product_bound`, `mixture_bound`, `feedback_attains`; Rust `rivals` |
| `TS-C-06` | `S = √2(v_A + v_B)`; thresholds `1/2` (trusted) and `1/√2` (Bell); failures kept | CHECKED | Rust `coherence_budget`, `sampled_records_joined_by_trial_id` |
| `TS-C-07` | A fixed-background entangling circuit gives the same state on every protocol tested | CHECKED (algebraic identity) | Rust `rivals` |
| `TS-C-08` | Linearized 4D Regge static response is the lattice Laplacian exactly | CHECKED (exact polynomial identity); Lean OWED | Rust `kernel_identities_hold_as_polynomials`, `full_solve_at_generic_wave_vectors`, `a_changed_entry_breaks_the_identities` |
| `TS-C-09` | Mixed difference of four total branch energies `= −4πG ε_A ε_B G_lattice(R)`; supports cancel; reciprocity; held-out scores | CHECKED; bilinear core PROVED | Lean `mixed_of_quadratic_energy`, `source_probe_reciprocal`; Rust `four_branch_actions_reduce_to_the_lattice_newton_energy`, `held_out_scores_from_a_frozen_coefficient`, `larger_box_and_mesh` |
| `TS-C-10` | A battery beside either clock makes `χ = 0` | PROVED | Lean `battery_beside_clock`; Rust `a_battery_beside_the_clock_removes_the_effect` |
| `TS-C-11` | `T_π = hRc⁴/(2Gε²)`: `5.0×10⁴⁴ s` for Sr at 1 mm; `1.13 J` gap for one year | CHECKED (CODATA `G`) | Rust `interaction_time_in_si` |
| `TS-C-12` | Archive deficit and clock deficit share one phase-averaging form; the archive's amplitude and spreading are not forced; two free couplings fit both readings, four clocks test a shared one | CHECKED / NOT DERIVED (no value of `α`) | Lean `couplings_fit_any_pair`, `shared_coupling_factorizes`; Rust `archive_triangle_does_not_fix_its_amplitude`, `the_clocks_use_the_same_operation_with_a_two_point_measure`, `two_free_couplings_fit_the_two_linked_readings` |
