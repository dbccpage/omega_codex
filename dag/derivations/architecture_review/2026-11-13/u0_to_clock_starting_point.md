# Starting-Point Audit: From Unpointed to Finite Clock Synchronization and Relativity Precursors

- **Base revision (`origin/main`)**: `9a6199e628c06f77fca7aa9ed64929b2484f94d7`
- **Reference merges**: PR #186 (`dcbf57371d24afe5b592cae5ca52b1f8331b351c`, registering `DER-384`) and PR #197 (`75febc8e5a9997f1c16413f587fcf29f426e295d`, head `77f58231f430068a7d3674ed1e7051a71e8b7aef`, zero review comments or threads)
- **Scope and authority**: Read-only starting-point audit and premise ledger (`AuthorityEffect: None`). No DAG node, Atlas ledger entry, Lake target, Cargo manifest, or historical verification receipt is modified by this slice.

This note audits the checked dependency chain in Omega Codex from the directionless single-orbit floor (`Unpointed`) through finite additive clock synchronization (`DER-384`), the 1+1D rational Lorentz boost slice (`RationalLorentzBoost`), and the discrete curvature and Bianchi precursors (`DER-53`, `TFQ-0682`), separating what is already derived in Lean 4.33.0 and exact rational Rust from the admissions required for finite special relativity (Milestone 2) and finite simplicial / weak-field Lorentzian gravity (Milestone 3 and `IMG-08`).

---

## 1. Claim-Hygiene Categories Across the Chain

Following repository rules, this audit keeps **formal distinction**, **structural obstruction**, **operational specification**, and **performed witnessing** separate at every rung:

| Category | Role in the `Unpointed` to Relativity-Precursor Chain | Representative Checked Artifacts |
|---|---|---|
| **Formal distinction** | Algebraic, quotient, and order equivalences on declared carriers without asserting physical realization. | `Unpointed` map-class singleton (`unique_map_class`) and orientation prices (`DER-800`..`DER-803`, `DER-400`, `DER-402`); `IncidenceIdentity` quotient completeness (`completion_iff_no_local_collapse`); `Succession` potential telescoping (`duration_potential`, `exact_duration_path_independent`) and `PathAction` additivity (`DER-343`); `ClockComparison` potential characterization (`matched_readouts_iff_potential`, `potential_iff_closed_sums_zero`, `potentials_differ_by_constant`); `RationalLorentzBoost` interval invariance (`boost_preserves_interval`, `three_fifths_boost_preserves_interval`); `DER-53` combinatorial Gauss-Bonnet (`discrete_gauss_bonnet_triangulated_surface`); `TFQ-0682` linear restriction cancellation (`regge_bianchi_identity_unconditional`). |
| **Structural obstruction** | Checked countermodels and impossibility results showing what supplied local data fail to determine or glue. | `Unpointed` exchange-invariant end-selection refutation (`no_invariant_selection`); `IncidenceIdentity` recurrence underdetermination (`same_local_identity_different_recurrence`) and 3-link collapse (`three_links_have_no_completion`); `PathAction` non-gradient witness (`lop_not_a_difference`); `ObserverDescent` admissibility failure (`equality_constraint_countermodel_no_global`); `C4` contextual non-gluing (`specker_no_section`, `pr_no_section`); `ClockComparison` nonzero cycle residual `13/12` (`nonzero_cycle_obstructs`, `triangle_inconsistent`); `DER-53` `OBL-R03` cochain-curvature vs Regge-deficit split and `OBL-R01` uncalibrated spacing causal-class shift (`obl_r01_causal_character_depends_on_uncalibrated_spacing`) plus Manhattan vs Euclidean cone anisotropy (`obl_r01_manhattan_vs_euclidean_light_cone_anisotropy`). |
| **Operational specification** | Typed interfaces and refusal-aware finite algorithms that consume declared records and return structured outcomes. | `Presentation`, `Memory` (`retrieve_store`), `Evaluator`, `ObserverPacket`, and `ObservationReceipt` (`Observer.lean`, `TFQ-0589`); `ClockPresentation`, `Tick`, and `EventMatch` (`ClockComparison.lean`, `DER-384`); `MatchedReadouts` and `closed_comparison_sum` (`code/rust/src/wdp/clock_comparison.rs`, which checks closed comparison walks only and exports no potential solver; spanning-tree potential extraction is test-local `solve_clock_potential` in `code/rust/tests/m1_starting_point_audit.rs`); `duration_sum` and `check_exact_path_independence` (`code/rust/src/wdp/chapters/ch07_duration_clocks.rs`). |
| **Performed witnessing** | Deterministic software replay receipts binding exact source digests, Lean 4.33.0 axiom footprints, and finite Rust test runs (`AuthorityEffect: None`). | **Zero physical device, signal, clock, or gravitational witnessing occurs in this chain.** Software execution evidence consists solely of committed Lean receipts (`clock_comparison.json`, `wdp_discrete_gauss_bonnet_verification.json`, `po_curvature_regge_bianchi_verification.json`, `C2_UnnamedStructure.json`, `C4_QuantumFork.json`, `incidence_identity_verification.json`), `rust_verification.json`, and this slice's `docs/evidence/m1_starting_point_receipt.json` paired with `code/rust/tests/m1_starting_point_audit.rs`. |

---

## 2. Verified Chain from `Unpointed` to `DER-384`

Every Lean theorem in the table below compiles under pinned `leanprover/lean4:v4.33.0` with axiom footprint contained in `{propext, Quot.sound}` (zero `Classical.choice`, zero `sorryAx`).

| Rung / Layer | Module & Registered Node | Key Checked Declarations | Axioms | Rust Counterpart | Additional Premise Admitted at This Step |
|---|---|---|---|---|---|
| **A1. Directionless floor (`Unpointed`) & orientation price** | [`UnnamedStructure.lean`](../research/unnamed_structure/C2/UnnamedStructure.lean) (`DER-800`, `OWE-202`, `OWE-203`), [`Presentations.lean`](../research/unnamed_structure/C2/Presentations.lean) (`DER-801`), [`OrientationPrice.lean`](../research/unnamed_structure/C6/OrientationPrice.lean) (`DER-803`), [`LocatedCellPrices.lean`](../lean4/WitnessedDifference/LocatedCellPrices.lean) (`DER-400`), [`PointingExtraction.lean`](../lean4/WitnessedDifference/PointingExtraction.lean) (`DER-402`) | `Ends`, `Unpointed`, `unique_occurrence`, `raw_maps_not_unique`, `unique_map_class`, `no_invariant_selection`, `orient_initial`, `extraction_iff_binary_selection`, `pointingExtraction_iff_uniqueChoice`, `per_object_orientation_iff_unique_choice_bool` | `[]` to `[propext, Quot.sound]` | [`m1_starting_point_audit.rs`](../code/rust/tests/m1_starting_point_audit.rs) (`group_b_u0_free_involution_orientation_ambiguity`) | Host logic (`OWE-01` / `S0_lean_core_host`) and free single-orbit carrier (`OWE-203`). Selecting a distinguished end `a : p.H` or `[DecidableEq p.H]` is an extra admission; uniform orientation across all `Unpointed` costs `BinarySelection` / `UniqueChoiceBool`. |
| **A2. Cross-incidence identity & recurrence** | [`IncidenceIdentity.lean`](../lean4/IncidenceIdentity.lean) ([receipt](../dag/derivations/integration/lean_receipts/incidence_identity_verification.json), [note](incidence_identity.md); no `DER-*` node ID) | `Pole`, `LocallyDistinct`, `Identified`, `NoLocalCollapse`, `RespectsLinks`, `same_local_identity_different_recurrence`, `completion_iff_no_local_collapse`, `quotient_factorization`, `forced_identity_iff`, `possible_identity_iff`, `three_links_force_collapse`, `three_links_have_no_completion`, `each_two_links_have_completion` | `[]` to `[propext, Quot.sound]` | [`distinction.rs`](../code/rust/tests/spine/distinction.rs), [`m1_starting_point_audit.rs`](../code/rust/tests/m1_starting_point_audit.rs) (`group_b_incidence_identity_recurrence_and_three_link_collapse`) | Multi-incidence index `I` (`Pole I := I × Bool`) and explicit cross-incidence relation `links : Pole I → Pole I → Prop` (generating `Identified links` via `Identified.link`); local noncollapse within each incidence leaves occupant recurrence across incidences open. |
| **B1. Directed succession & path duration** | [`Succession.lean`](../lean4/WitnessedDifference/Succession.lean) (`TFQ-0550`, `TFQ-0551`) | `FinitePath`, `FinitePath.duration`, `duration_append`, `duration_potential`, `exact_duration_path_independent`, `immediateSuccession_not_transitive_witness`, `constitutiveOrder_trans`, `constitutiveOrder_irrefl_of_m3` | `[]` to `[propext]` | [`ch07_duration_clocks.rs`](../code/rust/src/wdp/chapters/ch07_duration_clocks.rs) (`duration_sum`, `check_exact_path_independence`) | Directed `Next` step relation and edge `weight` function are supplied as data (`OWE-07`: no endogenous step generation; `OWE-03`, `OWE-04` for retention and non-frozen runs). |
| **B2. Additive path action & cyclic phase** | [`PathAction.lean`](../lean4/WitnessedDifference/PathAction.lean) (`DER-343`, [receipt](../dag/derivations/08_succession/lean_receipts/wdp_path_action_verification.json)) | `pairing_invariant`, `additive_is_action`, `additive_unique`, `action_tells_paths_apart`, `lop_not_a_difference`, `pathPhase_eq_pow_action`, `sign_of_path`, `phase_forgets_action` | `[]` to `[propext, Quot.sound]` | [`m1_starting_point_audit.rs`](../code/rust/tests/m1_starting_point_audit.rs) | Per-step additive cost (`S5_additive_cost_target`) and cyclic phase carrier; supplies no variational stationarity (`IMG-06`) and no physical clock law (`IMG-02`). |
| **B3. Observer retention & non-authority** | [`Observer.lean`](../lean4/WitnessedDifference/Observer.lean) (`TFQ-0589`, [receipt](../dag/derivations/06_wdp/lean_receipts/wdp_observer_verification.json)) | `Retention`, `Presentation`, `Memory`, `Evaluator`, `ObserverPacket`, `ObserverPacket.report_reaccessible`, `ObservationReceipt`, `AcceptedObservation` (`status_ne_refuse`, `status_ne_reject`), `acceptance_does_not_entail_authority`, `presentation_blind_spot` | `[]` to `[propext]` | [`witness.rs`](../code/rust/src/wdp/witness.rs) (`Registration`, `make_witness`, `verify_witness`) | Explicit `Presentation` (`ObserverPacket.report`), `Memory` (`retrieve_store : ∀ report, retrieve (store report) = some report`), and `Evaluator`; evaluator acceptance confers no external authority. |
| **B4. Constructive rational field `Q`** | [`FiniteHermitianization.lean`](../lean4/WitnessedDifference/FiniteHermitianization.lean) (`TFQ-0617`, [receipt](../dag/derivations/06_wdp/lean_receipts/wdp_finite_hermitianization_verification.json)) | `RawRat`, `Q := Quotient RawRat.setoid` (`Rat`), constructive field operations, decidable linear order, `rat_ring` | `[]` to `[propext, Quot.sound]` | [`core_types.rs`](../code/rust/src/wdp/core_types.rs) (`Rat = BigRational`) | Exact integer-ratio arithmetic (`0 < den`; `equiv_refl` and `equiv_symm` use `[]`, `add_resp`/`sub_resp`/`mul_resp` use `[propext]`, and the remaining 126 quotient/Hermitian theorems use `[propext, Quot.sound]`). Closed under `+`, `-`, `*`, `/`, but not under general square roots (e.g., `(dt, dx) = (2, 1)` has `dt^2 - dx^2 = 3`, which has no square root in `Q`). |
| **C1. Pointwise & contextual gluing vs loop holonomy** | [`ObserverDescent.lean`](../lean4/WitnessedDifference/ObserverDescent.lean) (`DER-43`, `TFQ-0678`), [`LocalDifference.lean`](../research/unnamed_structure/C4/LocalDifference.lean) (`DER-809`), [`ContextualModels.lean`](../research/unnamed_structure/C4/ContextualModels.lean) (`DER-810`), [`NaturalSectionHolonomy.lean`](../lean4/WitnessedDifference/NaturalSectionHolonomy.lean) (`DER-132`), [`RootGaugeNormalization.lean`](../lean4/WitnessedDifference/RootGaugeNormalization.lean) (`DER-47`, `TFQ-0632`) | `constrained_glue_iff_union_admissible`, `equality_constraint_countermodel_no_global`, `classical_iff_glues`, `two_binary_tables_glue`, `specker_no_section`, `pr_no_section`, `section_iff_loops_fixed`, `finite_obstruction_certificate_complete` | `[]` to `[propext, Quot.sound]` | [`cochains.rs`](../code/rust/src/wdp/cochains.rs), [`obstruction.rs`](../code/rust/src/wdp/obstruction.rs) | Explicit cover selector `owner` or rooted `Forest` data avoids choice; separates pointwise overlap agreement from groupoid loop holonomy and additive coboundary exactness. |
| **C2. Finite clock synchronization (`DER-384`)** | [`ClockComparison.lean`](../lean4/WitnessedDifference/ClockComparison.lean) (`DER-384`, [Lean receipt](../dag/derivations/06_wdp/clock_comparison/lean_receipts/clock_comparison.json), [note](../dag/derivations/06_wdp/clock_comparison/README.md)) | Structures: `ClockPresentation`, `Tick`, `EventMatch`, `Graph`; defs/abbrevs: `EventMatch.offset`, `Graph.Walk`, `Graph.sum`, `Graph.RootWalks`, `Graph.Potential`, `Graph.reverseWalk`, `Graph.shiftOrigin`, `triangle`, `triangleWalk`; all 18 theorems: `tick_retained`, `Tick.readout_advances`, `EventMatch.equalized_iff`, `matched_readouts_iff_potential`, `sum_of_potential`, `potential_iff_closed_sums_zero`, `finite_connected_potential_iff`, `nonzero_cycle_obstructs`, `potentials_differ_by_constant`, `origin_shift_of_readouts`, `potential_add_constant`, `sum_shiftOrigin`, `closed_sum_shiftOrigin`, `potential_shiftOrigin`, `exactness_shiftOrigin_iff`, `triangle_cycle_sum`, `each_pair_satisfiable`, `triangle_inconsistent` | `[propext, Quot.sound]` | [`clock_comparison.rs`](../code/rust/src/wdp/clock_comparison.rs) (`MatchedReadouts`, `closed_comparison_sum` only; no library potential solver), [`tests/port/wdp/clock_comparison.rs`](../code/rust/tests/port/wdp/clock_comparison.rs) ([Rust receipt](../dag/derivations/06_wdp/clock_comparison/rust_verification.json)) | Monotone rational `ClockPresentation` readouts on a common unit scale, declared `EventMatch` pairs (no global event ID), and constant antisymmetric offsets on a bidirected comparison graph (`potential_iff_closed_sums_zero` takes explicit `Graph.RootWalks` data on `V`, whereas `finite_connected_potential_iff` on `Fin n` eliminates propositional `∀ v, Nonempty (g.Walk root v)` into `Prop` via `select_fin_walks` without `Classical.choice`). Solves additive clock-origin synchronization only; leaves rate differences, signal protocols, spatial coordinates, and worldline proper time open. |

### 2.1 Structural Contrast: Declared Comparison Graph vs. Elapsed Worldline Duration

`DER-384` ([`ClockComparison.lean`](../lean4/WitnessedDifference/ClockComparison.lean)) and Chapter 7 path duration ([`Succession.lean`](../lean4/WitnessedDifference/Succession.lean), [`ch07_duration_clocks.rs`](../code/rust/src/wdp/chapters/ch07_duration_clocks.rs)) reuse the same `FinitePath.duration` fold over different carriers with distinct algebraic, directional, and physical roles, verified side by side in [`m1_starting_point_audit.rs`](../code/rust/tests/m1_starting_point_audit.rs) (`group_b_sync_potential_vs_elapsed_worldline_duration`):

| Property | Declared Clock-Comparison Graph (`ClockComparison.Graph`) | Elapsed Worldline Duration (`Succession.FinitePath.duration` + Proper-Time Witness) |
|---|---|---|
| **Vertices & directedness** | Clock carriers `v : V` connected by **bidirected reversible** comparison edges (`reverse : ∀ {a b}, edge a b → edge b a`). | Spacetime events along a **directed irreversible** history (`Next : Event → Event → Prop`, `Δt_i > 0`). |
| **Edge weight & sign law** | Antisymmetric origin-offset difference `offset (reverse e) = -offset e` (`left_readout - right_readout` in `Q`, arbitrary sign). | Strictly positive witnessed leg proper duration `τ_i > 0` satisfying `τ_i^2 = Δt_i^2 - Δx_i^2` (`duration_sum` refuses negative weights with `RefusalCode::InvalidInput`). |
| **Exactness & vertex potential** | Exact iff every closed walk sums to `0` (`potential_iff_closed_sums_zero`, `finite_connected_potential_iff`), yielding a synchronization potential `p : V → Q` (`offset e = p b - p a`) unique up to one additive constant on each connected component (`potentials_differ_by_constant`). | **Path-dependent** across non-collinear timelike histories between the same endpoint events; admits **no** spacetime event potential `Φ : Event → Q` (`rank(d0) = 2 < 3 = rank([d0 \| [4, 4, 10]])`). |
| **Gauge & frame transformation** | Closed-walk sums and exactness are invariant under independent per-clock origin shifts `Graph.shiftOrigin` (`closed_sum_shiftOrigin`, `exactness_shiftOrigin_iff`). Within any single inertial frame, coordinate time `t` forms an exact vertex potential (`check_exact_path_independence`), yet its endpoint difference is **frame-dependent**: `10 - 0 = 10` in the rest frame vs `25/2 - 0 = 25/2` in the `3/5`-boosted frame. | Each witnessed leg duration `τ_i > 0` is **Lorentz-invariant** across normalized orthochronous boosts (`boost_preserves_interval`), so summed worldline proper time agrees across frames (`10` and `4 + 4 = 8` in both frames). |
| **Concrete `(0, 0) → (10, 0)` control** | Coordinate-synchronized clocks compared at departure `E_0 = (0, 0)` (`(0, 0)`, offset `0`) and reunion `E_2 = (10, 0)` (`(10, 10)`, offset `0`) have closed comparison sum `0`. | Direct history `[(0, 0), (10, 0)]` elapses `τ = 10`, whereas broken history `[(0, 0), (5, 3), (10, 0)]` (boosted to `[(0, 0), (4, 0), (25/2, -15/2)]`) elapses `τ = 4 + 4 = 8`. Comparing proper-time readouts `(0, 0)` at departure and `(10, 8)` at reunion produces closed comparison residual `0 - (10 - 8) = -2 ≠ 0`, confirming that zero origin-synchronization offset at endpoints does not equalize elapsed worldline duration. |

### 2.2 Concrete Analysis of the `1/2 + 1/3 + 1/4 = 13/12` Triangle Fixture

The canonical 3-clock control `ClockComparison.triangle : Graph (Fin 3)` (`ClockComparison.lean:268–305`, mirrored in [`tests/port/wdp/clock_comparison.rs`](../code/rust/tests/port/wdp/clock_comparison.rs) and `Group A` of [`m1_starting_point_audit.rs`](../code/rust/tests/m1_starting_point_audit.rs)) isolates pure cohomological loop holonomy from local clock-order or pairwise-matching defects:

| Oriented Comparison Edge `a → b` | Matched Readouts `(r_a, r_b)` | Forward Offset `r_a - r_b` | Reverse Offset `b → a` | Omitted-Edge Spanning Tree (Rooted at `p(0) = 0`) | Unique Tree Potential `(p(0), p(1), p(2))` | Residual on Omitted Edge `(r_a + p(a)) - (r_b + p(b))` |
|---|---|---|---|---|---|---|
| `0 → 1` (`AB`) | `(1/2, 0)` | `1/2` | `-1/2` | Omit `0 → 1` (keep `{1 → 2, 2 → 0}`) | `(0, -7/12, -1/4)` | `(1/2 + 0) - (0 + (-7/12)) = 13/12` |
| `1 → 2` (`BC`) | `(4/3, 1)` | `1/3` | `-1/3` | Omit `1 → 2` (keep `{0 → 1, 2 → 0}`) | `(0, 1/2, -1/4)` | `(4/3 + 1/2) - (1 + (-1/4)) = 13/12` |
| `2 → 0` (`CA`) | `(5/4, 1)` | `1/4` | `-1/4` | Omit `2 → 0` (keep `{0 → 1, 1 → 2}`) | `(0, 1/2, 5/6)` | `(5/4 + 5/6) - (1 + 0) = 13/12` |

1. **Strict local tick monotonicity on all three clocks**: Ordering the three matched events as `01`, then `12`, then `20` gives strictly increasing local readouts on every clock (`1/2 < 1` on clock `0`, `0 < 4/3` on clock `1`, and `1 < 5/4` on clock `2`), satisfying `ClockPresentation.advances` locally and ruling out tick-order reversal as the cause of inconsistency.
2. **Pairwise and spanning-tree satisfiability vs. global 3-cycle obstruction**: Every single-edge 2-clock comparison is satisfiable (`each_pair_satisfiable`), and deleting any one of the three edges yields an exact 2-edge spanning tree (`rank(d0_sub) = rank([d0_sub | offsets_sub]) = 2`) whose unique `p(0) = 0` potential concentrates the entire `13/12` discrepancy onto the omitted edge. Across all three edges simultaneously, the closed walk `triangleWalk : triangle.Walk 0 0` (`0 → 1 → 2 → 0`) evaluates to `1/2 + 1/3 + 1/4 = 13/12 ≠ 0` (`triangle_cycle_sum`), refuting `∃ p, triangle.Potential p` (`triangle_inconsistent`; Rouché-Capelli `rank(d0) = 2 < 3 = rank([d0 | (1/2, 1/3, 1/4)^T])`; cochain `d1 ω = [13/12]`; primal-dual L1 floor `phi1 = gamma2 = 13/12`). Replacing the third readout `(5/4, 1)` with `(5/4, 25/12)` changes offset `2 → 0` to `-5/6`, zeroes the cycle sum (`1/2 + 1/3 - 5/6 = 0`), and yields the gauge-unique family `p = (0, 1/2, 5/6) + c · (1, 1, 1)`.
3. **Invariance under independent per-clock origin shifts (`Graph.shiftOrigin`)**: Adding arbitrary independent origin shifts `origin : Fin 3 → Q` to each clock's readouts changes each directed offset `a → b` by the coboundary `origin a - origin b` (`origin_shift_of_readouts`) and shifts open walks `a →* b` by `origin a - origin b` (`sum_shiftOrigin`), while leaving every closed-walk sum (`closed_sum_shiftOrigin`, keeping `13/12` unchanged across all `5^3 = 125` shift triples in `group_a_origin_shift_invariance_exhaustive_grid`) and the existence of a global potential (`exactness_shiftOrigin_iff`, shifting any valid potential to `fun v => p v - origin v` via `potential_shiftOrigin`) invariant.

### 2.3 Consolidated Open-`Unpointed` Assumptions Ledger

`Unpointed` (`UnnamedStructure.lean`) supplies only a carrier `H` with a free involution `swap` (`swap (swap x) = x`, `swap x ≠ x`) and propositional single-orbit coverage (`oneOrbit`). Every structural ingredient required to state and solve clock synchronization — and, beyond it, relativistic kinematics — enters as an explicit downstream admission:

| Step Beyond `Unpointed` | What `Unpointed` Alone Leaves Open | Checked Obstruction or Countermodel | Where the Premise Is Admitted |
|---|---|---|---|
| **1. Local orientation / end selection** | Which of the two involution-paired ends of an unlabeled `Unpointed` carrier is initial (`-`) vs terminal (`+`). | `no_invariant_selection` & `raw_maps_not_unique` (`DER-800`): `swap` has `0` fixed points and `2` equivariant automorphisms; no `swap`-invariant Boolean readout separates the poles (`group_b_u0_free_involution_orientation_ambiguity`). | Pointed end `a : p.H` + `[DecidableEq p.H]` locally (`orient_initial`), or `BinarySelection` / `UniqueChoiceBool` uniformly (`DER-803`, `DER-402`). |
| **2. Cross-incidence recurrence & non-collapsing links** | Whether two locally distinct occurrences reuse the same occupant (`sharedFill`, `2` occupants) or introduce fresh occupants (`freshFill`, `4` occupants), and whether cross-incidence links preserve local pole separation. | `same_local_identity_different_recurrence`, `three_links_force_collapse`, `three_links_have_no_completion` (`IncidenceIdentity.lean`): the 3-link cycle `cycleLinks` (`(0, false) ~ (1, false) ~ (2, false) ~ (0, true)`) forces `(0, false) ~ (0, true)` (`group_b_incidence_identity_recurrence_and_three_link_collapse`). | Explicit `links : Pole I → Pole I → Prop` satisfying `NoLocalCollapse links` (`completion_iff_no_local_collapse`). |
| **3. Directed succession & multi-step runs** | Any asymmetric transition relation `Next`, transitive causal order, acyclicity (`M3`), or multi-step run generation. | `immediateSuccession_not_transitive_witness` (`Succession.lean`); `OWE-07` records absence of endogenous step generation. | External `Next : Vertex → Vertex → Prop`, acyclicity hypothesis `M3`, and step weights (`TFQ-0550`, `TFQ-0551`, `OWE-03`, `OWE-04`). |
| **4. Retained readout & non-authoritative evaluation** | Persistent trace storage and retrieval of past reports, plus separation of evaluator acceptance from external authority. | Unretained registration (`retained = false`) is refused by `make_witness` with `RefusalCode::NotRetained`; `presentation_blind_spot` & `acceptance_does_not_entail_authority` (`Observer.lean`). | `ObserverPacket` (`Presentation`, `Memory.retrieve_store`, `Evaluator`) with `AuthorityEffect: None` (`TFQ-0589`). |
| **5. Ordered rational value host `Q` & root closure** | Numerical tick differences, linear ordering, division, and square-root extraction. | `FiniteHermitianization.Q` (`TFQ-0617`) is closed under `+`, `-`, `*`, `/` but not square roots: future-timelike `(dt, dx) = (2, 1)` has `dt^2 - dx^2 = 3`, with `0` solutions `(p/q)^2 = 3` in `Q`. | Constructive quotient `Q := Quotient RawRat.setoid` (`TFQ-0617`); Milestone 2 must add explicit positive root witnesses `τ : Q` (`τ^2 = Δs^2`) or quadratic extensions. |
| **6. Declared event matching (`EventMatch`)** | Why two local events on distinct clocks correspond (co-location, two-way light/radar echo, or convention) without a global event ID. | `EventMatch Left Right` (`ClockComparison.lean:39`) is an uninterpreted pair; `OBL-R01` (`DER-53`) shows uncalibrated grid counts `(2, 3)` flip causal sign (`+7`, `0`, `-5`) across spacing conventions. | Supplied `matched : edge a b → EventMatch (Event a) (Event b)` (`DER-384`); Milestone 2 adds two-way null radar calibration. |
| **7. Common clock rate (affine unit-scale calibration)** | Whether two strictly monotone clocks advance at the **same unit rate** across multiple matched ticks so their difference stays constant. | **Affine clock-rate mismatch obstruction** (`group_b_affine_clock_rate_mismatch_and_retention_controls` in `m1_starting_point_audit.rs:563–640`): clocks `r_A(k) = k` and `r_B(k) = 2k + 1/2` both satisfy strict monotonicity (`r(k) < r(k + 1)`). A single match `m_0` at `k = 0` (`(0, 1/2)`, offset `-1/2`) admits additive potential `p = (0, -1/2)`, whereas adding `m_1` at `k = 1` (`(1, 5/2)`, offset `-3/2`) creates a 2-comparison closed loop `[m_0, m_1.reversed()]` on `|V| = 2` clocks with residual `(-1/2) - (-3/2) = 1 ≠ 0`, refused with `RefusalCode::CertificateMismatch` (while common-rate `r_C(k) = k + 1/2` keeps constant offset `-1/2`). Recovering `scale · r_B(k) + shift = r_A(k)` requires `≥ 2` ticks and affine rate calibration `(scale, shift) = (1/2, -1/4)` outside `ClockComparison.Graph`. | Constant per-edge `offset : edge a b → Q` in `ClockComparison.Graph` presupposes pre-calibrated common clock units. |
| **8. Vanishing loop holonomy (`∀ v w, g.sum w = 0`)** | Global consistency of pairwise-satisfiable offsets around cycles of length `≥ 3` (or `≥ 2` in multigraphs). | `triangle_cycle_sum = 13/12 ≠ 0` and `triangle_inconsistent` (`DER-384`). | Checked closed-walk zero condition in `potential_iff_closed_sums_zero` / `finite_connected_potential_iff`. |
| **9. Spatial rulers, invariant signal speed & gravitational coupling** | Spatial coordinates `x`, invariant cone speed `c`, orthochronous boost orientation `a > 0`, worldline proper-time law `τ^2 = Δt^2 - Δx^2`, and spacetime curvature dynamics. | Simultaneity shift `(0, 4) ↦ (-3, 5)`, twin-history split `10` vs `8`, and `OBL-R03` cochain-vs-Regge split (`DER-53`). | Deferred to Milestone 2 (finite special relativity), Milestone 3 (1+1D Lorentzian cell transport & weak-field lapse action), and `IMG-02` / `IMG-08`. |

---

## 3. Checked Relativity and Curvature Precursors

### 3.1 Merged PR #197 (`RationalLorentzBoost` — Unregistered Standalone Slice)

PR #197 (`77f58231f430068a7d3674ed1e7051a71e8b7aef`, merged at `75febc8e5a9997f1c16413f587fcf29f426e295d`) added three files without modifying `lakefile.toml`, `docs/lean_receipt_modules.json`, `dag/derivation_dag.json`, or `atlas/`:

1. [`fm/lean/Math/WitnessedDifference/RationalLorentzBoost.lean`](../lean4/WitnessedDifference/RationalLorentzBoost.lean) (`45` newline-terminated LF lines via `wc -l` / `str::lines().count()`, `1,735` bytes, SHA-256 `e9f5a0d7fac5cb42d046a2c1c58ad736b3ad173e8daf7aed27ab437c204a5521`):
   - Defines `squaredInterval (t x : Q) : Q := t * t - x * x`, `boost (a b t x : Q) : Q × Q := (a * t - b * x, a * x - b * t)`, and `threeFifthsBoost (t x : Q) : Q × Q := ((5 * t - 3 * x) / 4, (5 * x - 3 * t) / 4)`.
   - Establishes `boost_preserves_interval` (under hypothesis `a * a - b * b = 1`) and `three_fifths_boost_preserves_interval` (instantiating `a = 5 / 4`, `b = 3 / 4`), both with axiom footprint `[propext, Quot.sound]`.
   - Contains **no** velocity-parameterized boost (`paramBoost`), **no** proper-time leg structure (`ProperLeg`), **no** worldline additivity theorem, and **no** reverse-triangle inequality (`reverse_triangle`).
2. [`code/rust/tests/rational_lorentz_boost.rs`](../code/rust/tests/rational_lorentz_boost.rs) (`73` newline-terminated LF lines via `wc -l` / `str::lines().count()`, `2,366` bytes, SHA-256 `3fef2539b41047c85196ddb83846c77fe897686a575445ac2bebe7fa58408edb`):
   - Auto-discovered Cargo integration test in `omega_codex_kernels` checking `169` rational displacements `(t / 3, x / 5)` for `t, x ∈ -6..=6`, simultaneity non-invariance `(0, 4) ↦ (-3, 5)` (`s^2 = -16`), and two worldline histories between `(0, 0)` and `(10, 0)`: direct `[(0, 0), (10, 0)]` (`elapsed = 10`) vs broken `[(0, 0), (5, 3), (10, 0)]` (`elapsed = 4 + 4 = 8`) in both rest and `3/5`-boosted coordinates `[(0, 0), (4, 0), (25 / 2, -15 / 2)]`.
3. [`docs/rational_lorentz_boost.md`](../docs/rational_lorentz_boost.md) (`39` newline-terminated LF lines via `wc -l` / `str::lines().count()`, `2,138` bytes, SHA-256 `1f58c07b4680cc6f863460d5c893714f6dcf4861eb26d0933f41b726b10361ff`):
   - Documents the `c = 1` interval identity, the `10` vs `4 + 4 = 8` fixture, and the irrational-root boundary for general rational timelike displacements.

### 3.2 Discrete Cochain Curvature, Regge Split, Light-Cone Calibration (`DER-53`), and Algebraic Bianchi (`TFQ-0682`)

- **[`DiscreteGaussBonnet.lean`](../lean4/WitnessedDifference/DiscreteGaussBonnet.lean) (`DER-53`, 15 theorems)**:
  - *Tetrahedral cochain identities*: `cochain_curvature_of_coboundary_zero` (`d1 (d0 φ) = zeroCochain2`), `cochain_curvature_gauge_invariant`, `cochain_curvature_linear_scaling`, and `tetrahedral_bianchi_identity` (`bianchiCycleSum (d1 ω) = 0`).
  - *`OBL-R03` cochain-curvature vs Regge-deficit split*: `obl_r03_scaling_dichotomy_cochain_vs_regge`, `obl_r03_flat_hinge_with_arbitrary_cochain_curvature` (`k = 6` flat equilateral hinge with nonzero `d1 ω`), `obl_r03_zero_cochain_curvature_with_positive_regge_deficit` (`d1 (d0 φ) = 0` alongside positive `k = 3` tetrahedral Regge deficit), and `obl_r03_gauss_bonnet_vs_bianchi_sum_contrast` (nonzero total Regge deficit `12 * sixthTurn` vs zero Bianchi cycle sum).
  - *Combinatorial Gauss-Bonnet*: `discrete_gauss_bonnet_triangulated_surface` (`2 * E = 3 * F → sumK = 2 * E → 6 * V - sumK = 6 * (V - E + F)`) and `platonic_triangulated_gauss_bonnet`.
  - *`OBL-R01` lattice light-cone spacing calibration*: `obl_r01_any_light_cone_slope_by_spacing_calibration`, `obl_r01_spacing_calibration_injective`, `obl_r01_causal_character_depends_on_uncalibrated_spacing` (raw counts `(Nt, Nx) = (2, 3)` at `c = 1` evaluate to `+7 > 0` timelike, `0` null, or `-5 < 0` spacelike under lattice spacings `(2, 1)`, `(3, 2)`, `(1, 1)`), and `obl_r01_manhattan_vs_euclidean_light_cone_anisotropy` (`3^2 + 4^2 = 5^2 + 0^2 = 25` vs `3 + 4 = 7 ≠ 5`).
- **[`ReggeBianchi.lean`](../lean4/ProjectionObstruction/Curvature/ReggeBianchi.lean) (`TFQ-0682`, 2 theorems)**:
  - `regge_bianchi_identity_unconditional` and `regge_bianchi_flat_system` establish `reggeOperatorCoboundary r10 r21 r32 r31 r20 r30 x = 0` under the homogeneous subtraction-preserving premise `h_linear : ∀ u v, r10 (u - v) = r10 u - r10 v`. This cancellation is purely algebraic on restriction operators `Int → Int`; it introduces no metric edge lengths, Lorentzian signature, dihedral angles, or gravitational field equations, and fails when `r10` is affine non-homogeneous (e.g., `r10 u = 2 * u + 1` yields residual `1 ≠ 0`).

### 3.3 Exact Exported Lean & Rust Interface for Milestone 2

Milestone 2 imports `WitnessedDifference.ClockComparison` and `WitnessedDifference.RationalLorentzBoost` directly without duplicating or modifying either file. Below is the complete public surface at `9a6199e628c06f77fca7aa9ed64929b2484f94d7`.

#### A. [`fm/lean/WitnessedDifference/ClockComparison.lean`](../lean4/WitnessedDifference/ClockComparison.lean) (`namespace WitnessedDifference.ClockComparison`)

Imports `WitnessedDifference.FiniteHermitianization` (`Q`), `WitnessedDifference.Observer` (`ObserverPacket`), and `WitnessedDifference.Succession` (`FinitePath`). Note that the `AddCommGroup Q` instance at line `84` and `triangleWeight` at line `268` are `private`, so downstream modules summing `Q`-valued `FinitePath` durations outside `Graph.sum` should supply their own local `AddMonoid Q` / `AddCommGroup Q` instance. All `18` public theorems below have verified axiom footprint `[propext, Quot.sound]`:

```lean
-- 4 Public Structures
structure ClockPresentation (Event Trace Verdict : Type) where
  observer : ObserverPacket Event Q Trace Verdict
  next : Event → Event → Prop
  advances : ∀ {a b}, next a b → observer.report a < observer.report b

structure Tick {Event Trace Verdict : Type} (clock : ClockPresentation Event Trace Verdict) where
  before : Event
  after : Event
  registered : clock.next before after

structure EventMatch (Left Right : Type) where
  left : Left
  right : Right

structure Graph (V : Type) where
  edge : V → V → Prop
  reverse : ∀ {a b}, edge a b → edge b a
  offset : ∀ {a b}, edge a b → Q
  antisym : ∀ {a b} (e : edge a b), offset (reverse e) = -offset e

-- 9 Public Definitions & Abbreviations
def EventMatch.offset {L LT LV R RT RV : Type} (m : EventMatch L R)
    (left : ClockPresentation L LT LV) (right : ClockPresentation R RT RV) : Q :=
  left.observer.report m.left - right.observer.report m.right

abbrev Graph.Walk {V : Type} (g : Graph V) := FinitePath g.edge

def Graph.sum {V : Type} (g : Graph V) {a b : V} (w : g.Walk a b) : Q :=
  w.duration g.offset

abbrev Graph.RootWalks {V : Type} (g : Graph V) (root : V) := ∀ v, g.Walk root v

def Graph.Potential {V : Type} (g : Graph V) (p : V → Q) : Prop :=
  ∀ {a b} (e : g.edge a b), g.offset e = p b - p a

def Graph.reverseWalk {V : Type} (g : Graph V) : {a b : V} → g.Walk a b → g.Walk b a

def Graph.shiftOrigin {V : Type} (g : Graph V) (origin : V → Q) : Graph V

def triangle : Graph (Fin 3)

def triangleWalk : triangle.Walk 0 0

-- All 18 Public Theorems (each with axiom footprint [propext, Quot.sound])
theorem tick_retained {Event Trace Verdict : Type}
    (clock : ClockPresentation Event Trace Verdict) (event : Event) :
    clock.observer.memory.retrieve (clock.observer.memory.store (clock.observer.report event)) =
      some (clock.observer.report event)

theorem Tick.readout_advances {Event Trace Verdict : Type}
    {clock : ClockPresentation Event Trace Verdict} (tick : Tick clock) :
    clock.observer.report tick.before < clock.observer.report tick.after

theorem EventMatch.equalized_iff {L LT LV R RT RV : Type} (m : EventMatch L R)
    (left : ClockPresentation L LT LV) (right : ClockPresentation R RT RV) (u v : Q) :
    left.observer.report m.left + u = right.observer.report m.right + v ↔
      v - u = m.offset left right

theorem matched_readouts_iff_potential {V : Type} {Event Trace Verdict : V → Type}
    (g : Graph V) (clock : ∀ v, ClockPresentation (Event v) (Trace v) (Verdict v))
    (matched : ∀ {a b}, g.edge a b → EventMatch (Event a) (Event b))
    (recorded : ∀ {a b} (e : g.edge a b), g.offset e = (matched e).offset (clock a) (clock b))
    (p : V → Q) :
    (∀ {a b} (e : g.edge a b),
      (clock a).observer.report (matched e).left + p a =
        (clock b).observer.report (matched e).right + p b) ↔ g.Potential p

theorem sum_of_potential {V : Type} (g : Graph V) (p : V → Q) (hp : g.Potential p)
    {a b : V} (w : g.Walk a b) : g.sum w = p b - p a

theorem potential_iff_closed_sums_zero {V : Type} (g : Graph V) {root : V}
    (paths : g.RootWalks root) :
    (∃ p, g.Potential p) ↔ ∀ v (w : g.Walk v v), g.sum w = 0

theorem finite_connected_potential_iff {n : Nat} (g : Graph (Fin n)) {root : Fin n}
    (connected : ∀ v, Nonempty (g.Walk root v)) :
    (∃ p, g.Potential p) ↔ ∀ v (w : g.Walk v v), g.sum w = 0

theorem nonzero_cycle_obstructs {V : Type} (g : Graph V) {v : V} (w : g.Walk v v)
    (nonzero : g.sum w ≠ 0) : ¬ ∃ p, g.Potential p

theorem potentials_differ_by_constant {V : Type} (g : Graph V) {root : V}
    (connected : ∀ v, Nonempty (g.Walk root v)) {p q : V → Q}
    (hp : g.Potential p) (hq : g.Potential q) :
    ∀ v, q v = p v + (q root - p root)

theorem origin_shift_of_readouts (left right u v : Q) :
    (left + u) - (right + v) = (left - right) + (u - v)

theorem potential_add_constant {V : Type} (g : Graph V) {p : V → Q}
    (hp : g.Potential p) (constant : Q) :
    g.Potential (fun v => p v + constant)

theorem sum_shiftOrigin {V : Type} (g : Graph V) (origin : V → Q)
    {a b : V} (w : g.Walk a b) :
    (g.shiftOrigin origin).sum w = g.sum w + (origin a - origin b)

theorem closed_sum_shiftOrigin {V : Type} (g : Graph V) (origin : V → Q)
    {v : V} (w : g.Walk v v) : (g.shiftOrigin origin).sum w = g.sum w

theorem potential_shiftOrigin {V : Type} (g : Graph V) (origin : V → Q)
    {p : V → Q} (hp : g.Potential p) :
    (g.shiftOrigin origin).Potential (fun v => p v - origin v)

theorem exactness_shiftOrigin_iff {V : Type} (g : Graph V) (origin : V → Q)
    {root : V} (paths : g.RootWalks root) :
    (∃ p, (g.shiftOrigin origin).Potential p) ↔ ∃ p, g.Potential p

theorem triangle_cycle_sum : triangle.sum triangleWalk = 13 / 12

theorem each_pair_satisfiable {a b : Fin 3} (e : triangle.edge a b) :
    ∃ p : Fin 3 → Q, triangle.offset e = p b - p a ∧
      triangle.offset (triangle.reverse e) = p a - p b

theorem triangle_inconsistent : ¬ ∃ p, triangle.Potential p
```

#### B. [`fm/lean/Math/WitnessedDifference/RationalLorentzBoost.lean`](../lean4/WitnessedDifference/RationalLorentzBoost.lean) (`namespace WitnessedDifference.RationalLorentzBoost`)

Imports `WitnessedDifference.FiniteHermitianization` (`Q`, `rat_ring`). Because this file is outside `lakefile.toml`'s default `roots` and includes top-level `#print axioms` commands at lines `42–43`, Milestone 2 modules importing `WitnessedDifference.RationalLorentzBoost` under `lake env lean` should ensure its `.olean` artifact is built into `.lake/build/lib/lean/WitnessedDifference/RationalLorentzBoost.olean` (or pass `-L` / `LEAN_PATH` appropriately). Both public theorems have verified axiom footprint `[propext, Quot.sound]`:

```lean
-- 3 Public Definitions
def squaredInterval (t x : Q) : Q := t * t - x * x

def boost (a b t x : Q) : Q × Q := (a * t - b * x, a * x - b * t)

def threeFifthsBoost (t x : Q) : Q × Q :=
  ((5 * t - 3 * x) / 4, (5 * x - 3 * t) / 4)

-- 2 Public Theorems (each with axiom footprint [propext, Quot.sound])
theorem boost_preserves_interval (a b : Q) (normalized : a * a - b * b = 1) (t x : Q) :
    squaredInterval (boost a b t x).1 (boost a b t x).2 = squaredInterval t x

theorem three_fifths_boost_preserves_interval (t x : Q) :
    squaredInterval (threeFifthsBoost t x).1 (threeFifthsBoost t x).2 =
      squaredInterval t x
```

#### C. [`code/rust/src/wdp/clock_comparison.rs`](../code/rust/src/wdp/clock_comparison.rs) (`wdp::clock_comparison`)

```rust
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MatchedReadouts {
    pub left_clock: usize,
    pub right_clock: usize,
    pub left_readout: Rat,
    pub right_readout: Rat,
}

impl MatchedReadouts {
    pub fn offset(&self) -> Rat;    // &self.left_readout - &self.right_readout
    pub fn reversed(&self) -> Self; // swaps left/right clocks and readouts
}

pub fn closed_comparison_sum(walk: &[MatchedReadouts]) -> Outcome<Rat>;
```

---

## 4. Explicit Lower Bounds and Extremality Triples

Every minimum or extremality claim referenced in this audit states its **task**, **comparison class**, and **cost measure**:

| Result / Target | Task | Comparison Class | Cost Measure & Minimum / Extremum |
|---|---|---|---|
| **`Unpointed` end-selection floor (`DER-800`, `DER-803`)** | Select a distinguished end `a : p.H` inducing an initial oriented presentation `orient p a`. | Involution-equivariant procedures acting on unlabeled single-orbit `Unpointed` carriers without external marks. | Symmetry-breaking admissions / choice principles: `0` admissions fail (`no_invariant_selection`); `1` pointed end `a : p.H` plus `[DecidableEq p.H]` suffices locally (`orient_initial`), while uniform selection across all carriers is equivalent to `BinarySelection` (`extraction_iff_binary_selection`) and per-object existence in `Prop` is equivalent to `UniqueChoiceBool` (`per_object_orientation_iff_unique_choice_bool`). |
| **Half-exchange carrier floor ([`QuantumFork.lean`](../research/unnamed_structure/C4/QuantumFork.lean), `DER-807`)** | Extend the partner involution `p.ends.swap` of a supplied `p : Unpointed` to the square of an endomap `r : Y → Y` along an injective map `j : p.H → Y` (`∀ x, r (r (j x)) = j (p.ends.swap x)`). | Arbitrary carrier types `Y : Type` equipped with an injective embedding `j : p.H → Y` (`∀ x y, j x = j y → x = y`) and an endomap `r : Y → Y` satisfying the square condition (no finiteness hypothesis on `Y` is assumed in `half_exchange_needs_four`). | Number of pairwise-distinct inhabited elements in `Y`: `p.H` itself admits no internal half-exchange (`no_internal_half_exchange`); every realizing `(Y, j, r)` exhibits at least `4` pairwise-distinct elements `a, b, c, d : Y` (`half_exchange_needs_four`), and `Bool × Bool` (`|Bool × Bool| = 4`) attains `4` via `diagonalBit` and `fourCycle` (`four_point_half_exchange`). |
| **3-link cross-incidence completion floor (`IncidenceIdentity`)** | Admit a locally distinct occupant assignment `fill : Pole (Fin 3) → A` (`∀ i, fill (i, false) ≠ fill (i, true)`) satisfying `RespectsLinks (cycleLinks keep) fill` for an occupant carrier `A : Type`. | Subsets `keep : Fin 3 → Prop` of the 3-edge relation `cycleLinks` (`cycleFrom` / `cycleTo`: `(0, false) ~ (1, false)`, `(1, false) ~ (2, false)`, `(2, false) ~ (0, true)`) across arbitrary occupant carriers `A : Type` (all `2^3 = 8` subsets enumerated in `m1_starting_point_audit.rs`). | Number of omitted links from `cycleLinks (fun _ => True)`: `0` omitted links force `Identified (cycleLinks (fun _ => True)) (0, false) (0, true)` (`three_links_force_collapse`) and admit no completion for any carrier `A` (`three_links_have_no_completion`); omitting `1` link (`keep := fun edge => edge ≠ omitted`) suffices for every `omitted : Fin 3` via the 2-element `Bool` assignment `fillAfterOmitting omitted` (`each_two_links_have_completion`). |
| **Clock synchronization graph floor (`DER-384`)** | Exhibit pairwise-satisfiable antisymmetric rational clock-comparison offsets that admit no global additive origin potential `p : V → Q`. | **Simple** finite connected bidirected comparison graphs (`ClockComparison.Graph V` with `Prop`-valued `edge : V → V → Prop`, irreflexive `∀ v, ¬ edge v v`, and antisymmetric offsets `offset (reverse e) = -offset e`, storing at most one offset per unordered clock pair `{a, b}`), contrasted against repeated-record comparison multigraphs (`&[MatchedReadouts]`). | Clock count `|V|` and simple-graph cycle rank `beta_1 = |E_undir| - |V| + 1`: in the **simple-graph** class, `|V| ≤ 1` has `0` edges and `|V| = 2` has `1` unordered pair (always satisfiable via `each_pair_satisfiable`), so the minimum obstructed simple graph has `|V| = 3` clocks and `beta_1 = 1` cycle (`triangle`, `triangle_inconsistent`), where omitting any `1` comparison edge restores exactness on all `3` two-edge spanning trees (`m1_starting_point_audit.rs`; general arbitrary-`n` tree exactness is a mathematical consequence of `potential_iff_closed_sums_zero`, not a separate Lean `IsTree` theorem). By contrast, when **parallel / repeated records** per pair are permitted (`&[MatchedReadouts]`), `|V| = 2` clocks with `2` mismatched comparisons already obstruct a potential (`group_b_affine_clock_rate_mismatch_and_retention_controls`). |
| **Triangle L1 clock-repair floor (`DER-384` + `wdp::obstruction`)** | Minimize total discrepancy between `triangle` offsets `(1/2, 1/3, 1/4)` and coboundary differences `p b - p a` across the 3 oriented cycle edges `(0 → 1, 1 → 2, 2 → 0)`. | All rational vertex potentials `p : Fin 3 → Q`. | Unit-weighted L1 residual norm `∑_{e ∈ {(0,1),(1,2),(2,0)}} |offset_e - (p b - p a)|`: minimum is `13 / 12` (`phi1 = 13 / 12`, certified by dual circulation `gamma2 = 13 / 12` in `m1_starting_point_audit.rs`). |
| **Piecewise-inertial proper-time extremality (Milestone 2 target)** | Connect two future-timelike-separated events `A, C` in calibrated 1+1D Minkowski coordinates `Q × Q`. | Single inertial timelike leg `[A, C]` vs broken multi-leg future-timelike paths `[A, B, C]` with witnessed positive rational leg durations `τ_i > 0`, `τ_i^2 = Δt_i^2 - Δx_i^2`. | Summed elapsed proper duration `∑_i τ_i`: maximized by the unaccelerated 1-leg history (`τ_direct ≥ τ_broken`, strict for non-collinear break points, instantiated by `10 > 4 + 4 = 8` in `rational_lorentz_boost.rs`). |

---

## 5. DAG and Atlas Alignment Check at `9a6199e6`

| Node ID | Bucket & `status_detail` | `dag/derivation_dag.json` Span (`9a6199e6`) & Edges | Atlas Claim Ledger Anchor | Checked Artifacts & Current Scope Boundary |
|---|---|---|---|---|
| **`DER-384`** | `DERIVED` · `LEAN4_AND_RUST_VERIFIED` | Lines `41393–41444`; incoming `requires_admission` from `OWE-01` and `derives` from `TFQ-0551`, `TFQ-0589`, `TFQ-0617` (`research_map_refs`: `N14`, `RT-07`). | [`#der-384`](../atlas/atlas_claim_ledger.md#der-384) | `ClockComparison.lean` (18 theorems), `clock_comparison.rs`, `clock_comparison.json`, `rust_verification.json`. Synchronizes supplied additive origin offsets only; currently has no edge to `IMG-02`. |
| **`DER-53`** | `DERIVED` · `LEAN4_AND_RUST_VERIFIED` | Lines `4224–4279`; incoming from `OWE-01`, `OWE-03`, `OWE-04`, `DER-13`, `DER-30`, `DER-51`; outgoing to `IMG-08`, `DER-55`, `DER-62`, `DER-65`, `DER-74` (`N27`..`N30`, `OQ-02`). | [`#der-53`](../atlas/atlas_claim_ledger.md#der-53) | `DiscreteGaussBonnet.lean` (15 theorems), `wdp_discrete_gauss_bonnet_verification.json`. Supplies `OBL-R01` spacing-calibrated Minkowski causal signs and `OBL-R03` cochain-vs-Regge curvature split. |
| **`TFQ-0682`** | `DERIVED` · `LEAN4_AND_RUST_VERIFIED` | Lines `22060–22108`; parent `TFQ-0681` (+ `OWE-01`), children `TFQ-0683`, `DER-120` (`N08`, `RT-03`). | [`#tfq-0682`](../atlas/atlas_claim_ledger.md#tfq-0682) | `ReggeBianchi.lean` (2 theorems), `po_curvature_regge_bianchi_verification.json`. Linear operator coboundary identity; carries no metric or angle data. |
| **`IMG-02`** | `IMAGINED` · `PLANNED_STAGE` | Lines `7754–7778`; incoming `extends_to` from `DER-12`, `DER-57`, `DER-59`, `DER-61`; defines `causal_poset_window_admission` (`N32`, `N33`). | [`#img-02`](../atlas/atlas_claim_ledger.md#img-02) | Zero Lean files, zero Rust checks. Planned observer-window causal-diamond functor and state-update proper-time derivation. |
| **`IMG-08`** | `IMAGINED` · `PLANNED_STAGE` | Lines `7904–7928`; incoming `extends_to` from `IMG-01`, `DER-53`, `DER-65`, `DER-74`; defines `simplicial_metric_edge_admission` (`N28`, `N30`). | [`#img-08`](../atlas/atlas_claim_ledger.md#img-08) | Zero Lean files, zero Rust checks. Planned 3D/4D metric edge-length coupling and discrete Regge-Barbero-Immirzi action. |

*Unregistered checked files*: `fm/lean/IncidenceIdentity.lean` is built by `lakefile.toml` and verified in `docs/lean_receipt_modules.json` without a `DER-*` node ID; `fm/lean/Math/WitnessedDifference/RationalLorentzBoost.lean` is a standalone PR #197 slice not yet listed in `lakefile.toml`, `docs/lean_receipt_modules.json`, `dag/derivation_dag.json`, or `atlas/`.

---

## 6. Premise Gap Ledger: Special Relativity (M2) and Finite Gravity (M3 / `IMG-08`)

| Domain & Requirement | Status at `9a6199e6` | Existing Checked Anchor | Exact Premise or Construction Needed in M2 / M3 / Future Stages |
|---|---|---|---|
| **Two-way signal / radar event matching & frame coordinates** | `MISSING_PLANNED` | `DER-384` (`EventMatch`, `MatchedReadouts`), `DER-53` (`OBL-R01`) | **Milestone 2**: Operationalize `EventMatch` via two-way null signal emission/reception ticks `(t_emit, t_recv)` assigning `t = (t_recv + t_emit) / 2` and `x = c * (t_recv - t_emit) / 2`, separating raw clock readout `r`, additive synchronization correction `p`, frame coordinate time `t = r + p`, and worldline proper time `τ` (and adding any production potential-extraction API beyond `closed_comparison_sum`). |
| **Calibrated invariant signal speed `c` and unit ratio** | `ADMITTED_INPUT` (obstruction derived) | `DER-53` (`obl_r01_causal_character_depends_on_uncalibrated_spacing`), `RationalLorentzBoost.lean` | **Milestone 2**: Uncalibrated tick/step counts leave causal class underdetermined (`DER-53`). Common clock/ruler units and invariant signal speed (`c = 1` or `c > 0`) remain explicit physical admissions. |
| **Orthochronous 1+1D rational Poincaré / boost groupoid & cone preservation** | `PARTIALLY_DERIVED` | `RationalLorentzBoost.lean` (`boost_preserves_interval`, `three_fifths_boost_preserves_interval`) | **Milestone 2**: Add velocity/Cayley parameterization (`a = (1 + v^2) / (1 - v^2)`, `b = 2 * v / (1 - v^2)` for `v^2 < 1`), affine origin shifts, group composition and inverse laws, future-cone preservation (`a > 0`, `a^2 - b^2 = 1`, `dt > 0`, `dt^2 - dx^2 ≥ 0 → dt' > 0`), and Lean relativity-of-simultaneity + invalid-input refusal theorems. |
| **Witnessed worldline proper time, path additivity & irrational-root boundary** | `RUST_FIXTURE_ONLY` | `rational_lorentz_boost.rs`, `Succession.lean` (`FinitePath.duration`) | **Milestone 2**: Formalize witnessed timelike legs (`dt > 0`, `τ > 0`, `τ^2 = dt^2 - dx^2`) in Lean over `FinitePath`, uniqueness of positive rational roots, boost invariance of path proper time, reverse-triangle maximization (`τ_direct ≥ τ_broken`, `10 > 8`), and an explicit Lean proof that non-square rational timelike intervals (such as `s^2 = 2` or `(2, 1)` with `s^2 = 3`) have no root in `Q`. |
| **1+1D Lorentzian cell-complex metrics, overlap frame transport & Levi-Civita soldering** | `MISSING_PLANNED` | `DER-132`, `DER-53` (`OBL-R03`), `TFQ-0682` | **Milestone 3**: Construct finite 2-cell patches with local Lorentzian quadratic forms (`det G_α < 0`), shared-edge interval compatibility, and `GL(2, Q)` / `SO^+(1, 1; Q)` overlap transport; separate flat-metric torsion holonomy from boost-cone curvature and derive unique square-root-free Levi-Civita soldering on non-null shared edges (with null-edge countermodels). |
| **2D pure Regge variation obstruction vs 1+1D weak-field lapse dynamics** | `MISSING_PLANNED` | `DER-53` (`discrete_gauss_bonnet_triangulated_surface`), `DER-107` | **Milestone 3**: Establish the 2D topological variation obstruction (interior angle deficits sum to a function of topology and boundary angles, giving zero interior variation), and supply the minimal finite dynamical premise in 1+1D: a rational lapse/potential field `N_x = 1 + Φ_x > 0` with quadratic Dirichlet action coupling to matter `ρ_x`, yielding discrete Poisson-Einstein stationarity, gravitational clock redshift (`Δτ_x = (1 + Φ_x) Δt`), and maximal-aging free-fall acceleration (`a_t = -∇Φ`). |
| **Full 3D/4D metric Regge-Barbero-Immirzi gravity, continuum limit & physical witnessing** | `OWED_OR_IMAGINED` | `IMG-02`, `IMG-06`, `IMG-08`, `OWE-46`, `OWE-120`, `OWE-204`, `OWE-205` | **Beyond M3 (`IMG-08` remains `IMAGINED`)**: 3D/4D edge-length Regge action `∑ V_{d-2}(h) ε_h(ℓ)` requires transcendental inverse-trigonometric/hyperbolic dihedral angles outside `Q` (`check_regge_rational_turn.rs` Niven boundary), 4D `SO(3, 1)` simplicity constraints, continuum manifold/PDE bridges (`OWE-46`, `OWE-120`), real-host admissions (`OWE-204`, `OWE-205`), and external empirical clock/gravity experiments. |

---

## 7. Verification Commands

Run from the repository root with pinned Lean `4.33.0` and offline locked Cargo caches:

```bash
# 1. Replay DER-384 (ClockComparison) Lean receipt and Rust port checks
lake build WitnessedDifference.ClockComparison
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.ClockComparison --verify-receipt
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p omega_codex_kernels --test port_wdp clock_comparison::

# 2. Replay merged PR #197 (RationalLorentzBoost) Lean proof and Rust checks
lake build WitnessedDifference.FiniteHermitianization
lake env lean fm/lean/Math/WitnessedDifference/RationalLorentzBoost.lean
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p omega_codex_kernels --test rational_lorentz_boost

# 3. Run the M1 starting-point audit suite (fast ungated checks + live Lean 4.33.0 axiom audit)
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p omega_codex_kernels --test m1_starting_point_audit
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p omega_codex_kernels --test m1_starting_point_audit -- --include-ignored --nocapture
```
