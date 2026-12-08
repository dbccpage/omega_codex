# 01 · One report, two futures (`D`/`Z`, 3-point failure, `U0`, `S(n)` vs `MSS-N`)

<!-- markdownlint-configure-file { "MD013": false } -->

Liv and Tom are deciding whether to keep take 7 for private review. A keep means its signer currently endorses that use. A withdrawal cites that signer's current keep. Each successful filing takes the next number, starting at 0. Make two sheets. On both, file Liv's keep at 0 and Tom's keep at 1.

| Filing | Sheet A | Sheet B |
| --- | --- | --- |
| 2 | Liv withdraws 0 | Liv withdraws 0 |
| 3 | Leave the line open | Tom withdraws 1 |

Cover the sheets. The joint question is "Do both still endorse the take?" Both answers are "no." The next action on both sheets is the same: Liv keeps. Before you uncover Tom's line, write the joint answer you expect on each sheet after that keep.

Uncover the sheets. On A, Tom's keep at 1 still stands. Liv's new keep is number 3, and the joint answer becomes "yes." On B, Tom has withdrawn. Liv's new keep is number 4, and the joint answer stays "no." Only Tom can restore his endorsement. The two earlier slips said the same thing, took the same next action, and require different answers. [The sheets](../../../atlas/papers/000_anomalon_cosmos/ANA-000-PREGEN/levels/05_decision_memory_authority_and_handoff.md#does-tom-still-stand)

The transitions below carry the same discriminating structure from Pre-Genesis (`<>`) through difference kernels `(D, Z)`, quotient descent, 3-point transitivity failure, `U0` cut/pointing/retention/distinctness/renewal, and separate `S(n)` and `MSS-N` tracks. A relation or bound is marked derived only on the declared `Terms` of the cited Lean or Rust artifact.

---

## Transition 1A: `D` / `Z` and Quotient Descent (`ZeroEquivalence`, `ObsDescent`)

| Transition Field | Specification |
| --- | --- |
| **Old report** | Unglued pointed relation `PtdRel` (`00_who_is_in_scope.md`) or raw report map `q : X -> R` without an explicit zero equivalence or quotient factorization law. |
| **Failed demand** | Decide when a view `phi : X -> Y` or difference value `delta : X -> X -> R` descends unambiguously through equivalence classes of indistinguishable inputs. |
| **Counterexample exposing failure** | `nonconstantAllZero` and `collapseAllObs` (`ZeroEquivalence.lean`, `ObsDescent.lean`): `ZeroRel` identifies `false` and `true`, yet `delta false false != delta true false`, so `ZeroStatusDescends` holds while `BinaryDescends` fails (`nonconstantAllZero_not_exact_descends`, `collapseAllObs_no_view_descend`). |
| **Proposed change (`Terms`)** | Supply `ZeroEquivalence.Kernel alpha beta` (a comparison `delta : alpha -> alpha -> beta`, a zero predicate `Zero : beta -> Prop`, and `zero_refl`, `zero_symm`, `zero_trans`), forming `ResidualQuotient K` (or `ObsQuotient O` in `DiffInterface.DiffObs X R`). |
| **Argument that the change works** | `obsQuotient_mk_eq_iff` characterizes class equality by `ZeroRel`, and `unary_descends_iff` / `descend_exists_iff` establish that `phi` factors uniquely through the quotient if and only if `phi` is class-constant (`UnaryCongruent` / `ClassConstant`), with `unary_no_factor_of_witness` / `descend_blocked_of_witness` giving a single colliding pair witness when it fails. |

Sources: [ZeroEquivalence.lean](../../../fm/lean/AnomalonCosmos/ZeroEquivalence.lean) · [ObsDescent.lean](../../../fm/lean/AnomalonCosmos/ObsDescent.lean) · [ANA-003-GEN Ch.1](../../../atlas/papers/000_anomalon_cosmos/ANA-003-GEN/lean4/GenesisAtlas/Ch01_GroundAndDiff.lean).

---

## Transition 1B: 3-Point Transitivity Failure (`G3`, `ind3`, `nearCm`)

| Transition Field | Specification |
| --- | --- |
| **Old report** | Reflexive and symmetric indiscernibility (`r x x`, `r x y -> r y x`) assumed to behave like an equivalence relation inducing a single-label quotient. |
| **Failed demand** | Map a 3-point carrier `Fin 3` into a single-label quotient `Fin 3 -> Fin 3` that collapses indistinguishable pairs and separates distinguishable pairs. |
| **Counterexample exposing failure** | `triRel` / `ind3` and `nearCm` (`10, 11, 12` cm with tolerance `1` cm): `10` is near `11` and `11` is near `12`, while `10` is not near `12` (`nearCm_not_trans`). Likewise `isolatedEdge` on `Three` (`isolatedEdge_not_equivalence_complement`) is reflexive-symmetric-complement-blocked. |
| **Proposed change (`Terms`)** | Drop the assumption that reflexive-symmetric tolerance forms a `Setoid`; either explicitly supply `zero_trans` as an extra term (or widen tolerance to `2` cm, restoring 3 valid quotient maps) or keep non-transitive observations unquotiented via `ObsDescent` witnesses. |
| **Argument that the change works** | `non_transitive_blocks_quotient` and `nearCm_blocks_label_quotient` establish that `0` of `27` maps `Fin 3 -> Fin 3` factor `nearCm` at tolerance `1`, whereas widening tolerance to `2` restores transitivity (`3` valid maps). |

countermodel: `nearCm` on `{10, 11, 12}` at tolerance `1` (`10 ~ 11`, `11 ~ 12`, `10 !~ 12`).
obstructs: Constructing a single-label `Quotient` from reflexive and symmetric indiscernibility without transitivity.

---

## Transition 1C: `U0` Cut, Pointing, Retention, Distinctness & Renewal (Available Operations vs. Performed Witnesses)

| Transition Field | Specification |
| --- | --- |
| **Old report** | Bare positive apartness (`r a b` without `Irrefl`), symmetric pair `S2`, or joint bit `joint 7 privateReview = false` on the filing sheets. |
| **Failed demand** | (1) Force `a != b` from `r a b`; (2) orient `D2` apart from `S2`; (3) predict the next joint endorsement after Liv keeps again (`Sheet A` vs `Sheet B`), or distinguish `U0` filing-order histories. |
| **Counterexample exposing failure** | (1) `selfdiff_consistent` on `Unit` satisfies `r () ()`; (2) `S2` admits swap automorphism `Bool.not` (`swap_auto_of_S2_not_of_D2`) while `D2` is rigid (`oriented_rigid`); (3) `joint_loses_next_decision` (`Sheet A` vs `Sheet B` share `joint = false` yet next `Liv keeps` gives `true` vs `false`); `stance_bits_lose_citation` (swapped keep IDs `[0, 1]` vs `[1, 0]` share stance bits and `length = 2`, yet `withdraw 0` is allowed on one and refused on the other). |
| **Proposed change (`Terms`)** | Supply the five structured stages: **cut** (`PrimDiff.Irrefl`, `irrefl_witness_ne`), **pointing** (`PointingFloor` / `Beginning.oneOcc`), **retention** (`KeepEndorsement` / `DecisionMemory.retain` storing `nextId` and `current : Question -> Option Nat`), **distinctness** (`D2_not_pointed_iso_S2`, `Apartness`), and **renewal** (`U0Beginning`, `Eschaton`, `U1Genesis`). Keep **available operations** (`advance`, `update`, `compiledView`, `replayP`) strictly separate from **performed witnesses** (`Filed`, `Receipt`, `Answered`). |
| **Argument that the change works** | `accepts_iff_allowed`, `retain_advance`, and `equal_memory_preserves_future` establish on these filings that `Memory` accepts a filing iff the full sheet allows it and preserves future joint endorsements across any finite word of filings; `ne_of_local_refusal` and `D2_initial_pointed` isolate the oriented cut from bare self-loops and `S2`. |

**Running Pair `(x, y)` Transport (`U0` -> `S(n)` `ReportBoundary`):**

- In `U0` (`U0Beginning` / `OneReportTwoFutures`): Sheet A (`x`) and Sheet B (`y`) share `R(x) = R(y) = false` (`joint 7 privateReview`), while the next `Liv keeps` gives `A(x) = true != false = A(y)` (`joint_loses_next_decision`). Parallel in `U1` (`02_whose_answer_reached_me.md`), `liveWired` (`x`) and `servoWired` (`y`) share the same original grip `R(x) = R(y)` with opposite `Answered` (`A(x) = true != false = A(y)`).
- In `S(n)` (`ReportBoundary`): embed `{x, y}` as two inputs colliding under a 1-bit report `q(x) = q(y) = 0`. `no_decoder_of_collision` (`Eschaton.Observation`, `ReportBoundary.lean`) shows no post-processing of `q` recovers `A(x) != A(y)`, requiring one additional separating coordinate (`witness_carrying_image_has_decoder` vs true quotient factorization).

Sources: [KeepEndorsement.lean](../../../fm/lean/AnomalonCosmos/U0/KeepEndorsement.lean) · [DecisionMemory.lean](../../../fm/lean/AnomalonCosmos/U0/DecisionMemory.lean) · [U0Beginning.lean](../../../fm/lean/AnomalonCosmos/U0/U0Beginning.lean) · [PrimitiveDifference.lean](../../../fm/lean/AnomalonCosmos/PrimitiveDifference.lean) · [FourStartingPoints.lean](../../../fm/lean/AnomalonCosmos/U1/FourStartingPoints.lean) · [DER-11](../../../dag/derivations/01_pregenesis/der_11_oq_06_rt_05_rt_10_choice_free_report_factorization.md) · [Decision-memory note](../../../atlas/papers/000_anomalon_cosmos/ANA-003-GEN/docs/u0_decision_memory/README.md) · [Which keep is zero](../../../atlas/papers/000_anomalon_cosmos/ANA-000-PREGEN/levels/05_decision_memory_authority_and_handoff.md#which-keep-is-entry-zero).

---

## Transition 1D: Separate Derivations of `S(n)` and `MSS-N`

`S(n)` and `MSS-N` stay on **explicitly separate tracks** (`ANA-001-SN` vs `ANA-002-MSSN`), and every bound names its **(task, allowed reports, comparison class, cost measure)**.

### Track 1: `S(n)` (`ANA-001-SN` + `tfq_0510..0527`)

| Item | Task, Allowed Reports, Comparison Class & Cost | Formal Result & Counterexample |
| --- | --- | --- |
| **1-glyph vs word tag on `(x, y)`** | **Task:** separate `A(x) != A(y)` alongside shared joint report. **Class 1:** 1-glyph tags from `{a}` (cost = fresh glyph types). **Class 2:** nonempty words over `{a}` with explicit end-of-word boundary (cost = fresh glyph types). | Class 1 requires **1** fresh glyph (`b`), since `a` collides on `{x, y}`. Class 2 achieves cost **0** via `a` vs `aa` (length readout; `SN_016` rejects bare `a` as an `sn_presentation`). [MSS-N grammar](../../../atlas/papers/000_anomalon_cosmos/ANA-002-MSSN/education/grammar/mssn.ebnf) · [SN_016](../../../atlas/papers/000_anomalon_cosmos/ANA-001-SN/education/grammar/sn_conformance_cases.json) · [Worked examples](../../../atlas/papers/000_anomalon_cosmos/ANA-003-GEN/docs/worked_examples_appendix.md) |
| **Carrier extensions `N -> Z -> Z[i] -> Q(i)`** | **Task:** solve missing additive/multiplicative/root equations (`-1`, `i`, `1/2`, `sqrt(2)`). **Comparison class:** `Tally`, `BalInt` (`bInt_sufficient` takes explicit inverse vs `I_inv`), `SnGauss`, `SnGaussRat`. **Cost:** declared encoding length / alphabet policy (`2`-glyph prefix vs fixed-width `3`/`4`/`5`-glyph). | Negative image theorems (`neg_one_not_in_tally_image`, `imaginary_unit_not_in_integer_image`, `half_not_in_gaussian_integer_image`) show carrier absence (not glyph impossibility); `snGaussRat_no_sqrt_two` keeps `sqrt(2)` outside `Q(i)`; `heron_step_residual` at `x = 1/10 -> H(x) = 201/20` exhibits residual growth (`199/100` to `39601/400`). [ANA-001-SN](../../../atlas/papers/000_anomalon_cosmos/ANA-001-SN/paper.md) · [ANA-001_Sn.md](../../../atlas/papers/000_anomalon_cosmos/ANA-001-SN/docs/ANA-001_Sn.md) |
| **`LawfulLift` & `HasCapacity`** | **Task:** resolve demand `need` from stage `S`. **Class:** lifts with `retract_iff`, `preservesPrior`, and anti-cheat `zeroCost_surj` (`HasCapacity cap S'` = injective code into `Fin (cap glyphCount)`). **Cost:** `addedGlyphs` (distinct from `HasCapacity`). | `retract_off_image_none` blocks off-image fabrication; `oracle_sum_cheat_blocked_by_zeroCost_surj` blocks smuggled `E -> E + (E x Y)` at zero cost; `zero_glyph_stage_resolves_bool_identity` shows `glyphCount` is declared accounting until a spelling/reader policy is supplied. [Ch03_SnMssnCapacity.lean](../../../atlas/papers/000_anomalon_cosmos/ANA-003-GEN/lean4/GenesisAtlas/Ch03_SnMssnCapacity.lean) |
| **`SubsetSchedule` fence** | **Task:** bound backlog `2^S - S` inside `SubsetSchedule` (`lift_cap`: each lift's fresh glyphs <= `2^S`). **Class:** schedules inside the `SubsetSchedule` family only. **Cost:** schedule count `Universe.S`. | **Strictly bounded to its subset-naming family:** `U_min_frugal` holds inside `SubsetSchedule` and **fails for arbitrary schedules** (`subsetScheduleFrugalNeCarrier` at rung 3: frugal `S 3 = 3 != 2`; `D13`/`D14` diagonalization does not force fresh glyphs). Postnikov (`snPi0 0 != snPi0 1`) and `SnCarrier` (`table_ne_base_stage_zero`) are refuted. |

### Track 2: `MSS-N` (`ANA-002-MSSN` + `tfq_0528..0535`)

- **Separate Identity:** `MSS-N` names the proposed whole Minimal Symbol System `(Sigma_n, R_n)` (Ascent Triad, Alphabet vs Semantics, inert import depth `D = 0` via `sn_import_does_not_derive_apart`, and `MSS-2 != S(2)`). [ANA-002-MSSN](../../../atlas/papers/000_anomalon_cosmos/ANA-002-MSSN/paper.md) · [Stage 05 dossiers](../../../dag/derivations/05_mssn_sn/README.md)
- **Finite Horizon & One-Copy Disturbance:** `SameReportTree <-> obsTrajectory` (`Ch04_HorizonAndEndogenous.lean`) shows matching depth-`(t+1)` report trees blind every depth-`t` adaptive strategy; `strict_horizon_separation` (task = distinguish `(false, 0)` from `(true, 0)`, class = adaptive strategies, cost = query depth `d`) forces depth `T + 1`; `disturb_no_xor_recovery` blocks joint XOR recovery on a single copy even when every pair is separable by some 1-action probe. [Ch04_HorizonAndEndogenous.lean](../../../atlas/papers/000_anomalon_cosmos/ANA-003-GEN/lean4/GenesisAtlas/Ch04_HorizonAndEndogenous.lean)
- **Open Bridge Kept Explicit:** `TFQ-0514` (`Item`-cost `(2, 1)` on `R2L` vs EBNF fresh-glyph count `g(m)`) stays `OPEN` until an explicit spelling and reader policy is fixed.

---

## Preview: `WDP` Continuation and Finite Obstruction (`03`–`05`)

- **Behavioral quotient (`DER-34`, `WD2`):** `equal_memory_preserves_future` (on the filing rules) parallels `rInfinity_iff_word_kernel` and `rInfinity_coarsest_congruence` for a fixed finite-state observation and update (`FutureEq`). Because filing IDs are unbounded naturals, matching `retain` to finite-state $R_\infty$ requires an explicit finite-state machine specification. [EmbeddedLimits.lean](../../../atlas/papers/000_anomalon_cosmos/ANA-006-COGOPS/010_relational_reasoning_and_rsi_impossibility/lean4/EmbeddedLimits.lean) · [FiniteDistinction.lean](../../../fm/lean/Archive/FiniteDistinction.lean) · [DER-34](../../../dag/derivations/06_wdp/der_34_wdp_finite_distinction_horizon_and_minimal_quotient.md) · [WD2 preprint](../../../atlas/papers/000_anomalon_cosmos/ANA-004-WDP/docs/01_substantiated/wd2_finite_distinction_carriers.md)
- **Hidden-chord square (`DER-338`) & Authorization (`Replay.lean`):** On the binary chord-square (`e01 = 1`, other outer edges `0`, editable mask `{e01, e32}`, cost = number of flipped edges), chord `0` and chord `1` share visible report and minimum cost `1` while needing disjoint edits (`no_common_edit`, `observation_resolves_iff`). Even when a check returns `verified`, `terminal_policy_is_not_selected_by_verification` shows verification does not select `authorized` vs `open`. [Editable edges](../../../atlas/papers/000_anomalon_cosmos/ANA-005-LGGR/editable_chord_square.md) · [Hidden chord](../../../atlas/papers/000_anomalon_cosmos/ANA-005-LGGR/hidden_chord_square.md) · [DER-338](../../../dag/derivations/03_finite_obstruction/der_338_hidden_chord_square.md) · [Authorization C-Auth](../../../atlas/papers/000_anomalon_cosmos/provenance/cosmos/cosmos.md#c-auth) · [Ch07_AuthTriadOpenTerms.lean](../../../atlas/papers/000_anomalon_cosmos/ANA-003-GEN/lean4/GenesisAtlas/Ch07_AuthTriadOpenTerms.lean) · [Replay.lean](../../../fm/lean/AnomalonCosmos/U1/19L57G1/Replay.lean) · [Authorization stage](../../../dag/derivations/04_authorization/README.md)

## Status Summary (Stage 1)

- **Preserved:** `ObsDescent` exactness (`obsQuotient_mk_eq_iff`, `descend_exists_iff`), `KeepEndorsement`/`DecisionMemory` (`accepts_iff_allowed`, `retain_advance`), `ReportBoundary` collision obstruction, `Ch03`/`Ch04` constructive bounds (`0 Classical.choice`).
- **Weakened / Scoped:** `SubsetSchedule` (`2^S - S`) scoped strictly to `SubsetSchedule`; `rInfinity_coarsest_congruence` scoped to finite-state `(obs, update)`.
- **Refuted:** Quotienting non-transitive 3-point relations (`nearCm_blocks_label_quotient`), Postnikov `S(n)` (`postnikov_preserves_pi0_refutes_sn_tower`), `MSS-2 = S(2)` (`mss2_ne_s2_base`), `eliminate` as erasure (`Rule1`/`preservesPrior`), and Heron convergence at `x = 1/10`.
- **Open:** `OWE-05`, `TFQ-0514` (`(2, 1)` item-to-glyph spelling bridge), folding/erasure contract (`Q1`), and arbitrary-language authorization reductions. [Occurrence target](../../../dag/derivations/02_genesis_original_open/owe05_occurrence.md)

Next, carry `(x, y)` from the filing sheets into `U1` (`BypassContact`) and the Genesis runtime (`genesis_report_runtime`) in [whose answer reached me](02_whose_answer_reached_me.md).
