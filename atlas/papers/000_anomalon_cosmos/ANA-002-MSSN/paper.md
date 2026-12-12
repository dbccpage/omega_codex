# ANA-002: MSS-N — Atlas Grammars, Circulation Rows, Horizon Stabilization, and Endogenous Limits

- **Level ID:** `ANA-002`
- **Status:** `ACTIVE / SOURCE-POPULATED` (synthesized from `dag/derivations/05_mssn_sn/tfq_0528..0535`, `ANA-003-GEN/lean4/GenesisAtlas/Ch04_HorizonAndEndogenous.lean`, and relocated [`education/`](education/README.md); local `ANA-002-MSSN/lean4/` & `code/` extraction remains queued while compiled theorems reside in `Ch04_HorizonAndEndogenous.lean` and `Ch01_GroundAndDiff.lean`)
- **Depends On:** None as a proof. Previous papers are [`ANA-000-PREGEN`](../ANA-000-PREGEN/paper.md) and [`ANA-001-SN`](../ANA-001-SN/paper.md). Reading order is not a proof dependency. Reusable mathematics is `fm/lean/Aleph`. This atlas does not become that owner by specifying a row.
- **Canonical Reading Path:** [Cosmos Index](../README.md) · Previous: [`ANA-001-SN`](../ANA-001-SN/paper.md) · Next: [`ANA-003-GEN`](../ANA-003-GEN/paper.md) · Ledger: [`paper_claim_ledger.md`](paper_claim_ledger.md)
- **Holds On (Terms):** Explicitly bounded finite horizons, declared EBNF starts over `Gamma38`/`Sigma36`, eight-dimension grammar/semantic separation, Ascent Triad tags (`declared successor`, `candidate lift`, `licensed lift`), and `Ch04` `DynamicSystem` / `ReplySystem` contracts; grammar recognition, decoding and semantic validity are separate obligations
- **Education Strand:** [`education/`](education/README.md) *(relocated from `education/003_mssn/`, `346` files)*
- **AuthorityEffect:** None.

---

## 1. Core Scope: Why `MSS-N` Is Separate from `S(n)` (`MSS-2 != S(2)`)

`ANA-001-SN` studies **`S(n)`**: stage capacity, counting, `ReportBoundary` collisions, and algebraic carrier extensions (`Tally -> BalInt -> SnGauss -> SnGaussRat`). **`ANA-002-MSSN` houses `MSS-N` (Minimum Symbol System)** as a strictly separate track:

1. **External Specification Atlas (`TFQ-0528`):** `MSS-N` is an externally designed 101-row specification atlas (`MSS-0`..`MSS-100`), a side branch and not the next Genesis stage (`MSS-2 != S(2)`). Atlas coverage `C(N)` counts specified rows; licensed depth `D(k)` counts an unbroken chain of machine-checked lift records. Until a licensed lift is attested, `D = 0` regardless of `C(100)`. No row-to-certificate proof was found in this reconciliation, so `D = 0` stays.
2. **Ascent Triad (`TFQ-0529`):** Three evidence states stay strictly separate: `declared successor != candidate lift != licensed lift`. Passing `evaluate_two_boxed_laws_gate` or holding a `CandidateLift` shape is metadata/candidate validation only; a `licensed lift` requires exhausted repairs, a minimized extension, a verified retraction, and a passing host replay.
3. **Four-Layer Separation:**
   - *Formal distinction:* `Gamma38`/`Sigma36`, `SameReportTree`, `obsTrajectory`, `MssnObstructionDetector` (`obstP_factors`), and `d0` circulation vanishing.
   - *Structural obstruction:* `MSS-2 != S(2)`, `no_scalar_potential_for_unit_flux`, `strict_horizon_separation`, `no_adaptive_strategy_recovers_both_complementary_bits`, `disturb_no_xor_recovery`, `structural_limit_B_survives_all_self_improvement`, and `mirror_pooling_cannot_recover_handedness`.
   - *Operational specification:* 8 declared grammar/semantic dimensions (`TFQ-0530`), 22 explicit EBNF starts (`TFQ-0531`), lexical vs. context-free vs. semantic side conditions (`TFQ-0532`), Rows 1–6 (`TFQ-0533`), and `MSS-8` / `MSS-18` exact verifier targets (`TFQ-0535`).
   - *Performed witnessing:* `check_mssn.py` conformance cases (`39` cases over `22` starts in `education/`), `MssnObstructionDetector` Lean theorems, and `Ch04_HorizonAndEndogenous.lean` (`17` Lean theorems + `chunk2` Python exhaustive depth checks).

---

## 2. Stepwise Transitions (`Terms` Stated at First Need)

| Transition | (1) Old Report | (2) Failed Demand | (3) Counterexample Exposing Failure | (4) Proposed Change (`Terms` at First Need) | (5) Argument That the Change Works |
| --- | --- | --- | --- | --- | --- |
| **T1. Atlas Coverage vs. Ascent Triad** (`TFQ-0528`–`0529`) | Row count `C(100)` or `CandidateLift` / `COMPUTED` level flag. | Treat row enumeration (`MSS-0..100`) or candidate metadata as an attested lift (`D >= 1`) or identify `MSS-2` with `S(2)`. | `MSS-2 != S(2)` (post hoc crosswalks disagree between `S(2)` and `S(3)`), and `D = 0` holds across all `101` rows despite `C(100)`. | **First-need `Terms`:** Ascent Triad tags (`declared successor`, `candidate lift`, `licensed lift`) requiring exhausted repairs + minimized extension + verified retraction + passing host replay for `licensed`. | Separates specification targets from verified lifts (`D = 0` stays honest), preventing `C(N)` or `snImport`/`mssnImport` (`sn_import_does_not_derive_apart`) from masquerading as derived lifts. |
| **T2. Alphabet, 22 Starts & Recognition != Decoding** (`TFQ-0530`–`0532`) | Unqualified glyph string `"<>"` or unlabelled parse `"a:1/0>b:2"`. | Treat syntactic acceptance as unique decoding or semantic validity (`1/0` well-defined, balanced brackets required in `raw_glyphs`). | `a>b>c>a` passes `raw_glyphs`/`label_path`/`glyph_path` and fails `suffix_path`; `a0>b2>c1>a0` passes `suffix_path` and fails `glyph_path`; `MSSN_020` (`a:1/0>b:2`) parses in `scalar_path` despite division by zero; `MSSN_023` (`a>2<b`) fails `edge_weight_path`. | **First-need `Terms`:** Separate `Gamma38` (`26` lowercase + `10` digits + `<`, `>`) from `Sigma36`; declare all `8` grammar/semantic dimensions; name explicit public start (`22` starts); classify side conditions as lexical, context-free, or semantic. | Naming the explicit start removes multi-reading collisions, and separating recognition/AST/decoding/evaluation keeps `a:1/0` syntax acceptance from certifying arithmetic validity. |
| **T3. Rows 1–6, Circulation Obstruction & `l^1` vs. `l^2` Hodge** (`TFQ-0533`–`0535`) | Single-stage packet or unsigned `PState` observation list without circulation audit or norm distinction. | Claim scalar potential repair on a 3-cycle flux `x = (1, 0, 0)`, conflate `l^1` cut with `l^2` Hodge split, or credit unimplemented evaluator labels. | `Aleph.CyclePeriod.period_comp_d0_zero` says `period (d0 f) = 0` for the three-edge maps. `nonzero_period_not_exact` says `twistedOneCochain` has nonzero period and is not exact. That is not an H¹ theorem and not a license for an MSS row. `MSS-8` (`l^1`) and `MSS-18` (`l^2`) stay `NOT_PORTED` and are not the same row. | **First-need `Terms`:** The cycle maps `d0` and `period` on `Fin 3`. Rows 1–6, `MSS-8`, and `MSS-18` still need their own certificates. | The printed axioms of those two cycle theorems are `propext` and `Quot.sound`. `ConcentricDispatcher` and `HodgeProjector` stay unimplemented. |
| **T4. Static Lookahead -> Finite Horizon `T+1` & One-Copy Disturbance** (`Ch04` `GCA-C4-01..04`) | Depth-`1` or depth-`T` `SameReportTree` / 1-copy `ReplySystem` readout. | Predict next state from current report (`no_static_next_predictor`), distinguish `(false, 0)` from `(true, 0)` on `horizonSys T` in depth `<= T`, or recover `x_0 XOR x_1` from one copy of `disturbSys`. | `SameReportTree (horizonSys T) (T+1) (false, 0) (true, 0)` blinds every depth-`<= T` adaptive strategy (`strict_horizon_separation`); `compSys` erases complementary bit; every fixed `ReplyTree` meets a colliding XOR pair `(zeroPair, lostInput s)` (`disturb_no_xor_recovery`). | **First-need `Terms`:** `(task = separate (false, 0) vs (true, 0) on horizonSys T, allowed reports = DynamicSystem.rep, comparison class = AdaptiveStrategy Unit Bool Bool d, cost = query depth d)`; non-erasing multi-copy supply for joint/XOR recovery. | Depth `T + 1` (`runUnitsAndRead (T + 1)`) strictly separates `(false, 0)` and `(true, 0)` (`strict_horizon_separation`); `SameReportTree <-> obsTrajectory` characterizes exact finite-horizon equivalence without hidden lookahead. |
| **T5. Passive Probe -> Endogenous Calibration vs. Structural Blind Spots** (`Ch04` `GCA-C4-05..06`) | Passive `NoBuildAction` policy on `ambientSys`, or `k`-copy pooling of `mirrorInv`-invariant `echoRep`. | Recover `targetA` without calibration, recover `targetB` via internal build actions, or recover handedness `s.2` by pooling `echoRep`. | `present_arrangement_blind_to_A` blocks `NoBuildAction`; `structural_limit_B_survives_all_self_improvement` collapses `targetB` across all finite `ambientSys` `ReplyTree`s; `mirror_pooling_cannot_recover_handedness` collapses `s.2`. | **First-need `Terms`:** Legal internal action `buildInstrument` (`calibrateAndInspectA`) for `targetA`; external `inspectB` / transverse channel `asymRep` for `targetB` and handedness `s.2`. | Legal internal calibration unlocks `targetA` (`endogenous_self_improvement_unlocks_A`), while `targetB` and `MirrorState` show that internal calibration and copy-pooling still require external transverse channels for invariant blind spots. |

---

## 3. Running Discriminating Example `(x, y)` in `MSS-N`

Carrying the unified running pair `(x, y)` (`R(x) = R(y)`, `A(x) != A(y)`) from `ANA-001-SN` into `ANA-002-MSSN`:

1. **Grammar / Start Level (`TFQ-0530`–`0532`):** `a:1/0>b:2` is accepted by `scalar_path` even though the denominator is zero. This separates recognition from semantic validity; it is not by itself an `O` certificate. To claim a decoding collision, first supply a common report map, a demand map, and two inputs with equal reports and unequal demands. Declaring the public start and semantic checks remains a separate grammar obligation.
2. **Horizon / Disturbance Level (`Ch04_HorizonAndEndogenous.lean`):** Embedding `(x, y)` as `((false, 0), (true, 0))` in `horizonSys T` yields identical depth-`T` report trees `R(x) = R(y)` (`SameReportTree`) while `A(x) = false != true = A(y)`; separating them requires increasing adaptive depth to `T + 1` (`strict_horizon_separation`). Similarly, embedding `(x, y)` as `(zeroPair, lostInput s)` in `disturbSys` gives identical `ReplyTree` trace `R(x) = R(y)` under any fixed strategy with opposite parity `A(x) != A(y)`, requiring either a non-erasing channel or a second copy.

The education inventory classifies materials by path. [Classification script](../classify_ana_education.py)

---

## Aleph crosswalk and limits

| Band | Checked connection | Boundary |
| --- | --- | --- |
| Grammar and ascent | [Obstruction](../../../../fm/lean/Aleph/0.0.0.0.3.Obstruction.lean): `O_blocks_factors` applies to a supplied equal-report, unequal-demand pair; [Refinement](../../../../fm/lean/Aleph/0.0.0.0.4.Refinement.lean): `Joint` retains both supplied coordinates. | Neither produces a grammar ambiguity, validates the 22 starts, or licenses a lift. A parse accepted with an undefined denominator is a recognition/validity distinction, not automatically an `O` pair. |
| Circulation and gates | [CyclePeriod](../../../../fm/lean/Aleph/0.4.0.0.0.CyclePeriod.lean): `period_comp_d0_zero` and `nonzero_period_not_exact` prove the same oriented three-edge integer calculation as the detector's tuple formulation. | The detector's four gates are one Boolean conjunction on supplied stores and columns. They are not four proved failures of `Factors`; an `O` instance needs an actual report, demand and unequal-demand pair. The cycle non-exactness does not itself supply such a pair. |
| Horizon | [HorizonCertificates](../../../../fm/lean/Aleph/0.3.6.0.0.HorizonCertificates.lean): for `d ≤ T`, `horizonCert T d` stores `(false, 0)` and `(true, 0)`, all unit-action trajectories of length at most `d`, and the first-bit demand; `bounded_report_blocks_decoder` rules out a decoder. `next_depth_separates` reuses Ch04 at depth `T + 1`. | This is the Ch04 unit-action system. `SameReportTree` at `d + 1` includes the current report and the reports after at most `d` actions; the certificate does not assert a bound for arbitrary systems or channels. |
| Endogenous and transverse | [Obstruction](../../../../fm/lean/Aleph/0.0.0.0.3.Obstruction.lean) supplies the conditional decoder obstruction once the report and demanded bit are specified and an `O` pair is proved. | Ch04 remains the source of the actual one-copy, endogenous and mirror witnesses. No general decoder or physical implementation is added by this crosswalk. |
| Cost and implementation | [Refinement](../../../../fm/lean/Aleph/0.0.0.0.4.Refinement.lean) is a retention construction without a cost order. | `TFQ-0514`, the MSS-8 exact `ℓ¹` verifier and MSS-18 `ℓ²` Hodge verifier remain separate obligations here. Existing results elsewhere must be linked and checked on their own terms; dispatcher and projector labels are not implementations. |

[RestrictionTransport](../../../../fm/lean/Aleph/0.2.3.3.0.RestrictionTransport.lean) proves that a supplied restriction commuting with both report and demand preserves `O` exactly on the image pair. Its Bool/Unit counterexample shows that an obstruction outside that image need not lift. `joint_has_no_own_obstruction` shows that adjoining the demand itself makes it recoverable immediately. These results do not define a sheaf, a higher cochain, a repair-cost law, or an arithmetic local-to-global theorem. In particular, absence of a `Cert` is not itself a finite certificate of universal vanishing. No sheaf-theoretic characterization of licensed depth is asserted.

The new horizon certificate and the restriction-transport equivalence use `propext`; the Ch04 horizon bridge also reports `Quot.sound`. The joint and non-surjective-restriction controls have no axiom dependencies in the pinned Lean check.

---

## 4. Five-Field Claim Cards (`ANA002-GRAM` .. `ANA002-ENDO`)

#### `MSS-N` Atlas Separation & Ascent Triad (`ANA002-GRAM-01`)
- **Statement:** `MSS-N` (`MSS-0`..`MSS-100`) is an externally specified 101-row atlas distinct from `S(n)` (`MSS-2 != S(2)`), with coverage `C(N)` strictly separated from licensed depth `D(k) = 0` and with every transition tagged by the Ascent Triad (`declared successor != candidate lift != licensed lift`).
- **Holds On (Terms):** Externally supplied `MSS-N` 101-row specification (`TFQ-0528`), Ascent Triad acceptance rules (`TFQ-0529`), and inert `ImportBox` depth `D = 0` (`Ch03_SnMssnCapacity.lean`: `mss2_ne_s2_base`, `sn_import_does_not_derive_apart`).
- **Extends / Discharges:** Consolidates [`tfq_0528`](../../../../dag/derivations/05_mssn_sn/tfq_0528_mssn_atlas_not_derivation.md) and [`tfq_0529`](../../../../dag/derivations/05_mssn_sn/tfq_0529_mssn_ascent_triad.md); leaves `TFQ-0514` (`Item`-cost `(2, 1)` to glyph-count `g(m)` bridge) explicitly `OPEN`.
- **Counterexamples / Excluded Scope:** `C(100)` rows and `COMPUTED` catalog flags give `D = 0`; `evaluate_two_boxed_laws_gate` `PASS` is a candidate check only, not a licensed lift.
- **Proof and Receipt Pointers:** [`tfq_0528`](../../../../dag/derivations/05_mssn_sn/tfq_0528_mssn_atlas_not_derivation.md), [`tfq_0529`](../../../../dag/derivations/05_mssn_sn/tfq_0529_mssn_ascent_triad.md); [`Ch03_SnMssnCapacity.lean`](../ANA-003-GEN/lean4/GenesisAtlas/Ch03_SnMssnCapacity.lean) (`mss2_ne_s2_base`, `sn_import_does_not_derive_apart`).

countermodel: `MSS-2` crosswalks inconsistently against `S(2)` and `S(3)`, and an `.openStatus` import box holds on a 1-point model with empty apartness (`sn_import_does_not_derive_apart`).
obstructs: Inferring `MSS-2 = S(2)` or reading row count `C(N)` / `CandidateLift` metadata as a licensed lift (`D >= 1`).

#### `MSS-N` Alphabet, 22 Public Starts & Syntax-vs-Decoding Separation (`ANA002-GRAM-02`)
- **Statement:** `MSS-N` operates on `Gamma38` (`26` letters, `10` digits, `<`, `>`) and `Sigma36` (`word`), requires declaring eight separate model dimensions (`TFQ-0530`) and an explicit public start among `22` starts (`TFQ-0531`), and separates syntactic recognition from semantic decoding (`TFQ-0532`).
- **Holds On (Terms):** `mssn.ebnf` grammar declarations (`Gamma38`, `Sigma36`, `22` starts), explicit start selection per case, and three-way side-condition partition (lexical, context-free, semantic); an `O` claim additionally requires an explicit report, demand and pair.
- **Extends / Discharges:** Consolidates [`tfq_0530`](../../../../dag/derivations/05_mssn_sn/tfq_0530_mssn_alphabet_declarations.md)–[`tfq_0532`](../../../../dag/derivations/05_mssn_sn/tfq_0532_mssn_syntax_not_decoding.md); keeps Lean recognizer/parser-correspondence proofs `OPEN`.
- **Counterexamples / Excluded Scope:** `a>b>c>a` vs `a0>b2>c1>a0` split `suffix_path` and `glyph_path`; `MSSN_020` (`a:1/0>b:2`) parses in `scalar_path` despite zero denominator; `MSSN_023` (`a>2<b`) is refused in `edge_weight_path`; `22` starts are syntax profiles, not `22` semantic adapters.
- **Proof and Receipt Pointers:** [`tfq_0530`](../../../../dag/derivations/05_mssn_sn/tfq_0530_mssn_alphabet_declarations.md)–[`tfq_0532`](../../../../dag/derivations/05_mssn_sn/tfq_0532_mssn_syntax_not_decoding.md); `education/` `check_mssn.py` (`39` conformance cases).

countermodel: `a:1/0>b:2` passes `scalar_path` syntax check (`MSSN_020`) while failing numeric division; `a0>b2>c1>a0` passes `suffix_path` and fails `glyph_path`.
obstructs: Treating syntactic acceptance under an implicit start as unique decoding or semantic validity.

#### `MSS-N` Rows 1–6, Circulation Obstruction & `l^1`/`l^2` Norm Separation (`ANA002-ROW-01`)
- **Statement:** Rows `MSS-1`..`MSS-4`, `MSS-6` (`TFQ-0533`) remain unlicensed specification targets; `MssnObstructionDetector` (`TFQ-0534`) factors `obstP` into four gates (`obstP_factors`, `obst_of_gates`) and establishes in this model that `I(1, 0, 0) = 1` admits no integer scalar potential `d_0 g` (`no_scalar_potential_for_unit_flux`); `MSS-8` (`l^1` primal-dual cochain cuts over `Q`) and `MSS-18` (rational `l^2` Hodge splits) remain distinct specification targets (`TFQ-0535`).
- **Holds On (Terms):** Declared `PState` witness/protected/column lists, `d_0` over `Z` on the 3-cycle, `Q`-weights `w_e` (`MSS-8`), and SPD `M_k` weights (`MSS-18`).
- **Extends / Discharges:** Consolidates [`tfq_0533`](../../../../dag/derivations/05_mssn_sn/tfq_0533_mssn_rows_1_to_6_specified.md)–[`tfq_0535`](../../../../dag/derivations/05_mssn_sn/tfq_0535_mssn_l1_cuts_hodge_rows.md); keeps `ConcentricDispatcher`, `HodgeProjector`, and Lean `MSS-1..6`/`8`/`18` row formalizations `OPEN` (while full `l^1` duality lives in `ANA-004-WDP`).
- **Counterexamples / Excluded Scope:** `candidateLiftCondition` consumes a supplied Boolean without verifying repair or authorization; `l^1` cut (`MSS-8`) is not an `l^2` Hodge orthogonal decomposition (`MSS-18`) nor a smooth de Rham-Hodge theorem.
- **Proof and Receipt Pointers:** [`tfq_0533`](../../../../dag/derivations/05_mssn_sn/tfq_0533_mssn_rows_1_to_6_specified.md)–[`tfq_0535`](../../../../dag/derivations/05_mssn_sn/tfq_0535_mssn_l1_cuts_hodge_rows.md); [`Ch01_GroundAndDiff.lean`](../ANA-003-GEN/lean4/GenesisAtlas/Ch01_GroundAndDiff.lean); [Aleph CyclePeriod](../../../../fm/lean/Aleph/0.4.0.0.0.CyclePeriod.lean) (`period_comp_d0_zero`, `nonzero_period_not_exact`) for the corresponding finite function representation.

countermodel: Cycle cochain `x = (1, 0, 0)` has `I(x) = 1` while `I(d_0 g) = 0` for all `g`; `l^1` minimum representative modulo `im(d_0)` differs from `l^2` Hodge component projection.
obstructs: Solving unit cycle flux by scalar potentials, identifying `l^1` cuts with `l^2` Hodge splits, or crediting proposed evaluator names as verified implementations.

#### Finite-Horizon Stabilization & Strict `T + 1` Depth Separation (`ANA002-HOR-01`)
- **Statement:** On a deterministic `DynamicSystem X A P`, depth-`(t + 1)` report trees agree iff open-loop `obsTrajectory` agrees on all action words of length `<= t` (`sameReportTree_iff_obsTrajectory`). On `horizonSys T`, separating `(false, 0)` from `(true, 0)` has exact adaptive depth minimum `T + 1` (`strict_horizon_separation`).
- **Holds On (Terms):** **Task:** separate `(false, 0)` vs `(true, 0)` on `horizonSys T`; **Allowed reports:** `DynamicSystem.rep`; **Comparison class:** `AdaptiveStrategy Unit Bool Bool d`; **Cost measure:** query depth `d`.
- **Extends / Discharges:** Consolidates `GCA-C4-01..02` from [`Ch04_HorizonAndEndogenous.lean`](../ANA-003-GEN/lean4/GenesisAtlas/Ch04_HorizonAndEndogenous.lean); separates static 1-step prediction from finite-horizon adaptive depth.
- **Counterexamples / Excluded Scope:** `no_static_next_predictor`, `sameReportTree_blinds_strategy`, and `strict_horizon_separation` (`T = 0..4` verified in Python); unbounded/infinite horizon limits stay out of scope.
- **Proof and Receipt Pointers:** [`Ch04_HorizonAndEndogenous.lean`](../ANA-003-GEN/lean4/GenesisAtlas/Ch04_HorizonAndEndogenous.lean); [HorizonCertificates](../../../../fm/lean/Aleph/0.3.6.0.0.HorizonCertificates.lean) (`horizonCert`, `bounded_report_blocks_decoder`, `next_depth_separates`); [`ANA-003-GEN/paper.md`](../ANA-003-GEN/paper.md) §§4.1–4.2.

countermodel: Every adaptive strategy of depth `d <= T` sees identical `SameReportTree` on `(false, 0)` and `(true, 0)` in `horizonSys T` (`strict_horizon_separation`).
obstructs: Predicting next-step transitions or hidden states from depth-`1` or depth-`<= T` report trees alone.

#### One-Copy Complementarity, Endogenous Calibration & Transverse Channels (`ANA002-ENDO-01`)
- **Statement:** One-copy `compSys` prevents any finite adaptive strategy from recovering `(z, x)` jointly; one-copy `disturbSys` allows 1-action pairwise separation while every fixed `ReplyTree` hits an XOR collision (`disturb_no_xor_recovery`). Legal internal calibration (`buildInstrument`) unlocks `targetA` (`endogenous_self_improvement_unlocks_A`), while `targetB` and mirror handedness (`mirror_pooling_cannot_recover_handedness`) survive all internal moves until an external transverse channel (`asymRep`) is supplied.
- **Holds On (Terms):** Single-copy `compSys` / `disturbSys`, `ambientSys` action set `{probe, buildInstrument, inspectA}`, and `MirrorState = Bool × Bool` under `mirrorInv`.
- **Extends / Discharges:** Consolidates `GCA-C4-03..06` from [`Ch04_HorizonAndEndogenous.lean`](../ANA-003-GEN/lean4/GenesisAtlas/Ch04_HorizonAndEndogenous.lean); connects endogenous instrument upgrades to external observation limits.
- **Counterexamples / Excluded Scope:** `(zeroPair, lostInput s)` collides under any fixed `ReplyTree` in `disturbSys` (`0/128` depth-2 XOR solvers); pooling `k` copies of `echoRep` collapses `s.2` despite `k` repetitions.
- **Proof and Receipt Pointers:** [`Ch04_HorizonAndEndogenous.lean`](../ANA-003-GEN/lean4/GenesisAtlas/Ch04_HorizonAndEndogenous.lean); [`ANA-003-GEN/paper.md`](../ANA-003-GEN/paper.md) §§4.3–4.6.

countermodel: Every `ReplyTree` on `disturbSys` fails `x_0 XOR x_1` on `(zeroPair, lostInput s)`; `k`-fold pooling of `echoRep` collapses `MirrorState` handedness; `targetB` remains collapsed under every `ambientSys` policy.
obstructs: Claiming pairwise distinguishability yields joint recovery under erasure, or claiming internal calibration removes structural blind spots requiring external channels.

---

## 5. Disposition of Earlier & Cross-Track Results

| Result / Item | Status | Notes |
| --- | --- | --- |
| `MSS-2 = S(2)` crosswalk | `REFUTED` | `MSS-N` is an external 101-row specification atlas (`D = 0`), not Genesis `S(2)` (`TFQ-0528`, `TFQ-0533`, `Ch03`). |
| `snImport` / `mssnImport` derive apartness | `REFUTED` | `sn_import_does_not_derive_apart` (`Ch03_SnMssnCapacity.lean`); inert metadata at `D = 0`. |
| `TFQ-0514` (`Item`-cost `(2, 1)` to glyph-count `g(m)` bridge) | `OPEN` | Converting `(2, 1)` item minimum to fresh glyph types `k >= 1` requires explicit spelling/reader `Terms` ([`tfq_0514`](../../../../dag/derivations/05_mssn_sn/tfq_0514_sn3_cost_two_unary_mark.md)). |
| `MssnObstructionDetector` (`TFQ-0534`) | `PRESERVED` | `obstP_factors`, `obst_of_gates`, `no_scalar_potential_for_unit_flux` verified in Lean; `candidateLiftCondition` remains metadata-only. |
| `MSS-1..6`, `MSS-8`, `MSS-18` native evaluators | `OPEN` | Specified obligations in `TFQ-0533`/`0535`; `ConcentricDispatcher`/`HodgeProjector` labels remain unimplemented there (exact `l^1` duality lives in `ANA-004-WDP`). |
| `Ch04_HorizonAndEndogenous.lean` (`17` theorems) | `PRESERVED` | Init-only Lean `4.33.0` (`0 sorry`, `0 Classical.choice`) + Python finite sweeps in `ANA-003-GEN`. |

---

## 6. Claim-Hygiene Summary

1. **What it supports:** Complete separation of `MSS-N` (`ANA-002-MSSN`) from `S(n)` (`ANA-001-SN`), covering `TFQ-0528`..`0535` (Ascent Triad, `Gamma38`/`Sigma36` + `22` starts + syntax-vs-decoding, Rows 1–6, `MssnObstructionDetector` circulation, `l^1` vs `l^2` Hodge norm split) together with the `17` compiled Lean `4.33.0` theorems in `Ch04_HorizonAndEndogenous.lean` (finite-horizon `T + 1` separation, one-copy disturbance, endogenous calibration vs blind spots, mirror parity).
2. **What it does not support:** `MSS-2 = S(2)`, `D >= 1` licensed lifts from atlas row counts, closing `TFQ-0514`'s item-to-glyph bridge, Lean formalization of `MSS-1..6`/`MSS-8`/`MSS-18` specification rows inside `05_mssn_sn/`, or local unpacked execution under `ANA-002-MSSN/code/` outside `ANA-003-GEN` and `education/`.
3. **Narrowest defensible claim:** Under the declared grammar, Ascent Triad, circulation, and finite-horizon `Terms`, `ANA-002-MSSN` establishes why syntactic recognition, row coverage `C(N)`, one-step lookahead, and internal calibration fail to certify decoding, licensed lifts (`D >= 1`), or transverse distinctions without their explicitly named extra `Terms`.
4. **Next test needed:** Populate `ANA-002-MSSN/lean4/` / `code/` if local replay outside `ANA-003-GEN/lean4/GenesisAtlas/Ch04_HorizonAndEndogenous.lean` is desired, and resolve or formally scope `TFQ-0514` (`S(2) -> S(3)` item-to-glyph spelling bridge).
