# DER-14300, DER-14301, DER-14302 · Stage 3 witnessed presentation identity groupoid, heterogeneous readout descent, finite h-level censuses, and univalence host price

Stage 3 registration on Rung `R6` (`DER-14300`, `DER-14301`, `DER-14302`) of [`codex_spine.md`](codex_spine.md), advancing `R6` to `MET_FOR_FINITE`.

## 1. Record

| Node | Rung | Lean 4.33.0 core module | Checked theorems | Verification receipt | Terms (`holds_on`) |
|---|---|---|---:|---|---|
| `DER-14300` | `R6` | [`fm/lean/Math/WitnessedDifference/WitnessedIdentityGroupoid.lean`](../../../fm/lean/Math/WitnessedDifference/WitnessedIdentityGroupoid.lean) (`WitnessedDifference.WitnessedIdentityGroupoid`) | 27 | [`evidence/lean_receipts/wdp_witnessed_identity_groupoid_verification.json`](evidence/lean_receipts/wdp_witnessed_identity_groupoid_verification.json) | `S0_lean_core_host` (`OWE-01`) |
| `DER-14301` | `R6` | [`fm/lean/Math/WitnessedDifference/ReadoutPathDescent.lean`](../../../fm/lean/Math/WitnessedDifference/ReadoutPathDescent.lean) (`WitnessedDifference.ReadoutPathDescent`) | 25 | [`evidence/lean_receipts/wdp_readout_path_descent_verification.json`](evidence/lean_receipts/wdp_readout_path_descent_verification.json) | `S0_lean_core_host` (`OWE-01`) |
| `DER-14302` | `R6` | [`fm/lean/Math/WitnessedDifference/WitnessedUnivalencePrice.lean`](../../../fm/lean/Math/WitnessedDifference/WitnessedUnivalencePrice.lean) (`WitnessedDifference.WitnessedUnivalencePrice`) | 21 | [`evidence/lean_receipts/wdp_witnessed_univalence_price_verification.json`](evidence/lean_receipts/wdp_witnessed_univalence_price_verification.json) | `S0_lean_core_host` (`OWE-01`) |

- **Executable finite replay:** [`code/rust/math/information_theory/information/witnessed_identity_stage3.rs`](../../../code/rust/math/information_theory/information/witnessed_identity_stage3.rs) (integer-only, zero floats, 100% `checked_*` and `try_from` arithmetic returning typed `Refused` values) and [`code/rust/checks/checks_g07/tests/test_witnessed_identity_stage3.rs`](../../../code/rust/checks/checks_g07/tests/test_witnessed_identity_stage3.rs).
- **Statement-mutation suite:** [`code/rust/checks/checks_g09/tests/test_witnessed_identity_stage3_mutations.rs`](../../../code/rust/checks/checks_g09/tests/test_witnessed_identity_stage3_mutations.rs) (12 single-theorem mutations `M01`..`M12`, 4 per Lean module, recorded in [`dag/derivations/integration/verification/evidence/gated_execution_receipts/test_witnessed_identity_stage3_mutations.json`](../integration/verification/evidence/gated_execution_receipts/test_witnessed_identity_stage3_mutations.json)).
- **Lean `#print axioms` scope:** every checked theorem across all three modules lies within `{propext, Quot.sound}` (`allowed_axioms` in [`lean_receipt_modules.json`](../integration/verification/lean_receipt_modules.json)), with zero `sorry`, zero `Classical.choice`, zero `native_decide`, and zero Mathlib imports (`WitnessedIdentityGroupoid` depends on `Quot.sound` only; `ReadoutPathDescent` and `WitnessedUnivalencePrice` depend on `propext` and `Quot.sound`).
- **Layer:** formal distinction (`DER-14300`, `DER-14301`, `DER-14302` witnessed-identity univalence) and structural obstruction (`DER-14302` host-`Eq` rigidity boundary on `OWE-350`); nothing here is a performed witnessing or a physical claim.

## 2. Node Summaries, Task, Comparison Class, and Cost Measure

### 2.1 `DER-14300` · Witnessed presentation 1-paths, 2-path homotopies, and interchange (`WitnessedDifference.WitnessedIdentityGroupoid`, retiring `presentation_record_equality_terms` on `OWE-30`)

- **Task:** construct a witnessed 2-groupoid on bundled presentations `Pres` in which 1-paths carry explicit two-sided carrier and readout bijections (`WPath A B := PresIso A.obs B.obs`), 2-paths carry pointwise forward homotopies (`WPath2 K L`), and both vertical/horizontal composition laws and the 0-truncation relation `WPath2 K L <-> K = L` hold in Lean 4.33.0 core.
- **Comparison class:** bundled difference presentations `Pres` (`X`, `R`, `obs : DiffObs X R`) equipped with `WPath A B` and `WPath2 K L`, compared against pair-map-only equality (`DER-130`) and quotient-collapsed `PresClass` (`DER-701`).
- **Checked results:**
  1. **Pointwise backward homotopies without `funext`:** from `car_htpy : forall x, K.car.fwd x = L.car.fwd x` and `res_htpy : forall r, K.res.fwd r = L.res.fwd r`, equational cancellation derives `bwd_car_htpy` and `bwd_res_htpy` (`[]` under `#print axioms`).
  2. **Vertical and horizontal 2-groupoid laws:** `refl2`, `symm2`, `trans2`, `hcomp2`, `whiskerL`, and `whiskerR` satisfy `refl2_trans2`, `trans2_refl2`, `trans2_symm2`, `symm2_trans2`, `symm2_symm2`, `trans2_assoc`, `hcomp2_refl2`, `whiskerL_eq_hcomp2`, `whiskerR_eq_hcomp2`, `hcomp2_eq_whisker_trans`, `whisker_exchange`, and the 2-groupoid `interchange` law, alongside lifted 1-path laws `compPath_assoc`, `idPath_comp`, `compPath_id`, `compPath_inv`, `invPath_comp`, and `invPath_inv`.
  3. **0-truncation of 1-path spaces vs non-trivial 1-loops (`OWE-30`):** `wpath2EquivEq` (`eq_of_wpath2`, `eq_of_wpath2_of_eq`, `wpath2_of_eq_of_wpath2`, `wpath2_nonempty_iff_eq`) establishes a two-sided bijection between `WPath2 K L` and `PLift (K = L)` via `PresIso.ext` (`wpath2_subsingleton`), while `xorPres_paths_distinct` (`idPath xorPres != xorNegPath`) and `offImagePres_same_pairs_no_wpath2` (parallel 1-paths sharing `mapPair` with empty `WPath2`) confirm that `Pres` itself is a non-trivial 1-groupoid, retiring `presentation_record_equality_terms` as `DISCHARGED_BY DER-14300`.

### 2.2 `DER-14301` · Heterogeneous carrier-crossing readout transport and finite orbit-report descent (`WitnessedDifference.ReadoutPathDescent`, retiring `heterogeneous_crossing_carrier_terms` on `OWE-29` and bridging to `DER-13002`)

- **Task:** transport carrier readouts, difference-symbol readouts, and `NonZeroPair` readouts functorially across distinct carrier types along `WPath A B` (`OWE-29`), characterize quotient descent to `PresClass`, and link finite self-path invariance to `OmegaCodex.Reasoning.ReportDescent.Descends` (`DER-13002`).
- **Comparison class:** heterogeneous paths `K : WPath A B` between presentations with arbitrary carriers `(A.X, A.R)` and `(B.X, B.R)` (`Bool` to `Fin 2` worked crossing), valuations `F : Pres -> Val`, and integer carrier readouts `a : Fin n -> Int` paired with orbit reports `q : Fin n -> K` (`[DecidableEq K]`).
- **Checked results:**
  1. **Heterogeneous transport and `WPath2` coherence (`OWE-29`):** `transportCarrierReadout`, `pullbackCarrierReadout`, `transportResReadout`, and `transportPairReadout` preserve identities (`transportCarrier_id`, `transportRes_id`, `transportPair_id`), compose functorially (`transportCarrier_comp`, `transportRes_comp`, `transportPair_comp`), invert cleanly (`transportCarrier_inv_left`, `transportCarrier_inv_right`, `transportRes_inv_left`, `transportPair_inv_left`, `transportPair_inv_right`), agree across `WPath2` (`transportCarrier_wpath2`, `transportRes_wpath2`, `transportPair_wpath2`), and execute concrete `Bool <-> Fin 2` carrier-crossing transport without type-equality casts (`heterogeneous_bool_fin2_crossing`), retiring `heterogeneous_crossing_carrier_terms` as `DISCHARGED_BY DER-14301`.
  2. **Quotient descent and `DER-13002` orbit-report bridge:** `factorsThroughPresClass_iff_pathInvariant` shows `F : Pres -> Val` factors uniquely through `PresClass` iff invariant along all `WPath A B`. For finite `P : DiffObs (Fin n) R`, integer readout `a : Fin n -> Int`, and an orbit report `q : Fin n -> K` satisfying `q x = q y <-> exists G : PresIso P P, G.car.fwd x = y`, `selfPathInvariant_iff_fibreConstant` and `selfPathInvariant_iff_reportDescends` (citing `OmegaCodex.Reasoning.ReportDescent.descends_iff_fibre_constant`) establish `SelfPathInvariant P a <-> Descends q a`, with concrete descending (`fin2ConstReadout_invariant_and_descends`) and non-descending (`fin2AsymReadout_not_invariant_and_not_descends`) witnesses on `Fin 2` `xor` (`fin2XorOrbitReport_isOrbitReport`).

### 2.3 `DER-14302` · Witnessed h-levels, untruncated `WPath` univalence, finite `|Aut(P)|` censuses, and the host-`Eq` price (`WitnessedDifference.WitnessedUnivalencePrice`, retiring `univalent_identity_host_terms` on `OWE-350`)

- **Task:** characterize witnessed set-level presentations (`IsSetPres A`), establish untruncated presentation univalence for `WPath` at zero extra host-term cost, determine the exact obstruction and price when Lean's built-in equality `A = B` is demanded to carry untruncated `PresIso` paths (`OWE-350`), and compute exhaustive finite h-level and `|Aut(P)|` distributions on `DiffObs` and unary `OmegaCodex.Presentation`.
- **Comparison class and cost measure:** (1) Lean 4.33.0 core witnessed identity `WPath A B` (`0` extra host terms beyond `S0_lean_core_host`), (2) Lean 4.33.0 core built-in equality `A = B` via `bundledOfEq : (A = B) -> WPath A B` (`0` extra host terms, proof-irrelevant), and (3) adding a separate non-UIP univalent host kernel such as Cubical Agda (`+1` host term: `univalent_identity_host_terms`, `OWE-350`), measured by additional trusted host terms beyond `S0_lean_core_host`.
- **Checked results:**
  1. **Witnessed h-levels:** `IsPropPath A B` (`forall K L : WPath A B, Nonempty (WPath2 K L)`) and `IsSetPres A := IsPropPath A A` satisfy `isPropPath_iff_subsingleton`, `isSetPres_iff_aut_trivial` (`IsSetPres A <-> forall K : PresIso A.obs A.obs, K = PresIso.refl A.obs`), `isPropPath_of_isSetPres_left`, and `isSetPres_iff_of_wpath`, with rigid set witnesses `isSetPres_unitPres` and `isSetPres_asymTwoPres` and non-set 1-groupoid witnesses `not_isSetPres_xorPres` and `not_isSetPres_offImagePres`.
  2. **Witnessed-identity untruncated univalence (`0` extra terms):** `wpathUnivalenceBij : Bij (WPath A B) (PresIso A.obs B.obs)` preserves identity, composition, and inverse (`wpathUnivalence_id`, `wpathUnivalence_comp`, `wpathUnivalence_inv`) and retains both distinct automorphisms `{idPath xorPres, xorNegPath}` on `xorPres` (`xorPres_wpath_two_elements`) inside `S0_lean_core_host`.
  3. **Host-`Eq` obstruction and `OWE-350` price:** `bundledOfEq : (A = B) -> WPath A B` satisfies `bundledOfEq_rfl`, `bundledOfEq_injective`, and `bundledOfEq_surjective_self_iff_isSetPres` (`HostEqUnivalentAt A A <-> IsSetPres A`), refuting `HostEqUnivalentAt` at `xorPres` (`not_hostEqUnivalentAt_xorPres`), at `offImagePres` (`not_hostEqUnivalentAt_offImagePres`), and globally (`not_global_hostEqUnivalence`), and equating diagonal `HostEqUnivalenceOnClass C` with rigidity (`hostEqUnivalent_diag_iff_all_isSetPres`, `hostEqUnivalenceOnClass_iff_rigid_discrete`). Thus `univalent_identity_host_terms` (`OWE-350`) is retired as `NEEDED DER-14302` whenever host `Eq` rather than witnessed `WPath` is required to carry untruncated `PresIso` automorphisms on non-set presentations.

## 3. Exhaustive Finite Presentation h-Level and `|Aut(P)|` Censuses (`DER-14302`)

### 3.1 Lawful `DiffObs` Census (`witnessed_identity_stage3.rs`)

Partition-guided enumeration in `witnessed_identity_stage3.rs` matches brute-force table scanning list-for-list across `(1, 1)..(3, 2)` under both `AllMasks` and `ProperZeroOnly` and matches `spine::identity::census` on all 8 reviewed bounds, extending to `(3, 3)`, `(4, 1)`, `(4, 2)`, and proper-zero `(4, 3)` (`1 <= zero_popcount < 3`, excluding degenerate empty-zero and all-zero masks):

| `(n, m)` | Zero scope | `total_presentations` | `set_count` (`\|Aut\| = 1`) | `non_set_count` (`\|Aut\| > 1`) | `iso_classes` | `max_aut` | `\|Aut(P)\| -> count` histogram |
|---|---|---:|---:|---:|---:|---:|---|
| `(1, 1)` | all masks | 1 | 1 | 0 | 1 | 1 | `{1: 1}` |
| `(1, 2)` | all masks | 4 | 4 | 0 | 2 | 1 | `{1: 4}` |
| `(1, 3)` | all masks | 12 | 6 | 6 | 3 | 2 | `{1: 6, 2: 6}` |
| `(2, 1)` | all masks | 1 | 0 | 1 | 1 | 2 | `{2: 1}` |
| `(2, 2)` | all masks | 20 | 8 | 12 | 8 | 2 | `{1: 8, 2: 12}` |
| `(2, 3)` | all masks | 156 | 72 | 84 | 21 | 4 | `{1: 72, 2: 78, 4: 6}` |
| `(3, 1)` | all masks | 1 | 0 | 1 | 1 | 6 | `{6: 1}` |
| `(3, 2)` | all masks | 522 | 420 | 102 | 55 | 6 | `{1: 420, 2: 90, 3: 4, 6: 8}` |
| `(3, 3)` | all masks | 21,870 | 19,872 | 1,998 | 673 | 12 | `{1: 19872, 2: 1872, 3: 60, 6: 60, 12: 6}` |
| `(4, 1)` | all masks | 1 | 0 | 1 | 1 | 24 | `{24: 1}` |
| `(4, 2)` | all masks | 65,566 | 58,464 | 7,102 | 1,545 | 24 | `{1: 58464, 2: 6576, 3: 128, 4: 228, 6: 120, 8: 42, 24: 8}` |
| `(4, 3)` | proper-zero (`1 <= popcount < 3`) | 246,195 | 213,264 | 32,931 | 1,998 | 48 | `{1: 213264, 2: 29880, 3: 576, 4: 1548, 6: 576, 8: 324, 24: 24, 48: 3}` |

Across all 12 checked `DiffObs` cells (`334,349` enumerated lawful presentations total), `292,107` are set-level (`|Aut(P)| = 1`) and `42,242` are non-set 1-groupoids (`|Aut(P)| > 1`), spanning `4,309` isomorphism classes with `max |Aut(P)| = 48` (achieved at proper-zero `(4, 3)`).

### 3.2 Unary `OmegaCodex.Presentation` (`DER-600`) Census (`1 <= n <= 4, 1 <= m <= 3`)

Exhaustive enumeration of all `26,122` unary presentations (`act : Fin n -> Fin n`, `observe : Fin n -> Fin m`) under both joint `(car, res)` (`S_n x S_m`) automorphisms and carrier-only (`S_n` fixing `observe`) automorphisms:

| `(n, m)` | `total` | Joint `(car, res)`: `(set, non_set, classes, max)` and hist | Carrier-only (`observe` fixed): `(set, non_set, classes, max)` and hist |
|---|---:|---|---|
| `(1, 1)` | 1 | `(1, 0, 1, 1)` `{1: 1}` | `(1, 0, 1, 1)` `{1: 1}` |
| `(1, 2)` | 2 | `(2, 0, 1, 1)` `{1: 2}` | `(2, 0, 2, 1)` `{1: 2}` |
| `(1, 3)` | 3 | `(0, 3, 1, 2)` `{2: 3}` | `(3, 0, 3, 1)` `{1: 3}` |
| `(2, 1)` | 4 | `(2, 2, 3, 2)` `{1: 2, 2: 2}` | `(2, 2, 3, 2)` `{1: 2, 2: 2}` |
| `(2, 2)` | 16 | `(8, 8, 6, 2)` `{1: 8, 2: 8}` | `(12, 4, 10, 2)` `{1: 12, 2: 4}` |
| `(2, 3)` | 36 | `(12, 24, 6, 4)` `{1: 12, 2: 18, 4: 6}` | `(30, 6, 21, 2)` `{1: 30, 2: 6}` |
| `(3, 1)` | 27 | `(18, 9, 7, 6)` `{1: 18, 2: 6, 3: 2, 6: 1}` | `(18, 9, 7, 6)` `{1: 18, 2: 6, 3: 2, 6: 1}` |
| `(3, 2)` | 216 | `(180, 36, 22, 6)` `{1: 180, 2: 30, 3: 4, 6: 2}` | `(180, 36, 44, 6)` `{1: 180, 2: 30, 3: 4, 6: 2}` |
| `(3, 3)` | 729 | `(540, 189, 29, 12)` `{1: 540, 2: 144, 3: 12, 4: 18, 6: 12, 12: 3}` | `(648, 81, 138, 6)` `{1: 648, 2: 72, 3: 6, 6: 3}` |
| `(4, 1)` | 256 | `(144, 112, 19, 24)` `{1: 144, 2: 84, 3: 8, 4: 12, 6: 4, 8: 3, 24: 1}` | `(144, 112, 19, 24)` `{1: 144, 2: 84, 3: 8, 4: 12, 6: 4, 8: 3, 24: 1}` |
| `(4, 2)` | 4,096 | `(3120, 976, 114, 24)` `{1: 3120, 2: 840, 3: 32, 4: 60, 6: 24, 8: 18, 24: 2}` | `(3264, 832, 218, 24)` `{1: 3264, 2: 720, 3: 32, 4: 48, 6: 24, 8: 6, 24: 2}` |
| `(4, 3)` | 20,736 | `(16272, 4464, 190, 48)` `{1: 16272, 2: 3744, 3: 48, 4: 504, 6: 72, 8: 72, 12: 12, 16: 9, 48: 3}` | `(18000, 2736, 1005, 24)` `{1: 18000, 2: 2484, 3: 72, 4: 108, 6: 60, 8: 9, 24: 3}` |
| **Total** | **26,122** | **`(20299, 5823, 399, 48)`** `{1: 20299, 2: 4879, 3: 106, 4: 600, 6: 115, 8: 93, 12: 15, 16: 9, 24: 3, 48: 3}` | **`(22304, 3818, 1471, 24)`** `{1: 22304, 2: 3408, 3: 124, 4: 168, 6: 94, 8: 18, 24: 6}` |

## 4. Cubical Agda Bake-Off (`experiments/cubical_agda/README.md`) and `swarm3` Receipt

### 4.1 Cubical Agda Fixed-Target Bake-Off (`OWE-350`)

Recorded in [`experiments/cubical_agda/README.md`](../../../experiments/cubical_agda/README.md) against [`dag/derivations/08_finite_to_continuum/cubical_agda_track.md`](../08_finite_to_continuum/cubical_agda_track.md):
- `Get-Command agda -ErrorAction SilentlyContinue` returned exit code `1` (`agda`, GHC, Cabal, and `agda/cubical` not installed locally; no multi-gigabyte install performed; **nothing landed** on the Agda side, zero `.agda` files).
- On host-term accounting, adding Cubical Agda as a second trusted verifier requires `+1` host term (`univalent_identity_host_terms`, `OWE-350`), whereas Lean 4.33.0 core `WPath A B := PresIso A.obs B.obs` delivers `Bij (WPath A B) (PresIso A.obs B.obs)`, 2-path coherence, heterogeneous transport, and both `xorObs` automorphisms inside `S0_lean_core_host` alone (`0` extra host terms).

### 4.2 External `swarm3` Classification Run Receipt (`DER-14302` / `OWE-350`)

Problem specification [`experiments/swarm3/problems/identity_03_hlevels_census_and_univalence_price.md`](../../../experiments/swarm3/problems/identity_03_hlevels_census_and_univalence_price.md) (frozen alongside [`experiments/swarm3/families/identity.md`](../../../experiments/swarm3/families/identity.md), `identity_01_witnessed_groupoid_and_2paths.md`, and `identity_02_readout_descent_and_crossing.md`) was evaluated with `-ExecuteCandidates` off:
- **Run ID:** `20261118-054345-identity_03_hlevels_census_and_univalence_price-1ddb386a` (`stop = ROUND_LIMIT`, exit code `0`, `launches = 6 / 8`)
- **Digests:** `claim_v1_sha = 6313d43156bdaf4c0b221bb3067cbd18432e99a89a333296c59de27c82c93a43`, `family_sha = d8afcc243be49310d1b0bbfcb15ad302a4bd868d30795c910d72650e7502ecb1`, `harness_sha = eca5a97b16abbfd066eaf94f8f63d80688f19e681c12a54deb94b36ced111429`
- **Model calls and tokens:**
  - `gpt-6.2-sol` (`4` calls: `P1-SOL`, `F1A-SOL`, `F1B-SOL`, `FfinalX1-SOL`): `tokens_in = 46,713`, `tokens_cached = 0`, `tokens_out = 24,428`, cost `$0.337706`
  - `gpt-6.2-astra` (`2` calls: `P2-ASTRA`, `X1-ASTRA`): `tokens_in = 28,522`, `tokens_cached = 0`, `tokens_out = 32,656`, cost `$1.534416`
  - **Combined (`6` calls):** `tokens_in = 75,235`, `tokens_cached = 0`, `tokens_out = 57,084`, Stage 3 USD cost **`$1.872122`** (`3.12%` of the `$60.00` Stage 3 cap; cumulative Stages 1–3 `swarm3` spend: `$5.356430` across `18` calls).
- **Cross-checks:** `X1-ASTRA` matched all 12 `DiffObs` cells (catching `S_2` readout complementation on `Zero = {0, 1}` at `(4, 2)` to give `1,545` classes, confirmed independently by Rust enumeration) and all 12 unary `OmegaCodex.Presentation` cells under both `(car, res)` (`399` classes) and readout-fixing (`1,471` classes) actions.

## 5. Terms Ledger Retirements (`dag/terms_ledger.md`)

Stage 3 retires three main-line `R6` catalog keys in `code/rust/checks/checks_g03/src/terms_ledger.rs`, dropping `R6` distinct `OPEN` terms from `22` to `19` (`<= 20` Stage 3 exit gate) and main-line `OPEN` terms from `68` to `65` (`9` total retired):

1. `presentation_record_equality_terms` (`OWE-30`, `R6`) -> `DISCHARGED_BY DER-14300`
2. `heterogeneous_crossing_carrier_terms` (`OWE-29`, `R6`) -> `DISCHARGED_BY DER-14301`
3. `univalent_identity_host_terms` (`OWE-350`, `R6`) -> `NEEDED DER-14302`

## 6. Lean, Finite Rust Replay, and Mutation Correspondence

| Lean theorems | Rust check (`test_witnessed_identity_stage3.rs`) | Statement mutations (`test_witnessed_identity_stage3_mutations.rs`) |
|---|---|---|
| `bwd_car_htpy`, `bwd_res_htpy`, `wpath2_subsingleton`, `interchange`, `compPath_assoc`, `compPath_inv`, `wpath2_nonempty_iff_eq`, `xorPres_paths_distinct`, `offImagePres_same_pairs_no_wpath2` | `der14300_witnessed_groupoid_2paths_and_interchange` (`xor_obs`, `off_image_obs`, and `24` composable `(2, 3)` isomorphism triples), `explicit_refusal_paths_overflow_domain_and_invalid_models` | `M01_wig_bwd_car_htpy_drops_wpath2_witness`, `M02_wig_interchange_collapses_to_refl2`, `M03_wig_compPath_inv_claims_target_idPath`, `M04_wig_offImagePres_claims_nonempty_wpath2` |
| `transportCarrier_comp`, `transportCarrier_wpath2`, `transportPair_comp`, `heterogeneous_bool_fin2_crossing`, `factorsThroughPresClass_iff_pathInvariant`, `selfPathInvariant_iff_reportDescends`, `fin2AsymReadout_not_invariant_and_not_descends` | `der14301_readout_path_descent_orbit_report_and_crossing` (`94` pairs on `(<=2, <=2)` + `4,176` pairs on `(3, 2)` checked against `report_descent::descent_check`, `PresClass` factorization on `(2, 2)`, `BoolCarrier <-> TwoSlotCarrier` crossing) | `M05_rpd_transportCarrier_wpath2_drops_homotopy`, `M06_rpd_heterogeneous_crossing_claims_asym_equal`, `M07_rpd_selfPathInvariant_iff_descends_drops_orbit_hypothesis`, `M08_rpd_fin2AsymReadout_claims_report_descends` |
| `isSetPres_iff_aut_trivial`, `not_isSetPres_xorPres`, `wpathUnivalence_comp`, `xorPres_wpath_two_elements`, `bundledOfEq_surjective_self_iff_isSetPres`, `not_hostEqUnivalentAt_xorPres`, `not_global_hostEqUnivalence` | `der14302_diff_obs_hlevel_and_aut_histogram_census` (`334,349` `DiffObs` presentations across 12 cells), `der14302_unary_presentation_hlevel_and_aut_histogram_census` (`26,122` unary presentations across 12 cells) | `M09_wup_not_isSetPres_xorPres_flipped_positive`, `M10_wup_xorPres_wpath_drops_negPath_branch`, `M11_wup_bundledOfEq_surjective_self_negates_isSetPres`, `M12_wup_not_global_hostEqUnivalence_claims_global` |

## 7. Claim Hygiene Summary

1. **What it supports:** inside Lean 4.33.0 core (`S0_lean_core_host`), bundled presentations `Pres` carry a witnessed 2-groupoid (`WPath A B := PresIso A.obs B.obs`, `WPath2 K L`) with 0-truncated hom spaces `WPath2 K L <-> K = L` and non-trivial 1-loops on `xorPres` and `offImagePres` (`DER-14300`, retiring `OWE-30` as `DISCHARGED_BY`), functorial heterogeneous carrier/readout/`NonZeroPair` transport across distinct carrier types plus finite equivalence between `Aut(P)` self-path invariance and `OmegaCodex.Reasoning.ReportDescent.Descends` on an orbit report (`DER-14301`, retiring `OWE-29` as `DISCHARGED_BY`), and two-sided `Bij (WPath A B) (PresIso A.obs B.obs)` at `0` extra host terms alongside the exact rigidity boundary `HostEqUnivalentAt A A <-> IsSetPres A` showing non-UIP host identity (`OWE-350`) is `NEEDED` specifically for host-`Eq` untruncated univalence (`DER-14302`), backed by exhaustive Rust `|Aut(P)|` censuses across `334,349` `DiffObs` presentations and `26,122` unary `OmegaCodex.Presentation` instances.
2. **What it does not support:** untruncated presentation univalence for Lean's built-in `Eq` on non-set presentations (`not_hostEqUnivalentAt_xorPres`, `not_hostEqUnivalentAt_offImagePres`), any checked Cubical Agda formalization (`agda` not installed; nothing landed in `experiments/cubical_agda/`), unrestricted holonomy gluing without component data (`OWE-28`), infinite presentation isomorphism decidability, empirical claims about LLMs, or continuous physical gauge models.
3. **The narrowest defensible claim:** across 73 constructive Lean 4.33.0 core theorems (`WitnessedIdentityGroupoid` 27, `ReadoutPathDescent` 25, `WitnessedUnivalencePrice` 21; `#print axioms` within `{propext, Quot.sound}`), `test_witnessed_identity_stage3.rs`, and 12 killed statement mutations in `test_witnessed_identity_stage3_mutations.rs`, `presentation_record_equality_terms` (`OWE-30`) is `DISCHARGED_BY DER-14300`, `heterogeneous_crossing_carrier_terms` (`OWE-29`) is `DISCHARGED_BY DER-14301`, and `univalent_identity_host_terms` (`OWE-350`) is `NEEDED DER-14302` (`R6` `OPEN` terms `22 -> 19`, main-line `OPEN` terms `68 -> 65`), advancing `R6` to `MET_FOR_FINITE`.
4. **The next test needed:** Stage 4 pricing and retirement of remaining main-line `R4`, `R5`, and `R6` catalog terms (including `holonomy_root_choice_terms` on `OWE-28` and remaining `R4` coding/capacity terms), plus re-running `validate_derivation_dag`, `terms_ledger --check`, `test_witnessed_identity_stage3`, and `OMEGA_TEST_LEAN_MUTATIONS=1 cargo test --offline -p checks_g09 --test test_witnessed_identity_stage3_mutations` whenever presentation-identity or report-descent modules change.
