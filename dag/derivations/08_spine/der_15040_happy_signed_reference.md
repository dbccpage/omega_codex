# DER-15040 · Signed HaPPY Stabilizer Reference, Bell Contraction (`Y^T = -Y`), Frozen Partner-Correction Task, and Three Mandatory Controls

Wave 2 Test 3 (`H_bridge`, slice `1 / 3`) on the 6-pentagon, 20-boundary-qubit HaPPY patch (`BlackHoles.HappyMincut`, `DER-12801`). This note constructs the phase-carrying `Z/4` stabilizer reference, establishes consistency with unsigned `boundaryGens20`, defines the frozen partner-correction task and its `Reasoning.ReportDescent` memory lower bound, and isolates three discriminating controls.

## 1. Record

| Artifact | Path / Symbol | Verification scope | Terms (`holds_on`) |
|---|---|---|---|
| Lean 4.33.0 core module | [`fm/lean/Derivations/BlackHoles/HappyThreeReadings.lean`](../../../fm/lean/Derivations/BlackHoles/HappyThreeReadings.lean) (`BlackHoles.HappyThreeReadings`) | Signed Pauli matrix check, 6-pentagon sewing, `Y^T = -Y` check, `PartnerCert` soundness + `2^M_partner <= K` lower bound, Controls `1..3` (kernel dependencies strictly within `{propext, Quot.sound}`, zero Mathlib) | `S0_lean_core_host` (`OWE-01`) |
| Unsigned HaPPY source | [`fm/lean/Sciences/Physics/Relativity/HappyMincut.lean`](../../../lean4/BlackHoles/HappyMincut.lean) (`DER-12801`) | `boundaryGens20 : List Nat` unsigned 40-bit symplectic reference | `S0_lean_core_host` (`OWE-01`) |
| Executable finite Rust oracle | [`code/rust/math/information_theory/information/happy_three_readings.rs`](../../../code/rust/math/information_theory/information/happy_three_readings.rs) | Checked `Z/4` `SignedPauli`, integer/`u128`/`i128` arithmetic (`checked_*` / `try_from`), zero floats, typed `CutRefused` error paths | `S0_lean_core_host` (`OWE-01`) |
| Finite Rust replay suite | [`code/rust/checks/checks_g07/tests/test_happy_three_readings.rs`](../../../code/rust/checks/checks_g07/tests/test_happy_three_readings.rs) | `signed_pauli_algebra_and_bell_y_transpose_reference`, `mandatory_calibrations_and_discriminating_controls`, Control 3 audit | `S0_lean_core_host` (`OWE-01`) |
| Statement-mutation suite | [`code/rust/checks/checks_g09/tests/test_happy_three_readings_mutations.rs`](../../../code/rust/checks/checks_g09/tests/test_happy_three_readings_mutations.rs) | Killed `M01_y_transpose_omitted_still_matches` and `M02_missing_domain_conflated_with_s_qm` under `OMEGA_TEST_LEAN_MUTATIONS=1` | `S0_lean_core_host` (`OWE-01`) |

- **Legacy provenance (`TFQM` & `Gate 0`):** reconstructs and separates the signed stabilizer / Bell contraction and frozen partner-correction reading alongside legacy unsigned HaPPY discussions in read-only `theory_of_finite_quantum_mechanics@8938928218:lean4/AdsHappyToyNotDualityGap.lean` and Gate 0 [`57939fb5:fm/lean/WitnessedDifference/FiniteCorrespondenceGate.lean`](../../../lean4/WitnessedDifference/FiniteCorrespondenceGate.lean) (`DER-15009`). Zero external API spend (`$0`).
- **Layer separation:** formal distinction (`SignedPauli` phase group `Z/4`, Bell projection rules, `PartnerCert` / `ReportDescent` `Answers` + `2^M_partner <= K` bound, `rank_add_memory`), structural obstruction (`ZeroContraction` refusal, `Y^T = -Y` sign mismatch, Control 2 `M_partner = 0 != 1 = S_QM`, Control 3 odd-length `M_comp` parity obstruction), operational specification (fixed wire order, frozen `Lambda_Z = <Z_1, ..., Z_c>`, deterministic pivot lifts `g(p)`), and performed witnessing (finite Rust replay). Nothing here asserts continuum quantum gravity or physical holography.

## 2. Task, Comparison Class, and Cost Measure

- **Task (Signed Reference & Partner-Correction Memory):**
  1. Supply signed stabilizers (`phase in Fin 4` representing `i^{phase}`) for the `|0_L>` 5-qubit pentagon state (`pentagonSigned5`) and the 20-qubit HaPPY boundary patch (`canonicalSignedGens20` / `canGensLit20`), check that sewing via Bell contractions reproduces the signed group while forgetting phases recovers `boundaryGens20` of `GF(2)` rank `20`.
  2. Freeze the cut wire order and Z-probe subalgebra `Lambda_Z = <Z_1, ..., Z_c>` on the `c` cut bonds BEFORE inspecting `S_QM(A)`. For each basis element `p` of `E = Lambda_Z \cap E_A \cap E_B` (`E_i = K_i^\perp`), construct a fixed deterministic pivot lift `g(p) in L` across `Side_A` and `Side_B`. Over reference-relative sign sectors `r in Fin (2^n)` (`L^*`), form the complement report `Q(r) = r|_{L_B}` and partner target `T(r) = (r(g(p)))_{p in basis(E)}`.
- **Comparison class and cost measure:** all finite memory maps `mem' : Fin (2^n) -> Fin K` such that `Answers Q mem' T` (`ReportDescent.Answers` factorizes `T` through `(Q, mem')`), with cost measure = finite alphabet cardinality `K` (minimum memory bit-count `M_partner` with state count lower bound `2^M_partner <= K`).

## 3. Signed Stabilizer Algebra, Sewing, and `Y^T = -Y` Convention

1. **Unsigned vs signed HaPPY reference:** `boundaryGens20` in `HappyMincut.lean` packs 40 symplectic bits `(x_q, z_q)` and stores zero phase bits (`localBlock3` + `centralGens5`). Because `g_4 * ZZZZZ = -I Y Z Y I`, the third generator of each outer pentagon block (`idx < 15 && idx % 3 == 2`) carries `phase = 2` (`-1`).
   - `pauli_mul_matches_2x2_matrices` checks all `16` single-qubit products `P_{x,z} = i^{xz} X^x Z^z` against explicit `2 x 2` Gaussian-integer matrices (`signed_pauli_algebra_and_bell_y_transpose_reference` in Rust).
   - `canonicalSignedGens20_eq_lit`, `canonicalSignedGens20_matches_boundaryGens20`, and `canonicalBasisFast20_eq_lit` verify exact equality with `canGensLit20`, exact recovery of `boundaryGens20` upon forgetting phases, and Hermitian commuting rank-20 consistency.
2. **Bell-contraction sewing (`|Phi+>`) and zero-contraction refusal:**
   - Contracting `+Z_0, -Z_1` across a single Bell bond returns `none` (`zero_contraction_refused_example`) and `Err(CutRefused::ZeroContraction { wire: 0, check: "B_Z" })` in Rust (`mandatory_calibrations_and_discriminating_controls`).
   - `sew_full_happy_patch_matches_canonical` sews the 6 pentagons incrementally into a 20-generator commuting Hermitian set of `GF(2)` rank `20` contained in `canBasisLit20`.
3. **Why `Y^T = -Y` is separate and checked directly (`M01`):**
   - On single-bond sewing (`sewFullHappyPatch`) and cut `(0, 4, 2)` (`resewMatchesCanonical true 0 4 2`), each cut bond has `X` or `Z` tensor action only, so omitting `Y^T = -Y` does not alter single-bond generators.
   - Multi-qubit `Y`-carrying Bell projections detect the transpose sign immediately: on `yBellPairExample` (`[+Y_0 X_1, +Z_0 Z_1, +Y_2 X_3, +Z_2 Z_3]`), `resew_canonical_and_y_transpose_required` checks `bellYTransposeSignOk true = true` (`[-X_0 X_1, +Z_0 Z_1]`) while `bellYTransposeSignOk false = false` (`M01_y_transpose_omitted_still_matches` kills replacing `false` with `true`).
   - In Rust (`signed_pauli_algebra_and_bell_y_transpose_reference`), `resew_sides(&sides, false)` at `(start = 0, len = 10, mask = 6)` likewise flips re-sewn stabilizer signs relative to `canonical_signed_boundary_gens20`.

## 4. `PartnerCert` Decomposition and Upper/Lower Memory Bounds

Given `(qRows, tRows, tSig)` over `Fin (2^n)`:
- `partnerCert_sound_answers` constructs a memory readout from `cert.memSel` rows (`|cert.memSel| = M_partner`) satisfying `Answers Q mem_cert T`.
- `partnerCert_sound_lower_bound` exhibits dual perturbation vectors `y0, y1` via `verifyPartnerCert` showing that any `mem' : Fin (2^n) -> Fin K` satisfying `Answers Q mem' T` forces `2^M_partner <= K`.
- `partnerCert_gf2RankB_additivity` establishes constructive `GF(2)` rank additivity `gf2RankB (qRows ++ tRows) = gf2RankB qRows + cert.memSel.length` directly from `verifyPartnerCert` (using linearity of pivot reduction, explicit `evalBasis` / `coordsBasis` kernel bijection via `ReportDescent.fin_injective_le`, and dual-vector orthogonality with zero `Classical.choice`).
- `rank_add_memory` binds the actual `GF(2)` rank-additivity identity `gf2RankB (qRows ++ tRows) = gf2RankB qRows + mPartner` (`jointRank - lBDim = mPartner` with `lBDim = gf2RankB qRows`), the deficit-split identity `c - mPartner = (c - dimE) + dimKerF` (where `dimKerF = dimE - mPartner`), and both upper and lower memory bounds in one theorem.

## 5. Three Mandatory Controls

| Control | Setup | Lean theorem(s) | Rust witness / check | Observed result |
|---|---|---|---|---|
| **Control 1: Unfiltered Bell wires** | `c` copies of `|Phi+>` across `c` cut wires (`c = 1..4` Lean, `1..5` Rust) | `control1_unfiltered_bell_1_to_4` | `run_unfiltered_bell_control(c)` | `(c_grav, s_qm, m_partner, dim_e, dim_ker_f) = (c, c, c, c, 0)`; `(u, v, h, t) = (0, 0, 0, 0)`; `(m_0, r_0_all, d_0_all, r_0_b, d_0_b) = (c, c, 0, c, 0)` |
| **Control 2: Two-wire symplectic loss** | `U = <X_1>`, `V = <Z_1 X_2>` across `c = 2` wires | `control2_symplectic_loss_separates_m_partner_from_s_qm`, `control2_symplectic_loss_report_descent` | `run_symplectic_loss_control()` | `c = 2`, `(u, v, h, t) = (1, 1, 0, 1)`, **`S_QM = 1`** vs **`dim E = 0, dim ker f = 0, M_partner = 0`** (`Answers` holds with `K = 2^0 = 1`; `M02` kills `mPartner = 1`) |
| **Control 3: Literal complement-report candidate** | `Q_comp(s) = s|_B`, `T_comp(s) = s|_A` (`M_comp = |A| - S_QM(A)`) | `complement_report_parity_obstruction`, `control3_complement_report_disagrees_200_odd_intervals` | `full_380_interval_and_410_minimizer_joint_audit` | `l - s != s` for every odd `l`; disagrees with `S_QM` on **`200 / 200`** odd intervals (threshold `>= 160`, **`180`** where `S_QM == c_grav`), first at `(start = 0, len = 1, M_comp = 0, S_QM = 1)` |

## 6. Claim Hygiene Summary

1. **What it supports:** within `S0_lean_core_host` (`BlackHoles.HappyThreeReadings`, kernel dependencies strictly within `{propext, Quot.sound}`), the 20-qubit HaPPY boundary state admits a consistent `Z/4` signed stabilizer presentation recovering `boundaryGens20` upon forgetting phases; Bell sewing requires `Y^T = -Y` on `Y`-carrying contractions (`bellYTransposeSignOk`, `(0, 10, 6)` re-sewing); frozen Z-probe partner correction (`M_partner`) obeys exact `Answers` upper and `2^M_partner <= K` lower bounds; Control 2 separates `M_partner = 0` from `S_QM = 1` when `E = {0}` via symplectic pairing (`t = 1`); and Control 3 rules out `M_comp = |A| - S_QM(A)` on all `200` odd intervals.
2. **What it does not support:** claiming that `M_partner = S_QM` holds for arbitrary tensor networks or arbitrary stabilizer codes without checking `c - dim E = 0` and `dim(ker f) = 0` (refuted directly by Control 2), nor any continuum AdS/CFT duality claim.
3. **The narrowest defensible claim:** for the signed 20-qubit HaPPY patch and the frozen `Lambda_Z = <Z_1, ..., Z_c>` wire convention, all algebra, sewing signs, `PartnerCert` `Answers` / `2^M_partner <= K` bounds, and discriminating Controls `1..3` are checked in Lean 4.33.0 core and matched by integer-checked Rust execution with `M01..M02` statement mutations killed.
4. **The next test needed:** evaluate the frozen reading jointly with `S_QM`, `c_grav`, `(u, v, h, t)`, and `(m_0, r_0, d_0)` across all `380` intervals and all `410` minimizing surface masks (`DER-15041`), then classify all `40` strict deficits and check cohomology and `|D_5|` symmetries (`DER-15042`).
