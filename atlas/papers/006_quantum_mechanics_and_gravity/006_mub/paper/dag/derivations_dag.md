# Certify any positive global gap for any four bases in ℂ⁶

The [global witness](#goal-global-gap) is the sole active target. [The indexed witness](#q6-witness) establishes an explicit gap on imported symmetry and single-ray terms. The quantitative landing and direct polynomial routes remain open for an independent proof. [What remains](../../notes/what_remains.md) · [Dependency record](derivations_dag.json)

Rebuild this edition with `python3 -B atlas/papers/006_quantum_mechanics_and_gravity/006_mub/provenance/inventory/render_derivations_dag.py`. Add `--check` to compare it to the JSON and check the linked source declarations.

## GOAL-GLOBAL-GAP

A quantitative witness for any four orthonormal bases in complex dimension six

**Status** `PROVED_WITH_IMPORTED_RESULTS`.

**Holds On (Terms)** Certify one explicit rational δ > 0, uniform over every ordered quadruple of complex 6 × 6 unitary basis matrices. · For each input return $r<s$ and original column indices $i,j$ with $\bigl|\,|\langle b_{r,i},b_{s,j}\rangle|^2-1/6\,\bigr|>\delta$.

**Dependencies** Any one complete route. [Q6-WITNESS](#q6-witness), [GOAL-GLOBAL-GAP-LOCAL](#goal-global-gap-local)

Q6-WITNESS supplies δ = 10^(-6379·9^156) and an original-index selector on the published exact-triple symmetry and single-ray terms.

1/40,000 is a candidate to test globally. The deposited Fourier witness certifies this bound for two exact completing bases of a Fourier reference pair. The rotated-triple counterexample excludes a uniform collision-floor argument at 1/40. The four-basis gap at that tolerance remains open. The direct-product benchmark (BENCH-DIRECT-PRODUCT) gives the unrestricted minimum an upper bound of 1/18.

For a proof independent of the imported symmetry coverage, certify a rational δ strictly below the minimum of the largest of 216 discrepancies over U(6)⁴. Equivalently, for every triple whose 108 internal entries are in the closed δ-band, prove that the unit vectors with all 18 readings in that band contain no orthonormal basis. Refining enclosures of the original entries until one clears δ returns the indices.

Lean defines GlobalGapWitness, excludes Attainable 4 from any positive gap witness, and reduces both open routes. `GlobalGapWitness`, `no_four_mub_of_globalGapWitness`, `globalGapWitness_of_quantitativeLanding`, `globalGapWitness_of_polynomialGap`. [GlobalGapWitness.lean](../../../../../fm/lean/Math/MUB/GlobalGapWitness.lean)

Lean derives GlobalGapWitness q6Eta on Q6WitnessTerms. `q6_global_gap_witness`. [QuantGapWitness.lean](../../../../../fm/lean/Math/MUB/QuantGapWitness.lean)

**Evidence** [what_remains.md](../../notes/what_remains.md) · [fourier-witness.md](../../manuscripts/forced-rays/local-replacement/fourier-witness.md) · [fourier-witness-replay.md](../../manuscripts/forced-rays/local-replacement/fourier-witness-replay.md) · [approximate_triple_floor_counterexample.md](../../notes/approximate_triple_floor_counterexample.md) · [proof.md](../../research/quantitative-gap/proof.md) · [GlobalGapWitness.lean](../../../../../fm/lean/Math/MUB/GlobalGapWitness.lean) · [QuantGapWitness.lean](../../../../../fm/lean/Math/MUB/QuantGapWitness.lean)

## ROUTE-QUANTITATIVE-LANDING

Quantitative landing among the six transitions

**Status** `OPEN`.

**Holds On (Terms)** Under the closed hypothesis that every discrepancy is at most a chosen δ, certify that one of the six pairs enters a region with an exclusion valid at that tolerance. · Apply each ambient transformation to all four bases and track the two remaining bases’ approximate completion conditions and original indices.

**Dependencies** All listed terms. [QLAND-DELTABAND-COVERS](#qland-deltaband-covers), [QLAND-APPROX-LANDING](#qland-approx-landing)

The transition identities hold for arbitrary unitaries. The existing exact-quartet lemma assumes landing, and an exact-completion exclusion supplies no tolerance for near-unbiased inputs by itself.

Bound the landing error and local exclusion margins over every region reached at the same rational δ. Use the reflected tile as a local test of ray coverage and index recovery.

Lean types the ambient-unitary quantitative landing obligation and shows on declared Terms that it yields GlobalGapWitness δ (route remains OPEN). `QuantitativeLandingTerms`, `globalGapWitness_of_quantitativeLanding`. [GlobalGapWitness.lean](../../../../../fm/lean/Math/MUB/GlobalGapWitness.lean)

For nearly flat unit vectors the squared-overlap perturbation against a unit vector is at most 12δ, and at most 8δ for δ ≤ 1/8. Given a region certificate with margins γH ≥ 13δ, γOrth ≥ 6δ and γCross ≥ 13δ for 0 < δ < 1/6, a pair in that region yields a witness in the original ordering. Global use also requires a landing proof for every quadruple in the closed band. `vecInner_flatProj_pair_sub_norm_le`, `vecInner_flatProj_ortho_norm_le`, `normSq_vecInner_flatProj_pair_diff`, `normSq_vecInner_unit_flatProj_diff`, `DeltaBandCoverCert`, `local_exclusion_of_deltaBandCoverCert`, `indexed_witness_of_deltaBandCoverCert`, `globalGapWitness_of_deltaBandLanding`. [DeltaBandTransfer.lean](../../../../../fm/lean/Math/MUB/DeltaBandTransfer.lean)

**Evidence** [what_remains.md](../../notes/what_remains.md) · [QuartetLanding.lean](../../manuscripts/forced-rays/local-replacement/region-pairs/QuartetLanding.lean) · [ForcedRay.lean](../../manuscripts/forced-rays/local-replacement/ForcedRay.lean) · [QuartetLanding.lean](../../../../../fm/lean/Math/MUB/QuartetLanding.lean) · [ForcedRay.lean](../../../../../fm/lean/Math/MUB/ForcedRay.lean) · [GlobalGapWitness.lean](../../../../../fm/lean/Math/MUB/GlobalGapWitness.lean) · [DeltaBandTransfer.lean](../../../../../fm/lean/Math/MUB/DeltaBandTransfer.lean)

## ROUTE-POLYNOMIAL-GAP

Direct polynomial infeasibility for a rational gap

**Status** `OPEN`.

**Holds On (Terms)** Fix $U_0=I$ by a common unitary. Parameterize the three remaining unitary matrices by real and imaginary parts and impose $U_k^*U_k=I$. · For all six pairs and all 36 entries per pair, impose $1/6-\delta\le |(U_r^*U_s)_{ij}|^2\le 1/6+\delta$.

**Dependencies** Any one complete route. [POLY-POSITIVSTELLENSATZ-HIGHER](#poly-positivstellensatz-higher), [POLY-EXACT-CAD-OR-BB](#poly-exact-cad-or-bb)

A certified feasible tuple refutes the tested margin. Smaller rational candidates remain open.

Test δ = 1/40,000. Certify infeasibility of all the closed constraints for this or another positive rational δ. This yields a strict discrepancy in an original entry.

Lean types the closed polynomial infeasibility obligation and shows on declared Terms that it yields GlobalGapWitness δ (route remains OPEN). `PolynomialGapTerms`, `globalGapWitness_of_polynomialGap`. [GlobalGapWitness.lean](../../../../../fm/lean/Math/MUB/GlobalGapWitness.lean)

**Evidence** [what_remains.md](../../notes/what_remains.md) · [GlobalGapWitness.lean](../../../../../fm/lean/Math/MUB/GlobalGapWitness.lean)

## DAG-01

Constructive complex MUB triplets in dimension six (N(6) >= 3)

**Status** `CERTIFIED`.

**Holds On (Terms)** Standard complex inner product on C^6 · The product triple T_0 uses the identity and the orthonormalized tensor-product bases X_2 ⊗ Q_0 and Y_2 ⊗ Q_1

**Paper claims** `MUB-01`, `MUB-19`, `MUB-23`.

The product witness constructs three bases in the concrete complex Lean model. The core cyclotomic sources and native checks verify separate exact realizations.

Lean constructs an attainable family of three actual complex orthonormal bases. `attainable_three`. [Model.lean](../../../../../fm/lean/Math/MUB/Model.lean)

Core Lean checks the tensor overlap witness. `d6_kron_overlap_witness`. [TensorComposition.lean](../../../../../fm/lean/Math/MUB/TensorComposition.lean)

**Evidence** [OpenAIFiniteBridge.lean](../../../../../fm/lean/Math/MUB/OpenAIFiniteBridge.lean) · [TensorComposition.lean](../../../../../fm/lean/Math/MUB/TensorComposition.lean) · [TwoCirculant.lean](../../../../../fm/lean/Math/MUB/TwoCirculant.lean) · [openai_bridge.rs](../../../../../code/rust/math/mub/src/openai_bridge.rs) · [mub_invariant_systems.py](../../implementation/code/python/mub_invariant_systems.py) · [Model.lean](../../../../../fm/lean/Math/MUB/Model.lean) · [Model.lean](../../implementation/lean4/Model.lean) · [TensorComposition.lean](../../implementation/lean4/TensorComposition.lean)

## DAG-02

Agreement margin exclusion bridge (m(T) > 1/6 excludes a fourth unbiased basis)

**Status** `CERTIFIED`.

**Holds On (Terms)** Three orthonormal bases of C^6 · Fourth unit vector v unbiased to all 18 basis rays satisfies p_{Bj}(v) = 1/6 and C_T(v) = 1/6

**Paper claims** `MUB-04`.

The finite Parseval expression is 1/6 at flat readings. A supplied pure-state floor greater than 1/6 excludes a fourth unbiased ray for that fixed triple. With m(T) ≥ 6671528671451/39062500000000, one of the 18 true probabilities differs from 1/6 by more than 13/500. A per-entry error of at most 1/1000 gives a reported discrepancy greater than 1/40.

A 1/40 internal band alone cannot supply a collision floor above 409/2400. See [the rotated triple](#counter-approx-triple-floor).

Lean proves the conditional rational margin inequalities. `excludes_flat_readings`, `weakest_floor_margin`. [AgreementMargin.lean](../../../../../fm/lean/Math/MUB/AgreementMargin.lean)

**Evidence** [AgreementMargin.lean](../../../../../fm/lean/Math/MUB/AgreementMargin.lean) · [agreement.rs](../../../../../code/rust/math/mub/src/agreement.rs) · [AgreementMargin.lean](../../implementation/lean4/AgreementMargin.lean)

## COUNTER-APPROX-TRIPLE-FLOOR

A rotated orthonormal triple refutes the proposed uniform 1/40 collision floor

**Status** `VERIFIED`.

**Holds On (Terms)** Three orthonormal bases of ℂ⁶ with all 108 internal cross probabilities within 1/40 of 1/6. · The cost is the mean collision probability of one unit pure state across those three bases. Its minimum over such states is m(T) for the fixed triple.

**Paper claims** `MUB-04`.

**Dependencies** All listed terms. [DAG-02](#dag-02)

The exact maximum internal discrepancy is 14/591. One unit state gives m(T) ≤ C_T(v) = 37454688212/220178010375, below 409/2400 by 2154060461/7045696332000. For a real rotation pair (c,s) ≠ (0,0), the maximum internal discrepancy is |cs|/[3(c²+s²)], attained at column zero of H.

This refutes every uniform floor L > 409/2400 on that class. The state itself has discrepancy 31/1230 at column 1 of R. Excluding an entire orthonormal fourth basis at 1/40 remains open.

Rust checks the Gram matrices, cross probabilities, state normalization and all three collision sums. `verify_approximate_triple_floor`. [approximate_triple_floor.rs](../../implementation/code/rust/approximate_triple_floor.rs)

Core Lean (v4.33.0) verifies Gram identities, max internal discrepancy 14/591 < 1/40, collision sums, mean < 409/2400, and R1 discrepancy 31/1230 > 1/40 over Z[i, omega, sqrt(2), sqrt(5)]. `triple_orthonormal`, `r_h_discrepancy_le`, `r_k_discrepancy_le`, `h_k_discrepancy_le`, `r_h_k_max_discrepancy_lt_one_fortieth`, `v_collision_sums_exact`, `v_cost_below_409_2400`, `r1_v_discrepancy_gt_one_fortieth`. [ApproxTripleFloor.lean](../../../../../fm/lean/Math/MUB/ApproxTripleFloor.lean)

Mathlib Lean lifts the exact counterexample into MUBN6Full.CMatrix and MUBN6Full.Coord -> C. `rMat_unitary`, `hMat_unitary`, `kMat_unitary`, `r_h_k_internal_discrepancy_le_14_591`, `vVec_collision_mean_lt_409_2400`, `r1_vVec_discrepancy_gt_one_fortieth`, `approx_triple_floor_counterexample`. [ApproxTripleFloorBridge.lean](../../../../../fm/lean/Math/MUB/ApproxTripleFloorBridge.lean)

**Evidence** [approximate_triple_floor_counterexample.md](../../notes/approximate_triple_floor_counterexample.md) · [approximate_triple_floor.rs](../../implementation/code/rust/approximate_triple_floor.rs) · [what_remains.md](../../notes/what_remains.md) · [ApproxTripleFloor.lean](../../../../../fm/lean/Math/MUB/ApproxTripleFloor.lean) · [ApproxTripleFloorBridge.lean](../../../../../fm/lean/Math/MUB/ApproxTripleFloorBridge.lean)

## BENCH-DIRECT-PRODUCT

Sharp discrepancy for four direct qubit–qutrit product bases

**Status** `PROVED`.

**Holds On (Terms)** Minimize the largest absolute discrepancy from 1/6 across all 216 cross-basis probabilities. · Each of the four bases is a Cartesian product of a qubit basis and a qutrit basis in the same factorization of ℂ⁶.

**Paper claims** `MUB-30`.

**Dependencies** All listed terms. [DAG-01](#dag-01)

The Bloch Gram bound forces a squared product overlap of at least 2/9. Tetrahedral qubit axes paired with four mutually unbiased qutrit bases give exactly 108 probabilities of 1/9 and 108 of 2/9 in the integer Rust replay. The restricted minimum is 1/18.

This example proves Δ₆ ≤ 1/18 for arbitrary bases. The unrestricted four-basis question at 1/40 remains open.

Lean verifies the tetrahedral qubit x qutrit MUB construction (108 at 1/9, 108 at 2/9), Δ₆ ≤ 1/18, and the Bloch Gram sharpness bound ≥ 1/18. `tetra_qutrit_orthonormal`, `tetra_qutrit_probability_counts`, `tetra_qutrit_discrepancy_eq_one_eighteenth`, `direct_product_discrepancy_ge_one_eighteenth`, `delta6_le_one_eighteenth`. [DirectProductBenchmark.lean](../../../../../fm/lean/Math/MUB/DirectProductBenchmark.lean)

**Evidence** [what_remains.md](../../notes/what_remains.md) · [direct-product-replay.md](../../research/quantitative-gap/direct-product-replay.md) · [paper_claim_ledger.md](../paper_claim_ledger.md) · [DirectProductBenchmark.lean](../../../../../fm/lean/Math/MUB/DirectProductBenchmark.lean)

## DAG-03

Isolated Fourier/product triple wall m(T_0) = (24 - sqrt(6))/120, 72 attaining rays and a 177-box quadrant cover

**Status** `CERTIFIED`.

**Holds On (Terms)** The fixed normalized product triple T_0. In Lean, the coordinate columns have squared length 1 and the other two bases use phases doubled to give squared length 24. · The 441×441 Gram certificate, 370 exact row ratios, and the equality-locus rank and symmetry terms.

**Paper claims** `MUB-01`, `MUB-08`.

**Dependencies** All listed terms. [DAG-01](#dag-01)

The 177-box cover concerns one fixed first-quadrant gauge cell. The global floor for this fixed triple uses the Gram argument, while the 72-ray equality count uses the separate locus computation.

Lean gives the count under its completeness and symmetry inputs. `isolated_equality_count_eq_72`. [IsolatedLocus.lean](../../../../../fm/lean/Math/MUB/IsolatedLocus.lean)

The two Rust entry points replay the listed orbit and the separately supplied modular ranks. `verify_isolated_kit_archive`, `verify_isolated_ranks_from_v13_zip`. [isolated_locus.rs](../../../../../code/rust/math/mub/src/isolated_locus.rs)

Lean records the scale of the displayed columns and verifies their exact Gram identities. `t0LengthSq`, `t0_within_basis_gram`, `t0_between_basis_mub`. [IsolatedWall.lean](../../../../../fm/lean/Math/MUB/IsolatedWall.lean)

The standalone Rust replay authenticates the archived row ratios. `verify_published_ratios_from_v13_zip`. [published_ratios.rs](../../implementation/code/rust/published_ratios.rs)

**Evidence** [IsolatedWall.lean](../../../../../fm/lean/Math/MUB/IsolatedWall.lean) · [IsolatedLocus.lean](../../../../../fm/lean/Math/MUB/IsolatedLocus.lean) · [isolated_wall.rs](../../../../../code/rust/math/mub/src/isolated_wall.rs) · [published_ratios.rs](../../../../../code/rust/math/mub/src/published_ratios.rs) · [isolated_locus.rs](../../../../../code/rust/math/mub/src/isolated_locus.rs) · [published_ratios.rs](../../implementation/code/rust/published_ratios.rs) · [IsolatedLocus.lean](../../implementation/lean4/IsolatedLocus.lean) · [IsolatedWall.lean](../../implementation/lean4/IsolatedWall.lean)

## DAG-04

Szöllősi center T₁ Bareiss Gram proof and a certified family floor strictly above 1/6

**Status** `CERTIFIED`.

**Holds On (Terms)** Two-parameter Szollosi family on the closed fundamental sector · Hydrated T1-center-proof.zip and family-minimum.zip replayed in zero-float Rust

**Paper claims** `MUB-02`, `MUB-16`.

Rust checks all six Bareiss blocks and the perturbation inputs for the center. It verifies the eight stages of the separate family-floor replay from the hydrated archive.

Rust checks the family minimum archive after authentication. `verify_family_minimum_archive_with_digest`. [family_bounds.rs](../../../../../code/rust/math/mub/src/family_bounds.rs)

Lean verifies 1/512 − 1/1000 = 61/64000 and derives strict positivity on the perturbation terms. `positivity_margin_exact`, `center_gram_bridge_positivity`. [CenterGramBridge.lean](../../../../../fm/lean/Math/MUB/CenterGramBridge.lean)

The standalone Rust entry points check the authenticated center certificate. `verify_positive_blocks`, `certify_t1_center_gram`. [t1_center_gram.rs](../../implementation/code/rust/t1_center_gram.rs)

**Evidence** [CenterLocus.lean](../../../../../fm/lean/Math/MUB/CenterLocus.lean) · [CenterGramBridge.lean](../../../../../fm/lean/Math/MUB/CenterGramBridge.lean) · [t1_center_gram.rs](../../../../../code/rust/math/mub/src/t1_center_gram.rs) · [family_bounds.rs](../../../../../code/rust/math/mub/src/family_bounds.rs) · [center-integer.json](../../manuscripts/one-equator-three-axes/evidence/center-integer.json) · [t1_center_gram.rs](../../implementation/code/rust/t1_center_gram.rs) · [CenterGramBridge.lean](../../implementation/lean4/CenterGramBridge.lean)

## DAG-05

800-corner invariant separation of F_6 and S_6 plus 225 cross-ratio mod-24 phase-invariant spectra

**Status** `CERTIFIED`.

**Holds On (Terms)** Unnormalized order-six complex Hadamard representatives over Z[zeta_6] / Z[zeta_24] · 400 unordered 3x3 corners per matrix and 225 2x2 cross-ratio quartets modulo 24 · The two-circulant cross-ratios use the fixed witnesses (1,1,i) and (1,1,-1) as the circulant first rows

**Paper claims** `MUB-06`.

The three finite spectra use the displayed matrices and their fixed orientation. `tao_cross_ratio_spectrum`, `two_circulant_cross_ratio_spectrum`, `f6_cross_ratio_spectrum`. [ExceptionalCorners.lean](../../../../../fm/lean/Math/MUB/ExceptionalCorners.lean)

**Evidence** [ExceptionalCorners.lean](../../../../../fm/lean/Math/MUB/ExceptionalCorners.lean) · [exceptional_corners.rs](../../../../../code/rust/math/mub/src/exceptional_corners.rs) · [8_checks.py](../../../../../atlas/papers/006_quantum_mechanics_and_gravity/006_mub/classification/8_checks.py)

## DAG-06

Universal odd-dilation two-circulant character cancellation and Jaswal Appendix A.2 Exception #3

**Status** `CERTIFIED`.

**Holds On (Terms)** Signed adjoint two-circulant block form with six unit-modulus phases · Odd integer dilation m (with 3 not dividing m on F^T(x,y))

**Paper claims** `MUB-05`, `MUB-18`.

The core rational and cyclotomic statements supply the parity and clock terms. `two_circulant_odd_dilation_cancels`, `clocked_triplet_odd_dilation_cancels`. [TwoCirculant.lean](../../../../../fm/lean/Math/MUB/TwoCirculant.lean)

**Evidence** [TwoCirculant.lean](../../../../../fm/lean/Math/MUB/TwoCirculant.lean) · [SzollosiLaurentPairing.lean](../../../../../fm/lean/Math/MUB/SzollosiLaurentPairing.lean) · [two_circulant.rs](../../../../../code/rust/math/mub/src/two_circulant.rs) · [jaswal_appendix_a2.rs](../../../../../code/rust/math/mub/src/jaswal_appendix_a2.rs)

## DAG-07

Imported OpenAI Lean upper bound N(6) <= 5 and core-only finite bridges

**Status** `IMPORTED_AND_LOCAL`.

**Holds On (Terms)** Standard complex Hilbert space of dimension six · Finite algebraic bridge hypotheses in OpenAIFiniteBridge.lean

**Paper claims** `MUB-11`, `MUB-12`, `MUB-19`, `MUB-20`, `MUB-21`, `MUB-22`, `MUB-23`, `MUB-24`.

**Dependencies** All listed terms. [DAG-01](#dag-01)

The imported Lean bound is five. The binary64 bound of three in Entry 266 is a separate computer-assisted result. The local finite bridges keep that upper-bound proposition as an explicit term.

The imported Mathlib theorems give the bound five. `family_size_le_five`, `N6_le_five`. [OaiMub_Results_Bounds.lean](../../../../../fm/lean/Math/MUB/OaiMub_Results_Bounds.lean)

**Evidence** [OaiMub_Results_Bounds.lean](../../../../../fm/lean/Math/MUB/OaiMub_Results_Bounds.lean) · [OpenAIFiniteBridge.lean](../../../../../fm/lean/Math/MUB/OpenAIFiniteBridge.lean) · [PrimePowerOddChar.lean](../../../../../fm/lean/Math/MUB/PrimePowerOddChar.lean) · [SmallDimensionMUB.lean](../../../../../fm/lean/Math/MUB/SmallDimensionMUB.lean) · [TaoLaurentRing.lean](../../../../../fm/lean/Math/MUB/TaoLaurentRing.lean) · [CombinatorialGluing.lean](../../../../../fm/lean/Math/MUB/CombinatorialGluing.lean)

## DAG-08

Quarantine of R6 (L=2 defect proxy) and R7 (coordinate sampling) as NOT_A_CERTIFICATE

**Status** `ENFORCED`.

**Holds On (Terms)** Explicit counterexamples showing truncated defect proxies and finite point samples cannot certify continuum nonexistence

**Paper claims** `MUB-09`, `MUB-25`.

R6 proxy outputs, R7 coordinate samples and withdrawn legacy cover receipts have historical custody only. The active ledger supplies their current status.

**Evidence** [paper_claim_ledger.md](../paper_claim_ledger.md) · [mub6_roadmap.md](../../notes/research/mub6_roadmap.md) · [runtime_adapter.rs](../../../../../code/rust/math/mub/src/runtime_adapter.rs)

## CT-01

Cardenes Wuttig-Tindall 2,775 seed-ID scope audit and 383,829-cell Fourier-shell receipt check

**Status** `INDEX_REPLAYED`.

**Holds On (Terms)** Retained balls.tsv, seed-summary.json, and fourier-shell.json digests at NoFourMUBS commit ab10f340db18562797139a8e8cd2abc72aaf9fb4

**Paper claims** `MUB-03`.

The deposited input audit checks seed IDs, scope and Fourier shell accounting. The continuous enclosure and every shell leaf inequality are separate verification tasks.

**Evidence** [8_checks.py](../../../../../atlas/papers/006_quantum_mechanics_and_gravity/006_mub/classification/8_checks.py) · [balls.tsv](../../../../../atlas/papers/006_quantum_mechanics_and_gravity/006_mub/evidence/classification/balls.tsv) · [seed-summary.json](../../../../../atlas/papers/006_quantum_mechanics_and_gravity/006_mub/evidence/classification/seed-summary.json) · [fourier-shell.json](../../../../../atlas/papers/006_quantum_mechanics_and_gravity/006_mub/evidence/classification/fourier-shell.json)

## NEXT-CT-1

Seed 2312 has 192 excluded patterns and 23 symmetry-classified patterns on the CWT enclosure terms

**Status** `PARTIAL`.

**Holds On (Terms)** Exact rational/interval evaluation of split rules and leaf elimination inequalities from the defining equations · Negative control mutating a valid leaf and confirming verifier refusal

**Paper claims** `MUB-03`.

**Dependencies** All listed terms. [CT-01](#ct-01)

Independent seed geometry encloses all 16 cells, checks 32 oriented center roots and matches 32 side branches to the parent. The 16 center completions enclose 144 entries. On the rebuilt colour domains, 91 integer row-orthogonality inequalities and 101 six-colour graph exclusions rule out 192 patterns. Closed-box localization and contraction with q ≤ 615729/1000000 force balanced order-three symmetry for any completion in each of the other 23. A zero moving inverse is rejected on cell 0010, pattern 9. The 28 patterns on the eight lower children are empty. Exact containment of the nominal balls with radius 1 + 2^(-53) forces ||u||² + u₃ - Σ_{i≠3}|uᵢ| > 2^(-52) + 2^(-106) for any completing basis in normalized parent coordinates.

Whole-cell corner flatness uses the published weighted-defect theorem. The bin cover, common-matrix pair bounds and cubic and moving-derivative enclosures come from the pinned CWT implementation. This replay covers seed 2312.

Independently certify the Stage C bin cover, the common-matrix pair bounds used for 101 graph exclusions and the analytic enclosures used for 23 symmetry classifications.

**Evidence** [b2312-replay.json](../../../../../atlas/papers/006_quantum_mechanics_and_gravity/006_mub/evidence/classification/b2312-replay.json) · [geometry.md](../../../../../atlas/papers/006_quantum_mechanics_and_gravity/006_mub/evidence/ct/b2312/geometry.md) · [ct_seed_geometry.rs](../../../../../code/rust/math/mub/src/ct_seed_geometry.rs) · [ct_seed_geometry.py](../../implementation/code/python/ct_seed_geometry.py) · [side-bridge.json](../../verification/kits/seed-2312-fixed-cap/side-bridge.json) · [pattern-derivation.md](../../verification/kits/seed-2312-fixed-cap/pattern-derivation.md) · [check_patterns.py](../../verification/kits/seed-2312-fixed-cap/check_patterns.py) · [pattern_geometry.py](../../verification/kits/seed-2312-fixed-cap/pattern_geometry.py) · [pattern_symmetry.py](../../verification/kits/seed-2312-fixed-cap/pattern_symmetry.py) · [check_pattern_evidence.py](../../verification/kits/seed-2312-fixed-cap/check_pattern_evidence.py) · [pattern-domains.json.gz](../../verification/kits/seed-2312-fixed-cap/pattern-domains.json.gz) · [row-separators.json](../../verification/kits/seed-2312-fixed-cap/row-separators.json) · [pattern-replay.json](../../verification/kits/seed-2312-fixed-cap/pattern-replay.json)

## NEXT-CT-2

Replay all 2,775 CWT seed records, including 402 subdivision trees, and all 383,829 Fourier-shell leaves

**Status** `OPEN`.

**Holds On (Terms)** Zero unresolved leaves across all 402 trees and all 383,829 shell cells under exact rational/interval arithmetic

**Paper claims** `MUB-03`.

**Dependencies** All listed terms. [NEXT-CT-1](#next-ct-1), [DAG-08](#dag-08)

## NEXT-CT-3

Certify CWT 4-phase reconstruction, non-Tao quotient connectedness, and seed-ball + Fourier chart coverage

**Status** `OPEN`.

**Holds On (Terms)** Strict-corner hypotheses away from F_6 and S_6 · Interval chart handoffs covering the connected non-Tao component

**Paper claims** `MUB-03`.

**Dependencies** All listed terms. [NEXT-CT-2](#next-ct-2), [DAG-05](#dag-05)

## J-01

Jaswal 1,565 surviving ID partition across 9 deposited lists

**Status** `INDEX_REPLAYED`.

**Holds On (Terms)** Deposited jaswal-assembly-lists.zip under CC BY 4.0

**Paper claims** `MUB-03`.

The disjoint survivor ID lists establish the finite inventory. They supply neither the local cover geometry nor a proof of completeness of the survivor list.

**Evidence** [8_checks.py](../../../../../atlas/papers/006_quantum_mechanics_and_gravity/006_mub/classification/8_checks.py) · [jaswal-assembly-lists.zip](../../../../../atlas/papers/006_quantum_mechanics_and_gravity/006_mub/evidence/classification/jaswal-assembly-lists.zip)

## OPT-J-1

Optional backup route: replay Jaswal 8,630 seed cover certificates and order-3 clock characterization

**Status** `DEFERRED`.

**Holds On (Terms)** Jaswal’s cover and clock criterion terms, including the pinned survivor inventory.

**Paper claims** `MUB-03`.

**Dependencies** All listed terms. [J-01](#j-01), [J-CLOCK-ANALYTIC](#j-clock-analytic), [DAG-06](#dag-06)

## W-01

Zero-float cover engine, Lean MUBN6Full soundness bridge and separate six-seed Diţă theorem

**Status** `CERTIFIED`.

**Holds On (Terms)** Exact rational interval arithmetic. The Fourier–Diţă engine covers a closed two-parameter domain with five dephased ray phases. · The DitaTorus six-seed replay is a separate fixed-triple perturbation theorem.

**Paper claims** `MUB-10`, `MUB-25`.

Lean reflects the displayed slice and assembles the theorem on supplied ray and graph terms. `slice_collar_no_four_mub_of_ray_cover`. [ReflectedSlices.lean](../../../../../fm/lean/Math/MUB/ReflectedSlices.lean)

**Evidence** [n6_cover.rs](../../../../../code/rust/math/mub/src/n6_cover.rs) · [MUBN6Full.lean](../../../../../fm/lean/Math/MUB/MUBN6Full.lean) · [ReflectedSlices.lean](../../../../../fm/lean/Math/MUB/ReflectedSlices.lean) · [ReflectedSlices.lean](../../implementation/lean4/ReflectedSlices.lean)

## NEXT-W-1

Prove the indexed physical gap in Lean on the reflected tile, then on the entire Fourier family

**Status** `OPEN`.

**Holds On (Terms)** On the 51-label reflected tile [-7/128, -5/96] × [11/96, 15/128] (turns), supply hroot for the five root arcs, hray : CertifiedRay sliceS sliceHconj labels rootArcs, and hclique for the concrete masks. · Ordered column-to-label assignments for two completing bases and a strict physical overlap gap on every omitted cross edge, including shared labels.

**Paper claims** `MUB-03`, `MUB-25`, `MUB-29`.

**Dependencies** All listed terms. [FOURIER-INDEX-GAP](#fourier-index-gap), [FOURIER-TRANSPORT](#fourier-transport)

The slice theorem concludes ¬ HasFourMUBExtension H on its cover, graph, parameter and collar terms. Lean already excludes the physical corner [0, 1/64]⁵.

Cover [0, 1]⁵ on the reflected tile. Accept the authentic fixture and reject a correctly rehashed false one-label cover at geometry even when its graph passes. Use crossGapOfCliques to obtain original column indices whose squared overlap differs from 1/6 by more than 1/40,000.

Compare a four-dimensional proof covering both fifth-phase branches with five-dimensional replay. The projected verifier used fewer terminal cells and took longer on both published examples. Extend the physical witness to all 725 active tiles and formalize index-preserving Fourier transport.

Physical corner exclusion and conditional reflected-slice exclusion. `slice_collar_excludes_corner_box`, `slice_collar_no_four_mub_of_ray_cover`. [ReflectedSlices.lean](../../../../../fm/lean/Math/MUB/ReflectedSlices.lean)

Ordered clique labels give indices once each omitted edge has a physical gap. `crossGapOfCliques`. [ForcedRay.lean](../../../../../fm/lean/Math/MUB/ForcedRay.lean)

Lean converts integer Span.misses strips into exact rational overlap margins and proves a concrete kernel-reflected delta-band exclusion on the reflected tile corner box [0,1/64]^5 for all 0 <= delta <= 1/144. `normSq_margin_of_span_misses`, `cornerBoxMargin_ok`, `slice_collar_excludes_corner_box_delta`. [DeltaBandTransfer.lean](../../../../../fm/lean/Math/MUB/DeltaBandTransfer.lean)

**Evidence** [MUBN6Full.md](../../../../../fm/lean/Math/MUB/MUBN6Full.md) · [fourier-witness.md](../../manuscripts/forced-rays/local-replacement/fourier-witness.md) · [ReflectedSlices.lean](../../../../../fm/lean/Math/MUB/ReflectedSlices.lean) · [ForcedRay.lean](../../manuscripts/forced-rays/local-replacement/ForcedRay.lean) · [reflected.txt](../../implementation/code/tests/fixtures/local-witness/reflected.txt) · [paper.tex](../../manuscripts/forced-rays/local-replacement/paper.tex) · [what_remains.md](../../notes/what_remains.md) · [ForcedRay.lean](../../../../../fm/lean/Math/MUB/ForcedRay.lean) · [DeltaBandTransfer.lean](../../../../../fm/lean/Math/MUB/DeltaBandTransfer.lean)

## RAY-SEEDS

Every completing basis hits the exact box K on the five named closed seed balls

**Status** `LOCAL`.

**Holds On (Terms)** Pinned CWT whole-seed enclosures and Stage C guard · Rational overlap floor above 1/6 and exact outside-graph six-clique search

**Paper claims** `MUB-26`.

**Evidence** [audit.json](../../verification/kits/seed-2312-fixed-cap/audit.json) · [seed-1912-second-16.json](../../verification/kits/seed-2312-fixed-cap/seed-1912-second-16.json) · [check_1912.py](../../verification/kits/seed-2312-fixed-cap/check_1912.py) · [normal-form.json](../../manuscripts/forced-rays/local-replacement/data/normal-form.json) · [results.json](../../manuscripts/forced-rays/local-replacement/data/results.json) · [mub-five-seed-replay.zip](../../verification/kits/five-seed-replay/mub-five-seed-replay.zip)

## RAY-FOURIER

Minimum eight-ray hitting set for the 16 standard Fourier completions, with local transport

**Status** `LOCAL`.

**Holds On (Terms)** Grassl’s Theorem 2 exhausts the 48 common rays and 16 completing bases at (I,F_6). · The task is to meet every completing basis with a subset of these rays. The cost is the number chosen, and the selected rays have an exact nonzero cross-overlap gap. · Transport to a neighborhood uses compactness of U(6).

**Paper claims** `MUB-27`.

Grassl’s Theorem 2 supplies exhaustiveness of the 48 eligible Fourier rays. The minimum measures hitting the 16 completing bases in that system. Compactness gives qualitative transport to neighboring reference pairs.

**Evidence** [mub-forced-cap-two-page-proof.pdf](../../manuscripts/forced-rays/mub-forced-cap-two-page-proof.pdf) · [check_fourier.py](../../verification/kits/fourier-eight-rays/check_fourier.py)

## RAY-TILES

Two products of phase regions exclude a quartet on two Fourier–Diţă collars

**Status** `LOCAL`.

**Holds On (Terms)** Pinned closed parameter tiles, 3/2000 componentwise collar and either full ray cover; Fourier-centered 1/200 box uses its own five-phase replay · Two-product hitting on every deposited candidate pairing and the certified normalized gap

**Paper claims** `MUB-28`.

**Dependencies** All listed terms. [RAY-PROJECTION-D](#ray-projection-d)

Both closed 3/2000 component collars have complete ray covers. The square-root-free label-products certify gaps greater than 1/40 and 1/64 on the reflected and near-Fourier tiles respectively.

**Evidence** [box-results.json](../../manuscripts/forced-rays/local-replacement/region-pairs/box-results.json) · [fiber-results.json](../../manuscripts/forced-rays/local-replacement/region-pairs/fiber-results.json) · [coverage-results.json](../../manuscripts/forced-rays/local-replacement/region-pairs/coverage-results.json) · [edge-results.json](../../manuscripts/forced-rays/local-replacement/region-pairs/edge-results.json) · [regions.json](../../manuscripts/forced-rays/local-replacement/region-pairs/regions.json)

## NEXT-RAY-COVER

Land one of the six transitions of a hypothetical quartet in a locally excluded region

**Status** `OPEN`.

**Holds On (Terms)** Four pairwise mutually unbiased bases in complex dimension six, with the same intermediate bases in the transition identities. · For some r < s, one permitted ambient transformation carries all four bases together, placing the selected pair in a region with a proved local exclusion and preserving its two completions.

**Paper claims** `MUB-03`, `MUB-29`.

The Route C count concerns abstract labels. Its separate complete-family theorem takes a seven-basis chart landing as a term. The four-basis transition is the obligation here.

Derive the landing term of noFourOfTransitionLanding using quartet-specific constraints. The six transition identities give no established bound forcing a pair into the Fourier collar. The size of a sufficient supplementary atlas remains open.

The archived Route C Lean result excludes a complete seven-basis family on its supplied certified triple-landing terms. `FourierTripleLandingPremise`, `no_complete_mub6_of_fourier_triple_landing`. [RouteCFourierLandingBypass.lean](../../../../../fm/lean/Math/MUB/RouteCFourierLandingBypass.lean)

A covered pair and its local exclusion rule out a quartet on the supplied landing term. `noFourOfTransitionLanding`. [QuartetLanding.lean](../../../../../fm/lean/Math/MUB/QuartetLanding.lean)

**Evidence** [proof-tasks.md](../../manuscripts/forced-rays/proof-tasks.md) · [RouteCFourierLandingBypass.lean](../../../../../fm/lean/Math/MUB/RouteCFourierLandingBypass.lean) · [QuartetLanding.lean](../../manuscripts/forced-rays/local-replacement/region-pairs/QuartetLanding.lean) · [what_remains.md](../../notes/what_remains.md) · [QuartetLanding.lean](../../../../../fm/lean/Math/MUB/QuartetLanding.lean)

## GOAL-EXH

An end-to-end exhaustive nonextension or direct quartet-exclusion route with local coverage

**Status** `OPEN_GATE`.

**Holds On (Terms)** One complete local route supplies coverage and the exclusion on that covered class.

**Paper claims** `MUB-03`.

**Dependencies** Any one complete route. [GOAL-GLOBAL-GAP-LOCAL](#goal-global-gap-local), [GOAL-LOCAL-FOURIER](#goal-local-fourier), [GOAL-CT-CHAIN](#goal-ct-chain), [GOAL-MMVW-CHAIN](#goal-mmvw-chain), [GOAL-OAI-DIRECT-CHAIN](#goal-oai-direct-chain), [GOAL-J-CHAIN](#goal-j-chain)

## GOAL-N6-EQ-3

Derive N(6) = 3 without an imported classification or upper-bound theorem

**Status** `TARGET`.

**Holds On (Terms)** Constructive existence N(6) >= 3 (DAG-01) · For a classification route, combine coverage with the applicable nonextension proof in every class, including DAG-02 through DAG-04 where applicable · Exhaustive triplet coverage or direct quartet exclusion (GOAL-EXH)

**Paper claims** `MUB-01`, `MUB-02`, `MUB-03`, `MUB-04`, `MUB-16`.

**Dependencies** All listed terms. [DAG-01](#dag-01), [GOAL-EXH](#goal-exh)

GOAL-FOURIER-N6 already gives the independent quantitative witness combined with the imported positive classification. This node tracks a locally supplied global landing or exhaustive nonextension proof.

## H6-01

Constructive right-quaternionic quartet in H^6 (N_H(6) >= 4)

**Status** `CERTIFIED`.

**Holds On (Terms)** Right quaternionic Hilbert inner product and Erlwein's explicit four bases

**Paper claims** `MUB-07`.

**Evidence** [QuaternionicMUB6.lean](../../../../../fm/lean/Math/MUB/QuaternionicMUB6.lean) · [quaternionic_quartet.rs](../../../../../code/rust/math/mub/src/quaternionic_quartet.rs)

## H6-02

Isolated quaternionic exclusions and the 40,922-cell scalar compact cover on the four equal-sign circles

**Status** `CERTIFIED`.

**Holds On (Terms)** 384 certified isolated rays and equal-sign v = iu circle pair on S^1

**Paper claims** `MUB-07`, `MUB-17`.

**Dependencies** All listed terms. [H6-01](#h6-01)

The scalar data close every equal-sign phase row. The complete kernel matrix-to-scalar verification remains in H6-MATRIX-REPLAY. Other circle pairs and unclassified rays remain outside these terms.

Lean checks the reflected row total and scalar maximum. `deposited_totals`. [CompactCoverData.lean](../../../../../fm/lean/Math/MUB/CompactCoverData.lean)

Lean covers every unit phase and derives physical exclusion from the explicit row estimates. `unit_phase_has_checked_row`, `Row.exclude_normalized_ray`. [CompactCover.lean](../../../../../fm/lean/Math/MUB/CompactCover.lean)

**Evidence** [circles_compact_cover.rs](../../../../../code/rust/math/mub/src/circles_compact_cover.rs) · [QuaternionicObstructions.lean](../../../../../fm/lean/Math/MUB/QuaternionicObstructions.lean) · [MubBridge.lean](../../../../../fm/lean/Math/MUB/MubBridge.lean) · [CompactCoverData.lean](../../../../../fm/lean/Math/MUB/CompactCoverData.lean) · [CompactCover.lean](../../../../../fm/lean/Math/MUB/CompactCover.lean) · [CompactCoverData.lean](../../implementation/lean4/CompactCoverData.lean) · [CompactCover.lean](../../implementation/lean4/CompactCover.lean)

## H6-03

Opposite-sign / mixed circle-pair obstructions and global unbiased ray classification in H^6

**Status** `OPEN`.

**Holds On (Terms)** Remaining circle-pair loci and unclassified unbiased rays outside the 384+8 catalog

**Paper claims** `MUB-07`, `MUB-17`.

**Dependencies** All listed terms. [H6-02](#h6-02)

## D10-01

Dimension-ten wall search and exact involution, with separate product, Weyl and Pauli controls

**Status** `SCOPED`.

**Holds On (Terms)** Numerical Newton residual and PSLQ searches on rounded targets, without a certified relation exclusion · 72000 Clifford elements scanned at alignment tolerance 1e-9 · Exact Lean involution and fixed-locus identities for the specified operator

**Paper claims** `MUB-08`, `MUB-13`, `MUB-14`, `MUB-15`.

**Dependencies** All listed terms. [DAG-03](#dag-03)

Exact statements concern the specified operator. The separate numerical ray search establishes the reported tolerance match. `uMat_antiunitary_involution`, `d10_real_fixed_locus_dimension_summary`. [DimensionTenStabilizer.lean](../../../../../fm/lean/Math/MUB/DimensionTenStabilizer.lean)

The report distinguishes a skipped search, a returned candidate and completion without a candidate. `consolidate_d10_summary`. [d10_wall_status.rs](../../../../../code/rust/math/mub/src/d10_wall_status.rs)

The Weyl relations and finite rook bound concern the order-six board. `zx_eq`, `seven_rooks_defect_at_least_eleven`. [WeylHeisenbergD6.lean](../../../../../fm/lean/Math/MUB/WeylHeisenbergD6.lean)

**Evidence** [DimensionTenStabilizer.lean](../../../../../fm/lean/Math/MUB/DimensionTenStabilizer.lean) · [WeylHeisenbergD6.lean](../../../../../fm/lean/Math/MUB/WeylHeisenbergD6.lean) · [d10_wall_status.rs](../../../../../code/rust/math/mub/src/d10_wall_status.rs) · [lift-law-lemma-2026-06-12.json](../../verification/kits/isolated-wall/evidence/lift-law-lemma-2026-06-12.json)

## REFAC-00

Recorded M5 source custody and its thematic monograph

**Status** `COMPLETE`.

**Holds On (Terms)** Original SHA-256 identities of 429 M5 entries and all 607 earlier PIN manifest rows.

The live disposition index preserves all 429 M5 source identities and all 607 PIN references. The present ledger has 30 claims.

**Evidence** [paper.md](../paper.md) · [paper_claim_ledger.md](../paper_claim_ledger.md) · [attribution_and_licenses.md](../../attribution_and_licenses.md) · [monograph_disposition.jsonl](../../notes/monograph_disposition.jsonl)

## REFAC-01

Topical layout and checked reconstruction of the original source editions

**Status** `COMPLETE`.

**Holds On (Terms)** Preserved SHA-256 provenance map and explicit Noah Erlwein (Apache-2.0 / CC BY 4.0) + Jeremy H. Carroll attribution

**Dependencies** All listed terms. [REFAC-00](#refac-00)

**Evidence** [check_decomposition_bijection.py](../../provenance/inventory/check_decomposition_bijection.py) · [monograph_disposition.jsonl](../../notes/monograph_disposition.jsonl) · [source_manifest.tsv](../../archive/source_manifest.tsv) · [jsonl_inventory.md](../../notes/jsonl_inventory.md)

## REFAC-02

Flat standalone Rust sources, Lean mirrors and verified Python replacements

**Status** `PARTIAL`.

**Holds On (Terms)** Zero PolyForm-Noncommercial-1.0.0 crate dependencies in standalone atlas/papers/006_quantum_mechanics_and_gravity/006_mub/code · Automated parity tests between standalone mub_derivations and omega_codex code/rust/math/mub + fm/lean/Math/MUB

**Dependencies** All listed terms. [REFAC-01](#refac-01), [REFAC-03](#refac-03)

All 70 standalone Rust files are in code/rust. The 41 canonical math sources have recorded flat copies, with layout and dependency adaptations checked. The historical signed replay kits keep their original editions.

Eight active Python calculators have verified Rust replacements. Keep the operational runners and the independent Python calculations pending equivalent native replays.

**Evidence** [check_dual_home_parity.py](../../provenance/inventory/check_dual_home_parity.py) · [lakefile.toml](../../implementation/lean4/lakefile.toml) · [Cargo.toml](../../implementation/code/Cargo.toml) · [check_parity.py](../../implementation/code/python/check_parity.py) · [rust-replacement-parity.json](../../evidence/rust-replacement-parity.json) · [README.md](../../implementation/lean4/README.md) · [receipt.json](../../implementation/code/tests/fixtures/local-witness/receipt.json) · [sources.yaml](../../implementation/code/sources.yaml)

## REFAC-03

Recent web literature search (Nov-Dec 2026) and retention of the NoFourMUBS MIT notice

**Status** `COMPLETE`.

**Holds On (Terms)** Retain the upstream MIT copyright and permission notice with the distributed verification materials

**Evidence** [literature_radar_2026_12.md](../../notes/literature_radar_2026_12.md) · [web-leads.jsonl](../../literature/web-leads.jsonl) · [LICENSE](../../../../../atlas/papers/006_quantum_mechanics_and_gravity/006_mub/classification/evidence/b2312/LICENSE)

## RAY-SEED-GAP

Any two completions on the five seed balls have a cross overlap greater than 1/4

**Status** `LOCAL`.

**Holds On (Terms)** Dephased normalized rays in K with half-widths (15,16,29,13,11) in 1/192-turn units · One hitting ray in each of the two completing bases on the same labelled chart

**Paper claims** `MUB-26`.

**Dependencies** All listed terms. [RAY-SEEDS](#ray-seeds)

Exact Rust checks the rational floor greater than 3 for the real part of the unnormalized overlap. Existing whole-ball witnesses supply the hit.

**Evidence** [paper.tex](../../manuscripts/forced-rays/local-replacement/paper.tex) · [local_witness.rs](../../implementation/code/rust/local_witness.rs) · [receipt.json](../../implementation/code/tests/fixtures/local-witness/receipt.json)

## RAY-PROJECTION-D

Feasible projected rays have D > 8 on either original collar

**Status** `LOCAL`.

**Holds On (Terms)** Unscaled unimodular centre entries, per-component collar at most 1/200, norm of the column sum sqrt(6), abs(z)=1

**Paper claims** `MUB-28`.

If the discriminant enclosure is strictly negative, the arc is excluded. Otherwise a column with the lower endpoint of D below 1/4 is skipped for branch division. Unresolved cells are subdivided.

**Evidence** [paper.tex](../../manuscripts/forced-rays/local-replacement/paper.tex) · [local_witness.rs](../../implementation/code/rust/local_witness.rs) · [fiber_coverage.cpp](../../manuscripts/forced-rays/local-replacement/region-pairs/fiber_coverage.cpp) · [receipt.json](../../implementation/code/tests/fixtures/local-witness/receipt.json)

## RAY-REFINED-MIN

Two products are necessary and sufficient on both refined graphs with free shared-label rejection

**Status** `LOCAL`.

**Holds On (Terms)** Fixed refined 64-direction possible-unbiased graph for each of the two tiles. The task is to separate candidate six-cliques after free shared-label rejection. The cost is the number of safe region products. · The two-product upper bound uses all candidate pairs. The two disjoint cores force the lower bound with 97 and 213 search states.

**Paper claims** `MUB-28`.

**Dependencies** All listed terms. [RAY-TILES](#ray-tiles)

The Rust replay finds zero retained edges across each displayed product on both refined masks. The raw older masks retain 4 and 12, and 19 and 10 respectively. The one-bit selector routes every candidate pair.

This optimization uses the refined graphs. Geometric separation on the tiles is independent of graph minimality.

Lean proves the selector given the hit terms. `oneBitProductWitness`. [TwoProducts.lean](../../../../../fm/lean/Math/MUB/TwoProducts.lean)

**Evidence** [paper.tex](../../manuscripts/forced-rays/local-replacement/paper.tex) · [local_witness.rs](../../implementation/code/rust/local_witness.rs) · [edge-results.json](../../manuscripts/forced-rays/local-replacement/region-pairs/edge-results.json) · [receipt.json](../../implementation/code/tests/fixtures/local-witness/receipt.json) · [disjoint_products.rs](../../implementation/code/rust/disjoint_products.rs) · [TwoProducts.lean](../../manuscripts/forced-rays/local-replacement/region-pairs/TwoProducts.lean) · [TwoProducts.lean](../../../../../fm/lean/Math/MUB/TwoProducts.lean)

## GOAL-LOCAL-FOURIER

Exclude a quartet by locally supplied Fourier landing and the indexed witness

**Status** `OPEN`.

**Holds On (Terms)** A Fourier-family pair of the quartet is identified before applying the witness to the other two bases. · The closed-domain transport and ray-to-label replay give a strict gap in the original column indices.

**Paper claims** `MUB-03`, `MUB-29`.

**Dependencies** All listed terms. [NEXT-RAY-COVER](#next-ray-cover), [FOURIER-TRANSPORT](#fourier-transport), [FOURIER-INDEX-GAP](#fourier-index-gap), [NEXT-W-1](#next-w-1)

For this Fourier route, instantiate NEXT-RAY-COVER with the certified Fourier region. A landing proof that also uses supplementary regions must supply their quartet exclusions.

**Evidence** [fourier-witness.md](../../manuscripts/forced-rays/local-replacement/fourier-witness.md) · [QuartetLanding.lean](../../manuscripts/forced-rays/local-replacement/region-pairs/QuartetLanding.lean) · [QuartetLanding.lean](../../../../../fm/lean/Math/MUB/QuartetLanding.lean)

## GOAL-CT-CHAIN

Combine covered chart reconstruction with exclusion on every chart used by the CWT route

**Status** `OPEN`.

**Holds On (Terms)** Checked cover union and compatible representation; entire analytic and finite exclusion chain supplied under the same chart terms

**Dependencies** All listed terms. [NEXT-CT-3](#next-ct-3), [FOURIER-TRANSPORT](#fourier-transport), [FOURIER-INDEX-GAP](#fourier-index-gap), [DAG-03](#dag-03), [DAG-04](#dag-04)

Record a pointwise map from the complete cover to checked nonextension certificates, including the Fourier shell. Neither a cover alone nor a seed count closes this route.

## GOAL-J-CHAIN

Combine a complete Jaswal classification reduction with exclusion on every surviving class

**Status** `DEFERRED`.

**Holds On (Terms)** Full reconstruction terms for the upstream reduction and verified nonextension of all surviving classes

**Dependencies** All listed terms. [J-01](#j-01), [J-CLOCK-ANALYTIC](#j-clock-analytic), [OPT-J-1](#opt-j-1), [FOURIER-TRANSPORT](#fourier-transport), [FOURIER-INDEX-GAP](#fourier-index-gap)

Prove exhaustiveness and verify the nonextension map. List partition checks and a seed replay alone do not close this route.

## H6-MATRIX-REPLAY

Kernel replay of the complete equal-sign matrix corpus

**Status** `PARTIAL`.

**Holds On (Terms)** Pinned scalar deposit and addressed numerical matrix receipts · A kernel proof for every cell before applying the integrated physical exclusion

**Dependencies** All listed terms. [H6-02](#h6-02)

The pinned A3 stack verified 9 sample matrix receipts. Full assembly on that stack still requires the other 40,913 receipts.

**Evidence** [paper_claim_ledger.md](../paper_claim_ledger.md) · [External receipt 1](https://github.com/dbccpage/omega_codex/pull/920)

## FOURIER-RAY-COVER

Closed Fourier–Diţă parameter partition and continuous ray-to-label cover

**Status** `CERTIFIED`.

**Holds On (Terms)** Closed fundamental triangle in turns and independent 3/2000 entrywise collar in the unnormalized matrix · All feasible dephased rays lie in a label on each of 725 active tiles; 84 leaves lie outside the triangle

**Paper claims** `MUB-29`.

**Dependencies** All listed terms. [W-01](#w-01)

A pinned full Rust replay checks 809 closed partition leaves, including the complete five-phase ray traversal on 725 active tiles. Its minimum ray/partition margin is 15/549755813888.

The ray/partition margin measures the geometry checks. The cross-overlap interval bound belongs to FOURIER-INDEX-GAP.

Rust checks all 809 leaves and the ray-to-label traversal on the 725 active tiles. `verify_dita_torus_global_cover`. [dita_torus_global.rs](../../implementation/code/rust/dita_torus_global.rs)

**Evidence** [fourier-witness-replay.md](../../manuscripts/forced-rays/local-replacement/fourier-witness-replay.md) · [dita_torus_global_cover.json](../../implementation/lean4/dita_torus_global_cover.json) · [dita_torus_global.rs](../../implementation/code/rust/dita_torus_global.rs)

## FOURIER-INDEX-GAP

A missing cross edge returns a squared-overlap discrepancy greater than 1/40000

**Status** `CERTIFIED`.

**Holds On (Terms)** The fixed graphs and the 1/1024-turn label grid; exact normalized overlap arithmetic on all omitted cross edges · Every physical completion is assigned in column order to an orthogonality clique

**Paper claims** `MUB-29`.

**Dependencies** All listed terms. [FOURIER-RAY-COVER](#fourier-ray-cover)

The audit recomputes 3,007,008 unordered label pairs including diagonals. All 1,495,225 omitted edges have a lower gap of at least 68142414119905/2594073385365405696, strictly above 1/40000. All 725 cross-clique checks pass.

Rust checks every omitted edge and selects indices from ordered label assignments. `verify_dita_witnesses`, `active_tile_for`, `cross_indices`. [dita_witness.rs](../../implementation/code/rust/dita_witness.rs)

Lean proves the indexed statement for any candidate clique size. `crossGapOfCliques`. [ForcedRay.lean](../../../../../fm/lean/Math/MUB/ForcedRay.lean)

**Evidence** [ForcedRay.lean](../../manuscripts/forced-rays/local-replacement/ForcedRay.lean) · [dita_witness.rs](../../../../../code/rust/math/mub/src/dita_witness.rs) · [fourier-witness-replay.md](../../manuscripts/forced-rays/local-replacement/fourier-witness-replay.md) · [dita_witness.rs](../../implementation/code/rust/dita_witness.rs) · [ForcedRay.lean](../../../../../fm/lean/Math/MUB/ForcedRay.lean)

## FOURIER-TRANSPORT

Nearest lattice representative transports to the closed fundamental triangle

**Status** `ANALYTIC`.

**Holds On (Terms)** Fourier monomial row/column actions and common conjugation; squared overlaps and completing column positions are preserved

**Paper claims** `MUB-29`.

**Evidence** [fourier-witness.md](../../manuscripts/forced-rays/local-replacement/fourier-witness.md)

## FOURIER-TRIPLE-CLASS

Each complex dimension-six MUB triple contains a Fourier-family pair

**Status** `IMPORTED`.

**Holds On (Terms)** Cárdenes Wuttig–Tindall Theorem 3 and Supplementary Proposition S.7, on their stated atlas coverage terms

**Paper claims** `MUB-29`.

**Evidence** [fourier-witness.md](../../manuscripts/forced-rays/local-replacement/fourier-witness.md) · [External receipt 1](https://arxiv.org/abs/2611.06917)

## GOAL-FOURIER-N6

N(6) = 3 on the imported Fourier-transition classification

**Status** `CONDITIONAL`.

**Holds On (Terms)** A Fourier-family pair from any three bases of a putative quartet · Verified uniform quantitative witness on the transported pair · Product triple attaining three

**Paper claims** `MUB-29`.

**Dependencies** All listed terms. [DAG-01](#dag-01), [FOURIER-INDEX-GAP](#fourier-index-gap), [FOURIER-TRANSPORT](#fourier-transport), [FOURIER-TRIPLE-CLASS](#fourier-triple-class)

The logical assembly uses a certified landing and the local exclusion on its terms. `noFourOfTransitionLanding`. [QuartetLanding.lean](../../../../../fm/lean/Math/MUB/QuartetLanding.lean)

**Evidence** [fourier-witness.md](../../manuscripts/forced-rays/local-replacement/fourier-witness.md) · [QuartetLanding.lean](../../manuscripts/forced-rays/local-replacement/region-pairs/QuartetLanding.lean) · [QuartetLanding.lean](../../../../../fm/lean/Math/MUB/QuartetLanding.lean)

## Q6-REDUCE

Reduce four ordered bases to a triple plus one ray and a bounded integer polynomial

**Status** `PROVED`.

**Holds On (Terms)** Common left unitary preserves labelled squared overlaps. · Keep all 108 triple overlaps and 18 overlaps with column zero of basis 3. · 156 real coordinates on [-1,1], degree at most 8 and coefficient sum below 10^9.

Lean proves the 126-overlap left-unitary reduction, zero characterization on Cube156, degree <= 8, and l1Norm <= 376,692,271 < 10^9. `tupleAt`, `origProb_left_unitary`, `q6ResidualPoly`, `evalReal_q6ResidualPoly_nonneg`, `evalReal_q6ResidualPoly_eq_input`, `evalReal_q6ResidualPoly_eq_zero_iff`, `q6ResidualPoly_totalDegree_le`, `q6ResidualPoly_l1Norm_le`, `q6ResidualPoly_l1Norm_lt`. [QuantGapReduction.lean](../../../../../fm/lean/Math/MUB/QuantGapReduction.lean)

**Evidence** [proof.md](../../research/quantitative-gap/proof.md) · [README.md](../../research/quantitative-gap/README.md) · [QuantGapReduction.lean](../../../../../fm/lean/Math/MUB/QuantGapReduction.lean)

## Q6-TRIPLES

Order-three symmetry of exact triples and the obstruction to one additional unit ray

**Status** `IMPORTED`.

**Holds On (Terms)** Cárdenes Wuttig–Tindall §III.1, symmetry coverage for exact triples. · A three-point Fourier inversion gives the original K_xi columns. Sun Theorem 8.2 applies to the original rays of the third basis. · Use the exact-input symmetry only at a zero of the residual.

Lean proves the 3-point Fourier inversion bridge to Sun K_xi and positivity of q6ResidualPoly on Cube156 under ExactTripleClockTerms. `ExactTripleClockTerms`, `fourier_three_point_inversion`, `clock_bridge_no_unbiased_vector`, `q6ResidualPoly_pos_on_cube`. [QuantGapTriples.lean](../../../../../fm/lean/Math/MUB/QuantGapTriples.lean)

**Evidence** [proof.md](../../research/quantitative-gap/proof.md) · [README.md](../../research/quantitative-gap/README.md) · [QuantGapTriples.lean](../../../../../fm/lean/Math/MUB/QuantGapTriples.lean)

## Q6-HEIGHT

Give a rational floor for a positive degree-eight integer polynomial on the cube

**Status** `PROVED`.

**Holds On (Terms)** An integer polynomial in 156 real coordinates, total degree at most 8, coefficient absolute sum strictly below 10^9, and strict positivity throughout the closed cube [-1,1]^156. · Use minima of the degree-ten perturbation on a fixed relatively open face and bound an integer determinant. · No genericity, no isolation of critical points and no exact input-chart extension assumed.

Lean proves Cube156 compactness attainment, the positive-root lower bound, and the height arithmetic bounds, deriving 10*mu >= 10^(-12756*q6N) from Q6AlgebraicHeightTerms. `q6_exists_cube_min`, `poly_pos_root_ge_inv_l1Norm`, `q6_entry_height_lt`, `q6_det_height_le`, `Q6AlgebraicHeightTerms`, `ten_mu_ge_pow10`. [QuantGapHeight.lean](../../../../../fm/lean/Math/MUB/QuantGapHeight.lean)

From those terms, Lean constructs the height witness. The integer determinant gives a nonzero polynomial vanishing at ten times the minimum. Specialization to q6ResidualPoly still takes strict positivity on the cube. `q6AlgebraicHeightTerms_of_pos`, `q6ResidualPoly_heightTerms`. [QuantGapHeightProof.lean](../../../../../fm/lean/Math/MUB/QuantGapHeightProof.lean)

**Evidence** [proof.md](../../research/quantitative-gap/proof.md) · [README.md](../../research/quantitative-gap/README.md) · [QuantGapHeight.lean](../../../../../fm/lean/Math/MUB/QuantGapHeight.lean) · [QuantGapHeightProof.lean](../../../../../fm/lean/Math/MUB/QuantGapHeightProof.lean)

## Q6-SYMMETRY

Seek a math-only proof of the order-three symmetry for every exact MUB triple

**Status** `OPEN`.

**Holds On (Terms)** Common order-three unitary of eigenvalue multiplicities 2,2,2, fixes one basis raywise and cycles each other basis in two cycles of length three. · This would replace the imported coverage step. The Fourier bridge and Sun Theorem 8.2 then give positivity without a classification into strata. · Current certified ray regions are local and do not imply this symmetry.

**Dependencies** Any one complete route. [Q6-BSM6-LEMMA](#q6-bsm6-lemma), [NEXT-CT-3](#next-ct-3), [MMVW-CONJ2-LOCAL](#mmvw-conj2-local), [OPT-J-1](#opt-j-1)

The proposed C2 row-quotient dichotomy fails even for the dephased order-six Fourier matrix (rows 0 and 3 give three copies each of +1 and -1). Additionally, pure C0/C1 projection-composition and quadratic/cubic matrix identities on X = 6vv^* - I_6 admit exact countermodels via orthogonal 5D subspaces D_0,D_1,D_2 in (6P - I_6)^perp, and full MASA + Bargmann 3-cycle data reduce faithfully to torus feasibility |z| = |A^* z| = |B^* z| = 1.

Lean types the open order-three clock symmetry obligation and shows on declared Terms that it yields q6ResidualPoly > 0 under Sun Theorem 8.2 (stays OPEN). `HasOrderThreeClockSymmetry`, `OrderThreeTripleSymmetry`, `residualF_pos_of_order_three_symmetry`. [QuantGapTriples.lean](../../../../../fm/lean/Math/MUB/QuantGapTriples.lean)

Lean establishes C0 orthogonality of traceless diagonal subspaces, row-norm 5 for any unbiased quadratic solution, and the exact cubic gap 120 - sum lambda_i^3 = sum (5 - lambda_i)(lambda_i + 1)^2 >= 0; abstract D_0,D_1,D_2 in X^perp countermodels block projection-only closure, leaving torus feasibility (|z|=|A^* z|=|B^* z|=1) open without classification. `IsUnbiasedQuadMatrix`, `mub_diag_orthogonality`, `diag_sq_eq_five_of_quad_matrix`, `cubic_trace_gap_identity`. [OneRayQuadBridge.lean](../../../../../fm/lean/Math/MUB/OneRayQuadBridge.lean)

**Evidence** [proof.md](../../research/quantitative-gap/proof.md) · [README.md](../../research/quantitative-gap/README.md) · [QuantGapTriples.lean](../../../../../fm/lean/Math/MUB/QuantGapTriples.lean) · [mub_gap_identities.rs](../../implementation/code/rust/mub_gap_identities.rs) · [slice_C_stall.md](../../research/quantitative-gap/slice_C_stall.md) · [one_ray_quad_report.md](../../research/quantitative-gap/one_ray_quad_report.md) · [OneRayQuadBridge.lean](../../../../../fm/lean/Math/MUB/OneRayQuadBridge.lean) · [fugu_q6_symmetry_2026_12_09.md](../../notes/fugu_q6_symmetry_2026_12_09.md)

## Q6-BOUND

Prove a strict uniform rational deviation bound using exact triples and a positive-polynomial height estimate

**Status** `PROVED_WITH_IMPORTED_RESULTS`.

**Holds On (Terms)** Ordered orthonormal bases of complex dimension six only. · eta = 10^(-6379*9^156). One of 126 retained probabilities in fact has deviation >2 eta.

**Dependencies** All listed terms. [Q6-REDUCE](#q6-reduce), [Q6-TRIPLES](#q6-triples), [Q6-HEIGHT](#q6-height)

For actual complex bases the remaining Lean input on this route is ExactTripleClockTerms. Its two fields supply exact-triple clock symmetry and Sun’s single-ray obstruction. The residual identity, height bound and original-order index argument are proved.

For four physical bases, the assembled proof applies the real residual identity and height bound, obtains a retained entry with deviation above twice q6Eta, and returns original indices with deviation above q6Eta. `q6_slack_ineq`, `exists_gt_two_eta_of_min_bound`, `q6_global_gap_witness_of_clock`. [QuantGapWitness.lean](../../../../../fm/lean/Math/MUB/QuantGapWitness.lean)

Lean proves the final implication for 126 rational readings with zero Gram defect and a supplied residual lower bound. `exists_dev_gt_two_eta`, `conditional_gap`. [ConditionalGap.lean](../../../../../fm/lean/Math/MUB/ConditionalGap.lean)

**Evidence** [proof.md](../../research/quantitative-gap/proof.md) · [README.md](../../research/quantitative-gap/README.md) · [QuantGapWitness.lean](../../../../../fm/lean/Math/MUB/QuantGapWitness.lean) · [ConditionalGap.lean](../../../../../fm/lean/Math/MUB/ConditionalGap.lean) · [ConditionalGap.lean](../../implementation/lean4/ConditionalGap.lean) · [slice_C_stall.md](../../research/quantitative-gap/slice_C_stall.md)

## Q6-WITNESS

Return a violating tuple in the original measurement ordering

**Status** `PROVED_WITH_IMPORTED_RESULTS`.

**Holds On (Terms)** Exact input or convergent certified rational enclosures of its entries. · Evaluate at most 126 probabilities and return an interval strictly outside the eta strip.

**Dependencies** All listed terms. [Q6-BOUND](#q6-bound)

Given a retained deviation above twice q6Eta, sound enclosures of width at most q6Eta/2 suffice for the finite selector to return a violating index. Shared heightTerms helpers feed both ExactTripleClockTerms (via q6_global_gap_witness_of_clock and Q6WitnessTerms via q6_global_gap_witness) and quadratic-matrix bridges without duplicating witness assembly. `selectWitnessIndex`, `selectWitnessIndex_some`, `selectWitnessIndex_sound`, `exists_gt_two_eta_of_heightTerms`, `q6_global_gap_witness_of_heightTerms`, `Q6WitnessTerms`, `q6_global_gap_witness`, `q6_global_gap_witness_of_clock`. [QuantGapWitness.lean](../../../../../fm/lean/Math/MUB/QuantGapWitness.lean)

Lean establishes the exact equivalence between IsUnbiasedQuadMatrix ![1,A,B] X and a common unbiased unit vector, and composes ¬∃X IsUnbiasedQuadMatrix directly through QuantGapHeightProof and finite selectWitnessIndex to GlobalGapWitness q6Eta without an ExactTripleClockTerms hypothesis. `IsUnbiasedQuadMatrix`, `isUnbiasedQuadMatrix_iff_common_ray`, `q6ResidualPoly_pos_of_no_quad_matrix`, `exists_gt_two_eta_of_no_quad_matrix`, `q6_global_gap_witness_of_no_quad_matrix`, `q6_select_witness_of_no_quad_matrix`. [OneRayQuadBridge.lean](../../../../../fm/lean/Math/MUB/OneRayQuadBridge.lean)

**Evidence** [proof.md](../../research/quantitative-gap/proof.md) · [README.md](../../research/quantitative-gap/README.md) · [QuantGapWitness.lean](../../../../../fm/lean/Math/MUB/QuantGapWitness.lean) · [QuantGapHeightProof.lean](../../../../../fm/lean/Math/MUB/QuantGapHeightProof.lean) · [one_ray_quad_report.md](../../research/quantitative-gap/one_ray_quad_report.md) · [OneRayQuadBridge.lean](../../../../../fm/lean/Math/MUB/OneRayQuadBridge.lean)

## LIT-YEAR-2025-12-08

Trailing-year literature on MUB(6) and the closely related mathematics, 2025-12-08 through 2026-12-08

**Status** `RECORDED`.

**Holds On (Terms)** Search window 2025-12-08 through 2026-12-08, wider than the October–December 2026 radar. · Each kept hit is a legally copyable file under docs or a citation with a stated no-copy reason. · A published claim that N(6)=3, including OpenAI and Jaswal, stays a citation on this node.

**Dependencies** All listed terms. [REFAC-03](#refac-03)

RECORDED citation inventory. GOAL-N6-EQ-3 stays TARGET. GOAL-GLOBAL-GAP-LOCAL and Q6-SYMMETRY stay OPEN. Q6-TRIPLES and FOURIER-TRIPLE-CLASS stay IMPORTED. GOAL-GLOBAL-GAP, Q6-BOUND, and Q6-WITNESS stay PROVED_WITH_IMPORTED_RESULTS.

**Evidence** [literature_year_2025-12-08_to_2026-12-08.md](../../notes/literature_year_2025-12-08_to_2026-12-08.md) · [External receipt 1](https://arxiv.org/abs/2611.06917) · [External receipt 2](https://arxiv.org/abs/2608.18053) · [External receipt 3](https://arxiv.org/abs/2611.19809) · [External receipt 4](https://arxiv.org/abs/2611.21188) · [External receipt 5](https://arxiv.org/abs/2610.12180) · [External receipt 6](https://arxiv.org/abs/2609.40311) · [External receipt 7](https://arxiv.org/abs/2610.33207) · [External receipt 8](https://arxiv.org/abs/2607.10615) · [External receipt 9](https://arxiv.org/abs/2606.13903) · [External receipt 10](https://arxiv.org/abs/2604.02234) · [External receipt 11](https://arxiv.org/abs/2607.11800) · [External receipt 12](https://arxiv.org/abs/2610.17170) · [External receipt 13](https://doi.org/10.83295/dgrj-mhcp) · [External receipt 14](https://doi.org/10.5281/zenodo.23991330) · [External receipt 15](https://doi.org/10.5281/zenodo.23991124) · [External receipt 16](https://doi.org/10.5281/zenodo.23051061) · [External receipt 17](https://doi.org/10.5281/zenodo.23255857) · [External receipt 18](https://doi.org/10.5281/zenodo.23255816) · [External receipt 19](https://doi.org/10.1007/s10801-026-01506-x) · [External receipt 20](https://doi.org/10.5281/zenodo.23111923) · [External receipt 21](https://doi.org/10.5281/zenodo.20670933) · [External receipt 22](https://doi.org/10.2478/qic-2026-0010) · [External receipt 23](https://doi.org/10.83295/ud98-8xkf) · [External receipt 24](https://doi.org/10.5281/zenodo.24296806) · [External receipt 25](https://doi.org/10.5281/zenodo.24803794) · [External receipt 26](https://doi.org/10.2478/qic-2026-0001) · [External receipt 27](https://doi.org/10.22331/q-2026-04-01-2051) · [External receipt 28](https://doi.org/10.5281/zenodo.24659615) · [External receipt 29](https://doi.org/10.5281/zenodo.24771471) · [External receipt 30](https://doi.org/10.54097/q1zz1g24)

## LIB-OMEGA-2026-12-08

Local omega_library pgvector search for the dimension-six quartet question

**Status** `RECORDED`.

**Holds On (Terms)** Fused lexical and semantic search on omega_codex.omega_library.embedding_hnsw returned twelve spans. · The nearest neighbors are OpenAI maximum-number cards and Jaswal triplet cards. Both state a maximum of three. · Those cards are citations. The search result is nonempty.

**Dependencies** All listed terms. [REFAC-03](#refac-03)

RECORDED library citation. The OpenAI bound stays imported on the existing graph. The Jaswal route stays deferred. The quant-ph/0406175 span and the SIC/MUB dimension-six span are adjacent constructions.

**Evidence** [omega_library_mub6_2026_12_08.md](../../notes/omega_library_mub6_2026_12_08.md)

## GOAL-GLOBAL-GAP-LOCAL

Unconditional (zero-import) quantitative discrepancy witness for any four bases in C^6

**Status** `OPEN`.

**Holds On (Terms)** Certify an explicit rational δ > 0 uniform over all ordered quadruples in U(6)^4 without imported triple classification or symmetry coverage. · Return original indices r < s and i, j with | |<b_{r,i}, b_{s,j}>|^2 - 1/6 | > δ.

**Paper claims** `MUB-03`, `MUB-04`, `MUB-29`.

**Dependencies** Any one complete route. [Q6-WITNESS-LOCAL](#q6-witness-local), [ROUTE-QUANTITATIVE-LANDING](#route-quantitative-landing), [ROUTE-POLYNOMIAL-GAP](#route-polynomial-gap)

Separates the zero-import quantitative routes from Q6-WITNESS (which consumes imported ExactTripleClockTerms).

Lean defines GlobalGapWitness, derives ¬ Attainable 4, and reduces both open independent quantitative routes. `GlobalGapWitness`, `no_four_mub_of_globalGapWitness`, `globalGapWitness_of_quantitativeLanding`, `globalGapWitness_of_polynomialGap`. [GlobalGapWitness.lean](../../../../../fm/lean/Math/MUB/GlobalGapWitness.lean)

**Evidence** [what_remains.md](../../notes/what_remains.md) · [GlobalGapWitness.lean](../../../../../fm/lean/Math/MUB/GlobalGapWitness.lean) · [QuantGapWitness.lean](../../../../../fm/lean/Math/MUB/QuantGapWitness.lean) · [OneRayQuadBridge.lean](../../../../../fm/lean/Math/MUB/OneRayQuadBridge.lean)

## Q6-WITNESS-LOCAL

Zero-import assembly from exact q6ResidualPoly positivity to GlobalGapWitness q6Eta

**Status** `OPEN`.

**Holds On (Terms)** Strict positivity of q6ResidualPoly everywhere on Cube156 derived without imported literature results. · Certified input interval enclosures of width at most q6Eta/2 for finite original-order selection.

**Paper claims** `MUB-03`, `MUB-04`.

**Dependencies** All listed terms. [Q6-REDUCE](#q6-reduce), [Q6-HEIGHT](#q6-height), [Q6-EXACT-POSITIVITY](#q6-exact-positivity)

Lean derives GlobalGapWitness q6Eta and original-order index selection from any zero-import positivity proof on Cube156. `exists_gt_two_eta_of_heightTerms`, `q6_global_gap_witness_of_heightTerms`, `selectWitnessIndex_some`, `selectWitnessIndex_sound`. [QuantGapWitness.lean](../../../../../fm/lean/Math/MUB/QuantGapWitness.lean)

**Evidence** [proof.md](../../research/quantitative-gap/proof.md) · [QuantGapWitness.lean](../../../../../fm/lean/Math/MUB/QuantGapWitness.lean) · [QuantGapHeightProof.lean](../../../../../fm/lean/Math/MUB/QuantGapHeightProof.lean) · [OneRayQuadBridge.lean](../../../../../fm/lean/Math/MUB/OneRayQuadBridge.lean)

## Q6-EXACT-POSITIVITY

Zero-import strict positivity of q6ResidualPoly on Cube156 (no common unbiased ray)

**Status** `OPEN_GATE`.

**Holds On (Terms)** Every exact complex MUB(6) triple (I_6, A, B) admits no unit vector unbiased to all three bases.

**Paper claims** `MUB-03`, `MUB-04`.

**Dependencies** Any one complete route. [Q6-CLOCK-POSITIVITY](#q6-clock-positivity), [Q6-ONE-RAY-TORUS](#q6-one-ray-torus), [Q6-STRATA-ONE-RAY](#q6-strata-one-ray)

**Evidence** [proof.md](../../research/quantitative-gap/proof.md) · [QuantGapTriples.lean](../../../../../fm/lean/Math/MUB/QuantGapTriples.lean) · [OneRayQuadBridge.lean](../../../../../fm/lean/Math/MUB/OneRayQuadBridge.lean)

## Q6-CLOCK-POSITIVITY

Positivity via zero-import clock symmetry and mechanized Sun Theorem 8.2

**Status** `OPEN`.

**Holds On (Terms)** OrderThreeTripleSymmetry combined with mechanized SunTheorem82Terms via fourier_three_point_inversion.

**Paper claims** `MUB-03`.

**Dependencies** All listed terms. [Q6-SYMMETRY](#q6-symmetry), [Q6-SUN-THEOREM-8-2](#q6-sun-theorem-8-2)

Lean connects OrderThreeTripleSymmetry and SunTheorem82Terms to strict positivity of q6ResidualPoly on Cube156. `residualF_pos_of_order_three_symmetry`, `clock_bridge_no_unbiased_vector`. [QuantGapTriples.lean](../../../../../fm/lean/Math/MUB/QuantGapTriples.lean)

**Evidence** [proof.md](../../research/quantitative-gap/proof.md) · [QuantGapTriples.lean](../../../../../fm/lean/Math/MUB/QuantGapTriples.lean)

## Q6-BSM6-LEMMA

Balanced simultaneous monomialization (BSM_6) for exact MUB(6) triples

**Status** `OPEN`.

**Holds On (Terms)** Any exact complex MUB(6) triple without assuming computer classification, Sun Theorem 8.2, or N(6) <= 5. · Existence of an anchor basis and balanced cube-root coloring diag(1,1,w,w,w^2,w^2) making both relative transitions monomial.

**Paper claims** `MUB-03`.

**Dependencies** All listed terms. [BARRIER-C0-C1-PROJECTION](#barrier-c0-c1-projection)

Recorded in fugu_q6_symmetry_2026_12_09.md as the exact unresolved lemma cited for Q6-SYMMETRY.

**Evidence** [fugu_q6_symmetry_2026_12_09.md](../../notes/fugu_q6_symmetry_2026_12_09.md) · [gate1b_char0_replay.py](../../research/quantitative-gap/gate1b_char0_replay.py) · [QuantGapTriples.lean](../../../../../fm/lean/Math/MUB/QuantGapTriples.lean)

## Q6-SUN-THEOREM-8-2

Mechanize Sun Theorem 8.2 single-ray obstruction on clock-invariant MUB(6) triples

**Status** `OPEN`.

**Holds On (Terms)** Standard 6D complex Hilbert space; pair (I_6, K_xi) and clockDiagT-invariant third basis V. · No reliance on external arXiv citations: formalize Theorem 6.1 completion E_eta(g), Lemma 8.1 qutrit marginal reduction, and Corollary 7.4 obstruction.

**Paper claims** `MUB-03`.

**Dependencies** All listed terms. [Q6-REDUCE](#q6-reduce)

Lean defines sunK and types SunTheorem82Terms as an explicit open theorem target. `sunK`, `SunTheorem82Terms`. [QuantGapTriples.lean](../../../../../fm/lean/Math/MUB/QuantGapTriples.lean)

**Evidence** [sun_2610.12180v1.pdf](../../literature/sun_2610.12180v1.pdf) · [QuantGapTriples.lean](../../../../../fm/lean/Math/MUB/QuantGapTriples.lean)

## Q6-ONE-RAY-TORUS

Direct coupled-torus obstruction excluding IsUnbiasedQuadMatrix ![1, A, B] X

**Status** `OPEN`.

**Holds On (Terms)** Full MASA projector algebra plus Bargmann 3-cycle data over arbitrary exact complex Hadamard triples (I_6, A, B). · Certify coupled torus infeasibility (z in T^6 with |A^* z| = |B^* z| = 1) directly, bypassing Q6-SYMMETRY and Sun Theorem 8.2.

**Paper claims** `MUB-03`.

**Dependencies** All listed terms. [Q6-REDUCE](#q6-reduce), [BARRIER-C0-C1-PROJECTION](#barrier-c0-c1-projection)

Lean connects ¬∃X IsUnbiasedQuadMatrix directly through QuantGapHeightProof and selectWitnessIndex to GlobalGapWitness q6Eta. `isUnbiasedQuadMatrix_iff_common_ray`, `q6ResidualPoly_pos_of_no_quad_matrix`, `exists_gt_two_eta_of_no_quad_matrix`, `q6_global_gap_witness_of_no_quad_matrix`, `q6_select_witness_of_no_quad_matrix`. [OneRayQuadBridge.lean](../../../../../fm/lean/Math/MUB/OneRayQuadBridge.lean)

**Evidence** [one_ray_quad_report.md](../../research/quantitative-gap/one_ray_quad_report.md) · [gate1b_char0_replay.py](../../research/quantitative-gap/gate1b_char0_replay.py) · [OneRayQuadBridge.lean](../../../../../fm/lean/Math/MUB/OneRayQuadBridge.lean)

## BARRIER-C0-C1-PROJECTION

Refuted shortcuts: C^0/C^1 subspace projections, C2 row quotients on F_6, k=1/k=2 Welch confusion, and d=4,5 positive controls

**Status** `VERIFIED`.

**Holds On (Terms)** Orthogonal 5D subspaces D_0, D_1, D_2 in (6vv^* - I_6)^perp satisfy all C^0/C^1 projection and cubic trace identities identically. · Char-0 symbolic d=4,5 MUB triples satisfy identical local and dimension-blind moment constraints.

**Paper claims** `MUB-06`, `MUB-08`.

**Dependencies** All listed terms. [Q6-REDUCE](#q6-reduce)

Blocks repeating C^0/C^1 projection-only arguments, C2 row-quotient dichotomies, or naive frame-potential arguments on C^6.

**Evidence** [one_ray_quad_report.md](../../research/quantitative-gap/one_ray_quad_report.md) · [slice_C_stall.md](../../research/quantitative-gap/slice_C_stall.md) · [gate1b_char0_replay.py](../../research/quantitative-gap/gate1b_char0_replay.py) · [OneRayQuadBridge.lean](../../../../../fm/lean/Math/MUB/OneRayQuadBridge.lean)

## Q6-STRATA-ONE-RAY

Strata-wise single-ray positivity via local triple classification, isolated T_0 wall, and Szollosi T_1 floor

**Status** `OPEN`.

**Holds On (Terms)** Combine local CWT chart reconstruction (NEXT-CT-3) with Lean-verified m(T) > 1/6 floors on the isolated triple and Szollosi family.

**Paper claims** `MUB-01`, `MUB-02`, `MUB-03`, `MUB-04`, `MUB-16`.

**Dependencies** All listed terms. [NEXT-CT-3](#next-ct-3), [DAG-02](#dag-02), [DAG-03](#dag-03), [DAG-04](#dag-04)

**Evidence** [proof.md](../../research/quantitative-gap/proof.md) · [what_remains.md](../../notes/what_remains.md)

## BARRIER-SOS-DEGREE-4

Degree-4 vector-coordinate SoS cannot detect any MUB upper bound (Sarkar arXiv:2606.13903)

**Status** `RECORDED`.

**Holds On (Terms)** Independent Haar-random orthonormal bases supply a valid degree-4 vector-coordinate pseudoexpectation for every dimension d and count m.

**Dependencies** All listed terms. [LIT-YEAR-2025-12-08](#lit-year-2025-12-08)

Forces ROUTE-POLYNOMIAL-GAP SoS/Positivstellensatz formulations to use degree >= 6, projector-space coordinates, or exact symmetry reductions.

**Evidence** [arxiv-2606.13903.pdf](../../literature/arxiv-2606.13903.pdf) · [literature_year_2025-12-08_to_2026-12-08.md](../../notes/literature_year_2025-12-08_to_2026-12-08.md)

## POLY-POSITIVSTELLENSATZ-HIGHER

Degree >= 6 or projector-space exact rational Positivstellensatz refutation for δ in (0, 1/18)

**Status** `OPEN`.

**Holds On (Terms)** Gauge U_0 = I, closed unitary equations U_k^* U_k = I (k=1..3), and closed δ-band inequalities below 1/18. · Zero-float exact rational Schmüdgen/Putinar identity replayed and checked in Rust/Lean.

**Paper claims** `MUB-04`, `MUB-30`.

**Dependencies** All listed terms. [BARRIER-SOS-DEGREE-4](#barrier-sos-degree-4), [BENCH-DIRECT-PRODUCT](#bench-direct-product), [COUNTER-APPROX-TRIPLE-FLOOR](#counter-approx-triple-floor)

**Evidence** [what_remains.md](../../notes/what_remains.md) · [GlobalGapWitness.lean](../../../../../fm/lean/Math/MUB/GlobalGapWitness.lean)

## POLY-EXACT-CAD-OR-BB

Exact rational branch-and-bound, interval Newton, or CAD infeasibility over U(6)^3 at rational δ < 1/18

**Status** `OPEN`.

**Holds On (Terms)** Exact rational enclosure arithmetic across every cell covering U(6)^3 with mandatory mutated-leaf negative controls.

**Paper claims** `MUB-04`, `MUB-30`.

**Dependencies** All listed terms. [BENCH-DIRECT-PRODUCT](#bench-direct-product), [COUNTER-APPROX-TRIPLE-FLOOR](#counter-approx-triple-floor), [DAG-08](#dag-08)

**Evidence** [what_remains.md](../../notes/what_remains.md) · [GlobalGapWitness.lean](../../../../../fm/lean/Math/MUB/GlobalGapWitness.lean)

## QLAND-DELTABAND-COVERS

Lean-reflected DeltaBandCoverCert local exclusions across all 725 Fourier-Dita tiles and supplementary charts

**Status** `OPEN`.

**Holds On (Terms)** Uniform tolerance 0 < δ < 1/6 with certified margins γH >= 13δ, γOrth >= 6δ, and γCross >= 13δ (or sharpened δ <= 1/8 bounds).

**Paper claims** `MUB-28`, `MUB-29`.

**Dependencies** All listed terms. [W-01](#w-01), [FOURIER-RAY-COVER](#fourier-ray-cover), [FOURIER-INDEX-GAP](#fourier-index-gap), [NEXT-W-1](#next-w-1)

Lean certifies corner-box δ-band exclusion and lifts general DeltaBandCoverCert covers into original-index witnesses. `DeltaBandCoverCert`, `local_exclusion_of_deltaBandCoverCert`, `indexed_witness_of_deltaBandCoverCert`, `slice_collar_excludes_corner_box_delta`. [DeltaBandTransfer.lean](../../../../../fm/lean/Math/MUB/DeltaBandTransfer.lean)

**Evidence** [DeltaBandTransfer.lean](../../../../../fm/lean/Math/MUB/DeltaBandTransfer.lean) · [ReflectedSlices.lean](../../../../../fm/lean/Math/MUB/ReflectedSlices.lean) · [what_remains.md](../../notes/what_remains.md)

## QLAND-APPROX-LANDING

Ambient quantitative landing of any δ-approximate quadruple into DeltaBandCoverCert regions

**Status** `OPEN`.

**Holds On (Terms)** For any ordered quadruple in U(6)^4 with all 216 discrepancies <= δ, exhibit an ambient unitary U and pair r < s entering a covered region.

**Paper claims** `MUB-03`, `MUB-29`.

**Dependencies** All listed terms. [COUNTER-APPROX-TRIPLE-FLOOR](#counter-approx-triple-floor), [NEXT-RAY-COVER](#next-ray-cover)

Lean converts a certified quantitative landing map plus DeltaBandCoverCert exclusion into GlobalGapWitness δ. `globalGapWitness_of_deltaBandLanding`. [DeltaBandTransfer.lean](../../../../../fm/lean/Math/MUB/DeltaBandTransfer.lean)

**Evidence** [GlobalGapWitness.lean](../../../../../fm/lean/Math/MUB/GlobalGapWitness.lean) · [DeltaBandTransfer.lean](../../../../../fm/lean/Math/MUB/DeltaBandTransfer.lean) · [what_remains.md](../../notes/what_remains.md)

## MMVW-CONJ2-LOCAL

Mechanize Matolcsi-Matszangosz-Varga-Weiner Conjecture 2 and Proposition 4.2 moduli reduction

**Status** `OPEN`.

**Holds On (Terms)** Zero-import derivation that all transition matrices in any exact MUB(6) triple obey the balanced degree-1/degree-3 vanishing identity. · Eliminates Tao S_6 via tao_normSq_eq_nine and restricts triples to Fourier, Szollosi, or isolated strata.

**Paper claims** `MUB-05`, `MUB-06`, `MUB-22`.

**Dependencies** All listed terms. [DAG-05](#dag-05), [DAG-06](#dag-06)

Lean verifies Tao S_6 obstruction (taoNormSq = 9 != 0) and odd cubic exponent parity on recorded tables. `gamma1`, `taoNormSq`, `tao_normSq_eq_nine`, `tao_normSq_nonzero`. [Conjecture2GeneralMechanization.lean](../../../../../fm/lean/Math/MUB/Conjecture2GeneralMechanization.lean)

Lean defines the 50-variable Hadamard variety and conditional Conjecture 2 moduli bridge. `Coordinate50`, `HadamardVariety50`, `target_g1_orbit_exhaustiveness_theorem`. [TargetG1OrbitExhaustiveness.lean](../../../../../fm/lean/Math/MUB/TargetG1OrbitExhaustiveness.lean)

Exact cyclotomic Rust checker evaluates Conjecture 2 monomial sums over Q(zeta_24). `evaluate_g_h`, `verify_mub_triple_conjecture2`. [mub6_matolcsi_weiner_conj2.rs](../../../../../code/rust/math/mub/src/mub6_matolcsi_weiner_conj2.rs)

**Evidence** [Conjecture2GeneralMechanization.lean](../../../../../fm/lean/Math/MUB/Conjecture2GeneralMechanization.lean) · [TargetG1OrbitExhaustiveness.lean](../../../../../fm/lean/Math/MUB/TargetG1OrbitExhaustiveness.lean) · [mub6_matolcsi_weiner_conj2.rs](../../../../../code/rust/math/mub/src/mub6_matolcsi_weiner_conj2.rs)

## MMVW-CONJ3-SZOLLOSI

Zero-float exact-rational nonextension certificate across the closed Szollosi two-circulant family

**Status** `OPEN`.

**Holds On (Terms)** Entire closed two-parameter Szollosi family including boundary and degenerate loci under exact rational interval enclosures.

**Paper claims** `MUB-02`, `MUB-05`, `MUB-25`.

**Dependencies** All listed terms. [DAG-04](#dag-04), [W-01](#w-01), [DAG-08](#dag-08)

**Evidence** [no-szollosi-quadruplet-zenodo-23051062.pdf](../../literature/no-szollosi-quadruplet-zenodo-23051062.pdf) · [n6_cover.rs](../../../../../code/rust/math/mub/src/n6_cover.rs)

## GOAL-MMVW-CHAIN

Complete zero-import MMVW route excluding four MUBs in C^6

**Status** `OPEN`.

**Holds On (Terms)** Zero-import Conjecture 2 classification combined with certified Fourier and Szollosi quartet nonextension.

**Paper claims** `MUB-03`, `MUB-05`, `MUB-06`.

**Dependencies** All listed terms. [MMVW-CONJ2-LOCAL](#mmvw-conj2-local), [MMVW-CONJ3-SZOLLOSI](#mmvw-conj3-szollosi), [FOURIER-TRANSPORT](#fourier-transport), [FOURIER-INDEX-GAP](#fourier-index-gap), [DAG-03](#dag-03)

**Evidence** [Conjecture2GeneralMechanization.lean](../../../../../fm/lean/Math/MUB/Conjecture2GeneralMechanization.lean) · [TargetG1OrbitExhaustiveness.lean](../../../../../fm/lean/Math/MUB/TargetG1OrbitExhaustiveness.lean) · [no-szollosi-quadruplet-zenodo-23051062.pdf](../../literature/no-szollosi-quadruplet-zenodo-23051062.pdf)

## J-CLOCK-ANALYTIC

Formalize Jaswal Theorem 1.3 analytic clock characterization of MUB(6) triplets

**Status** `DEFERRED`.

**Holds On (Terms)** Pure-math equivalence between Zauner-construction membership and existence of a ray-fixing order-three clock symmetry.

**Paper claims** `MUB-03`.

**Dependencies** All listed terms. [DAG-06](#dag-06)

**Evidence** [jaswal-triplets-zenodo-23991331.pdf](../../literature/jaswal-triplets-zenodo-23991331.pdf)

## OAI-EXACT-SEED-COVER

Zero-float exact-rational finite cover of the full order-six Hadamard quotient

**Status** `OPEN`.

**Holds On (Terms)** Explicit rational phase-coordinate balls covering all complex Hadamard matrices of order 6 up to equivalence, replacing binary64/compiler assumptions.

**Paper claims** `MUB-03`, `MUB-25`.

**Dependencies** All listed terms. [W-01](#w-01), [DAG-08](#dag-08)

**Evidence** [openai-maximum-number-mub-dimension-six.pdf](../../literature/openai-maximum-number-mub-dimension-six.pdf) · [jaswal-excluding-four-zenodo-23533384.pdf](../../literature/jaswal-excluding-four-zenodo-23533384.pdf)

## OAI-EXACT-QUARTET-EXCLUSION

Zero-float exact-rational quartet exclusion across every covered Hadamard ball

**Status** `OPEN`.

**Holds On (Terms)** Every ball in OAI-EXACT-SEED-COVER certifies that common unbiased vectors contain no mutually unbiased completing pair, with mutated-leaf negative controls.

**Paper claims** `MUB-03`, `MUB-26`, `MUB-27`, `MUB-28`.

**Dependencies** All listed terms. [OAI-EXACT-SEED-COVER](#oai-exact-seed-cover), [RAY-SEED-GAP](#ray-seed-gap), [RAY-FOURIER](#ray-fourier), [RAY-TILES](#ray-tiles), [RAY-REFINED-MIN](#ray-refined-min)

**Evidence** [openai-maximum-number-mub-dimension-six.pdf](../../literature/openai-maximum-number-mub-dimension-six.pdf) · [jaswal-excluding-four-zenodo-23533384.pdf](../../literature/jaswal-excluding-four-zenodo-23533384.pdf)

## GOAL-OAI-DIRECT-CHAIN

Complete zero-float, zero-import direct quartet exclusion over H_6

**Status** `OPEN`.

**Holds On (Terms)** Combines OAI-EXACT-SEED-COVER and OAI-EXACT-QUARTET-EXCLUSION without triple strata classification or binary64 hardware assumptions.

**Paper claims** `MUB-03`, `MUB-25`.

**Dependencies** All listed terms. [OAI-EXACT-SEED-COVER](#oai-exact-seed-cover), [OAI-EXACT-QUARTET-EXCLUSION](#oai-exact-quartet-exclusion)

**Evidence** [openai-maximum-number-mub-dimension-six.pdf](../../literature/openai-maximum-number-mub-dimension-six.pdf) · [jaswal-excluding-four-zenodo-23533384.pdf](../../literature/jaswal-excluding-four-zenodo-23533384.pdf)

## Six zero-import routes to N(6) = 3

Target [GOAL-N6-EQ-3](#goal-n6-eq-3) via [GOAL-EXH](#goal-exh). Zero IMPORTED, IMPORTED_AND_LOCAL, PROVED_WITH_IMPORTED_RESULTS, or CONDITIONAL ancestors permitted inside GOAL-N6-EQ-3 or GOAL-GLOBAL-GAP-LOCAL cones.

`quantitative_global_gap`: [GOAL-GLOBAL-GAP-LOCAL](#goal-global-gap-local) ([Q6-WITNESS-LOCAL](#q6-witness-local), [ROUTE-QUANTITATIVE-LANDING](#route-quantitative-landing), [ROUTE-POLYNOMIAL-GAP](#route-polynomial-gap)) · `local_fourier_landing`: [GOAL-LOCAL-FOURIER](#goal-local-fourier) · `cwt_topology_and_cover`: [GOAL-CT-CHAIN](#goal-ct-chain) · `mmvw_conjecture2_and_szollosi`: [GOAL-MMVW-CHAIN](#goal-mmvw-chain) · `direct_h6_zero_float_cover`: [GOAL-OAI-DIRECT-CHAIN](#goal-oai-direct-chain) · `jaswal_backup`: [GOAL-J-CHAIN](#goal-j-chain)

## Superseded edition

[mub_derivations_dag.json](mub_derivations_dag.json) (schema 1.0.0, baseline `436db19bbf`) asked: Establish N(6) = 3 (equivalently N(6) < 4 given certified N(6) >= 3) and extract atlas/papers/006_quantum_mechanics_and_gravity/006_mub as a standalone Apache-2.0 / CC BY 4.0 dual-language (Rust + Python + Lean 4) repository.

AuthorityEffect is None. The program is `atlas/papers/006_quantum_mechanics_and_gravity/006_mub`. Merged pull requests: 848, 881, 892, 900, 901, 903, 943, 945.

**Related records** [2_dag.json](../../../../../atlas/papers/006_quantum_mechanics_and_gravity/006_mub/classification/2_dag.json) · [mub6_roadmap.md](../../notes/research/mub6_roadmap.md) · [dag_nodes.tsv](dag_nodes.tsv).

Every node of the earlier edition keeps its ID in nodes, and the current entries govern. Status and dependency changes are listed below. The earlier titles, terms and evidence paths are kept verbatim in nodes here. Those evidence paths use retired prefixes (fm/lean/MUB/ and code/rust/math/mub/<file>.rs). They are history, not checked evidence.

The schema 1.0.0 node text follows. Current entries above govern. Evidence paths are the earlier strings and include retired prefixes.

| Node | Earlier status | Current status | Earlier dependencies | Current dependencies |
| --- | --- | --- | --- | --- |
| [DAG-04](#dag-04) | same | same | DAG-01 | none |
| [DAG-07](#dag-07) | `CERTIFIED` | `IMPORTED_AND_LOCAL` | none | DAG-01 |
| [CT-01](#ct-01) | `CERTIFIED` | `INDEX_REPLAYED` | DAG-05 | none |
| [NEXT-CT-2](#next-ct-2) | same | same | NEXT-CT-1 | NEXT-CT-1, DAG-08 |
| [J-01](#j-01) | `CERTIFIED` | `INDEX_REPLAYED` | DAG-06 | none |
| [OPT-J-1](#opt-j-1) | same | same | J-01 | J-01, J-CLOCK-ANALYTIC, DAG-06 |
| [W-01](#w-01) | same | same | DAG-05 | none |
| [NEXT-W-1](#next-w-1) | same | same | W-01 | FOURIER-INDEX-GAP, FOURIER-TRANSPORT |
| [RAY-TILES](#ray-tiles) | same | same | none | RAY-PROJECTION-D |
| [NEXT-RAY-COVER](#next-ray-cover) | same | same | RAY-SEEDS, RAY-FOURIER, RAY-TILES | none |
| [GOAL-EXH](#goal-exh) | same | same | NEXT-CT-3, NEXT-W-1, OPT-J-1, NEXT-RAY-COVER | GOAL-GLOBAL-GAP-LOCAL, GOAL-LOCAL-FOURIER, GOAL-CT-CHAIN, GOAL-MMVW-CHAIN, GOAL-OAI-DIRECT-CHAIN, GOAL-J-CHAIN |
| [D10-01](#d10-01) | `CERTIFIED` | `SCOPED` | none | DAG-03 |

### Earlier DAG-01

Constructive complex MUB triplets in dimension six (N(6) >= 3)

**Status** `CERTIFIED`. **Kind** `theorem`.

**Holds On (Terms)** Standard complex inner product on C^6 · Exact cyclotomic ring Z[zeta_6] for F_2 x F_3 / Tao triple T_0 and unit-modulus circulant phases for Szollosi family

**Paper claims** `MUB-01`, `MUB-19`, `MUB-23`.

**Evidence** `fm/lean/MUB/OpenAIFiniteBridge.lean` · `fm/lean/MUB/TensorComposition.lean` · `fm/lean/MUB/TwoCirculant.lean` · `code/rust/math/mub/openai_bridge.rs` · `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/implementation/code/python/mub_invariant_systems.py`

### Earlier DAG-02

Agreement margin exclusion bridge (m(T) > 1/6 excludes a fourth unbiased basis)

**Status** `CERTIFIED`. **Kind** `theorem`.

**Holds On (Terms)** Three orthonormal bases of C^6 · Fourth unit vector v unbiased to all 18 basis rays satisfies p_{Bj}(v) = 1/6 and C_T(v) = 1/6

**Paper claims** `MUB-04`.

**Evidence** `fm/lean/MUB/AgreementMargin.lean` · `code/rust/math/mub/agreement.rs`

### Earlier DAG-03

Isolated Tao triple wall m(T_0) = (24 - sqrt(6))/120 > 1/6, 72 attaining rays, and 177-box first-quadrant cover

**Status** `CERTIFIED`. **Kind** `theorem`.

**Holds On (Terms)** Tao isolated triple T_0 over Z[zeta_6] · 441x441 Gram ratio bounds checked in zero-float Rust and conditional core-only Lean bridges

**Paper claims** `MUB-01`, `MUB-08`.

**Dependencies** All listed terms. [DAG-01](#dag-01)

**Evidence** `fm/lean/MUB/IsolatedWall.lean` · `fm/lean/MUB/IsolatedLocus.lean` · `code/rust/math/mub/isolated_wall.rs` · `code/rust/math/mub/published_ratios.rs` · `code/rust/math/mub/isolated_locus.rs`

### Earlier DAG-04

Szollosi center T_1 Bareiss Gram proof and continuous family floor m(T) >= E_- > 6671528671451 / 39062500000000 > 1/6

**Status** `CERTIFIED`. **Kind** `certificate`.

**Holds On (Terms)** Two-parameter Szollosi family on the closed fundamental sector · Hydrated T1-center-proof.zip and family-minimum.zip replayed in zero-float Rust

**Paper claims** `MUB-02`, `MUB-16`.

**Dependencies** All listed terms. [DAG-01](#dag-01)

**Evidence** `fm/lean/MUB/CenterLocus.lean` · `fm/lean/MUB/CenterGramBridge.lean` · `code/rust/math/mub/t1_center_gram.rs` · `code/rust/math/mub/family_bounds.rs` · `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/manuscripts/one-equator-three-axes/evidence/center-integer.json`

### Earlier DAG-05

800-corner invariant separation of F_6 and S_6 plus 225 cross-ratio mod-24 phase-invariant spectra

**Status** `CERTIFIED`. **Kind** `theorem`.

**Holds On (Terms)** Unnormalized order-six complex Hadamard representatives over Z[zeta_6] / Z[zeta_24] · 400 unordered 3x3 corners per matrix and 225 2x2 cross-ratio quartets modulo 24

**Paper claims** `MUB-06`.

**Evidence** `fm/lean/MUB/ExceptionalCorners.lean` · `code/rust/math/mub/exceptional_corners.rs` · `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/classification/8_checks.py`

### Earlier DAG-06

Universal odd-dilation two-circulant character cancellation and Jaswal Appendix A.2 Exception #3

**Status** `CERTIFIED`. **Kind** `theorem`.

**Holds On (Terms)** Signed adjoint two-circulant block form with six unit-modulus phases · Odd integer dilation m (with 3 not dividing m on F^T(x,y))

**Paper claims** `MUB-05`, `MUB-18`.

**Evidence** `fm/lean/MUB/TwoCirculant.lean` · `fm/lean/Compatibility/Tfqm/SzollosiLaurentPairing.lean` · `code/rust/math/mub/two_circulant.rs` · `code/rust/math/mub/jaswal_appendix_a2.rs`

### Earlier DAG-07

Imported OpenAI Lean upper bound N(6) <= 5 and core-only finite bridges

**Status** `CERTIFIED`. **Kind** `theorem`.

**Holds On (Terms)** Standard complex Hilbert space of dimension six · Finite algebraic bridge hypotheses in OpenAIFiniteBridge.lean

**Paper claims** `MUB-11`, `MUB-12`, `MUB-19`, `MUB-20`, `MUB-21`, `MUB-22`, `MUB-23`, `MUB-24`.

**Evidence** `fm/lean/Math/Analysis/MutuallyUnbiased/Results/Bounds.lean` · `fm/lean/MUB/OpenAIFiniteBridge.lean` · `fm/lean/MUB/PrimePowerOddChar.lean` · `fm/lean/MUB/SmallDimensionMUB.lean` · `fm/lean/MUB/TaoLaurentRing.lean` · `fm/lean/MUB/CombinatorialGluing.lean`

### Earlier DAG-08

Quarantine of R6 (L=2 defect proxy) and R7 (coordinate sampling) as NOT_A_CERTIFICATE

**Status** `ENFORCED`. **Kind** `firewall`.

**Holds On (Terms)** Explicit counterexamples showing truncated defect proxies and finite point samples cannot certify continuum nonexistence

**Paper claims** `MUB-09`, `MUB-25`.

**Evidence** `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/paper/paper_claim_ledger.md` · `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/notes/research/mub6_roadmap.md` · `code/rust/sciences/physics/quantum_physics/mub/runtime_adapter.rs`

### Earlier CT-01

Cardenes Wuttig-Tindall 2,775 seed-ID scope audit and 383,829-cell Fourier-shell receipt check

**Status** `CERTIFIED`. **Kind** `audit`.

**Holds On (Terms)** Retained balls.tsv, seed-summary.json, and fourier-shell.json digests at NoFourMUBS commit ab10f340db18562797139a8e8cd2abc72aaf9fb4

**Paper claims** `MUB-03`.

**Upstream** `CT-account`.

**Dependencies** All listed terms. [DAG-05](#dag-05)

**Evidence** `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/classification/8_checks.py` · `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/evidence/classification/balls.tsv` · `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/evidence/classification/seed-summary.json` · `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/evidence/classification/fourier-shell.json`

### Earlier NEXT-CT-1

Seed 2312 has independent exact cell geometry, 32 oriented center-side roots and 16 center unitary completions enclosing 144 proposed entries. All 32 side branches continue throughout their child balls with the center orientation. All 32 match the labelled parent branches on their intersections. Whole-cell corner flatness follows on the published weighted-defect terms. The 215 independent pattern inequalities remain open.

**Status** `PARTIAL`. **Kind** `milestone`.

**Holds On (Terms)** Exact rational/interval evaluation of split rules and leaf elimination inequalities from the defining equations · Negative control mutating a valid leaf and confirming verifier refusal

**Paper claims** `MUB-03`.

**Upstream** `CT-class`.

**Dependencies** All listed terms. [CT-01](#ct-01)

**Evidence** `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/evidence/classification/b2312-replay.json` · `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/evidence/ct/b2312/geometry.md` · `code/rust/math/mub/ct_seed_geometry.rs` · `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/implementation/code/python/ct_seed_geometry.py` · `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/verification/kits/seed-2312-fixed-cap/side-bridge.json`

### Earlier NEXT-CT-2

Replay all 402 CWT subdivision trees (2,775 seed balls) and recompute all 383,829 Fourier-shell cells locally

**Status** `OPEN`. **Kind** `milestone`.

**Holds On (Terms)** Zero unresolved leaves across all 402 trees and all 383,829 shell cells under exact rational/interval arithmetic

**Paper claims** `MUB-03`.

**Upstream** `CT-class`.

**Dependencies** All listed terms. [NEXT-CT-1](#next-ct-1)

### Earlier NEXT-CT-3

Certify CWT 4-phase reconstruction, non-Tao quotient connectedness, and seed-ball + Fourier chart coverage

**Status** `OPEN`. **Kind** `theorem`.

**Holds On (Terms)** Strict-corner hypotheses away from F_6 and S_6 · Interval chart handoffs covering the connected non-Tao component

**Paper claims** `MUB-03`.

**Upstream** `CT-reconstruction`, `CT-connected`, `CT-atlas`.

**Dependencies** All listed terms. [NEXT-CT-2](#next-ct-2), [DAG-05](#dag-05)

### Earlier J-01

Jaswal 1,565 surviving ID partition across 9 deposited lists

**Status** `CERTIFIED`. **Kind** `audit`.

**Holds On (Terms)** Deposited jaswal-assembly-lists.zip under CC BY 4.0

**Paper claims** `MUB-03`.

**Upstream** `J-partition`.

**Dependencies** All listed terms. [DAG-06](#dag-06)

**Evidence** `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/classification/8_checks.py` · `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/evidence/classification/jaswal-assembly-lists.zip`

### Earlier OPT-J-1

Optional backup route: replay Jaswal 8,630 seed cover certificates and order-3 clock characterization

**Status** `DEFERRED`. **Kind** `milestone`.

**Holds On (Terms)** Only needed if Route CT or Route W encounters an unresolved gap

**Paper claims** `MUB-03`.

**Upstream** `J-clock`, `J-cover`, `J-class`.

**Dependencies** All listed terms. [J-01](#j-01)

### Earlier W-01

Standalone Apache-2.0 zero-float mub_n6_cover certifier, isolated Lean MUBN6Full package, and six-seed DitaTorus replay

**Status** `CERTIFIED`. **Kind** `certificate_engine`.

**Holds On (Terms)** Exact rational interval arithmetic over [0,1]^12 and explicit tile-vs-full-domain separation

**Paper claims** `MUB-10`, `MUB-25`.

**Dependencies** All listed terms. [DAG-05](#dag-05)

**Evidence** `code/rust/math/mub/n6_cover_lib.rs` · `fm/lean/MUB/MUBN6Full.lean`

### Earlier NEXT-W-1

Close Roadmap G1 parameterization coverage and emit a full-domain CoverCertificate verified by MUBN6Full

**Status** `OPEN`. **Kind** `milestone`.

**Holds On (Terms)** Every complex Hadamard pair in C^6 maps into the covered parameter domain or certified exceptional corners

**Paper claims** `MUB-03`, `MUB-25`.

**Upstream** `G1`.

**Dependencies** All listed terms. [W-01](#w-01)

### Earlier RAY-SEEDS

One fixed phase box forces a quartet obstruction on five named seed regions

**Status** `LOCAL`. **Kind** `certificate`.

**Holds On (Terms)** Pinned CWT whole-seed enclosures and Stage C guard · Rational overlap floor above 1/6 and exact outside-graph six-clique search

**Paper claims** `MUB-26`.

**Evidence** `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/verification/kits/seed-2312-fixed-cap/audit.json` · `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/verification/kits/seed-2312-fixed-cap/seed-1912-second-16.json` · `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/verification/kits/seed-2312-fixed-cap/check_1912.py` · `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/manuscripts/forced-rays/local-replacement/data/normal-form.json` · `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/manuscripts/forced-rays/local-replacement/data/results.json`

### Earlier RAY-FOURIER

Minimum eight-ray hitting set for the 16 standard Fourier completions, with local transport

**Status** `LOCAL`. **Kind** `certificate`.

**Holds On (Terms)** Grassl Theorem 2 exhausts the 16 completions · Exact overlap spectrum and compactness of U(6)

**Paper claims** `MUB-27`.

**Evidence** `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/manuscripts/forced-rays/mub-forced-cap-two-page-proof.pdf` · `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/verification/kits/fourier-eight-rays/check_fourier.py`

### Earlier RAY-TILES

Two products of phase regions exclude a quartet on two Fourier–Diţă collars

**Status** `LOCAL`. **Kind** `certificate`.

**Holds On (Terms)** Pinned closed parameter tiles, 3/2000 componentwise collar and either full ray cover; Fourier-centered 1/200 box uses its own five-phase replay · Two-product hitting on every deposited candidate pairing and the certified normalized gap

**Paper claims** `MUB-28`.

**Evidence** `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/manuscripts/forced-rays/local-replacement/region-pairs/box-results.json` · `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/manuscripts/forced-rays/local-replacement/region-pairs/fiber-results.json` · `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/manuscripts/forced-rays/local-replacement/region-pairs/coverage-results.json` · `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/manuscripts/forced-rays/local-replacement/region-pairs/edge-results.json` · `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/manuscripts/forced-rays/local-replacement/region-pairs/regions.json`

### Earlier NEXT-RAY-COVER

Land at least one transition of every hypothetical quartet in a chart with a forced-ray certificate

**Status** `OPEN`. **Kind** `milestone`.

**Holds On (Terms)** At least one transition per hypothetical quartet lands up to equivalence with consistent basis gauges · Every candidate pair of completions hits a common indexed pair of regions with cross-overlap separated from 1/6

**Paper claims** `MUB-26`, `MUB-27`, `MUB-28`.

**Dependencies** All listed terms. [RAY-SEEDS](#ray-seeds), [RAY-FOURIER](#ray-fourier), [RAY-TILES](#ray-tiles)

**Evidence** `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/manuscripts/forced-rays/proof-tasks.md`

### Earlier GOAL-EXH

Exhaustive C^6 triplet classification or direct quartet nonextension cover (satisfied by any one of NEXT-CT-3, NEXT-W-1, OPT-J-1, or NEXT-RAY-COVER)

**Status** `OPEN_GATE`. **Kind** `convergence_gate`.

**Holds On (Terms)** At least one route covers all hypothetical quartets from the source equations. The direct route may land one transition in a certified exclusion chart. A classification route must exclude quartets in every resulting class.

**Paper claims** `MUB-03`.

**Dependencies** Any one complete route. [NEXT-CT-3](#next-ct-3), [NEXT-W-1](#next-w-1), [OPT-J-1](#opt-j-1), [NEXT-RAY-COVER](#next-ray-cover)

### Earlier GOAL-N6-EQ-3

Maximum mutually unbiased bases in complex dimension six is N(6) = 3

**Status** `TARGET`. **Kind** `main_theorem`.

**Holds On (Terms)** Constructive existence N(6) >= 3 (DAG-01) · For a classification route, combine coverage with the applicable nonextension proof in every class, including DAG-02 through DAG-04 where applicable · Exhaustive triplet coverage or direct quartet exclusion (GOAL-EXH)

**Paper claims** `MUB-01`, `MUB-02`, `MUB-03`, `MUB-04`, `MUB-16`.

**Dependencies** All listed terms. [DAG-01](#dag-01), [GOAL-EXH](#goal-exh)

### Earlier H6-01

Constructive right-quaternionic quartet in H^6 (N_H(6) >= 4)

**Status** `CERTIFIED`. **Kind** `theorem`.

**Holds On (Terms)** Right quaternionic Hilbert inner product and Erlwein's explicit four bases

**Paper claims** `MUB-07`.

**Evidence** `fm/lean/MUB/QuaternionicMUB6.lean` · `code/rust/math/mub/quaternionic_quartet.rs`

### Earlier H6-02

384 isolated unbiased ray obstructions and 40,922-interval full-circle v = iu compact cover in H^6

**Status** `CERTIFIED`. **Kind** `certificate`.

**Holds On (Terms)** 384 certified isolated rays and equal-sign v = iu circle pair on S^1

**Paper claims** `MUB-07`, `MUB-17`.

**Dependencies** All listed terms. [H6-01](#h6-01)

**Evidence** `code/rust/math/mub/quaternionic_circles_compact_cover.rs` · `fm/lean/MUB/QuaternionicObstructions.lean` · `fm/lean/MUB/MubBridge.lean`

### Earlier H6-03

Opposite-sign / mixed circle-pair obstructions and global unbiased ray classification in H^6

**Status** `OPEN`. **Kind** `milestone`.

**Holds On (Terms)** Remaining circle-pair loci and unclassified unbiased rays outside the 384+8 catalog

**Paper claims** `MUB-07`, `MUB-17`.

**Dependencies** All listed terms. [H6-02](#h6-02)

### Earlier D10-01

Dimension-ten stationary wall 0.977554..., 72,000-element Clifford stabilizer, Z_6^2 Weyl cap, and d=12->24 lift

**Status** `CERTIFIED`. **Kind** `theorem`.

**Holds On (Terms)** Named 2x5 product basis triple in C^10, 460-digit Newton precision, product Clifford group, and Pauli code sector

**Paper claims** `MUB-08`, `MUB-13`, `MUB-14`, `MUB-15`.

**Evidence** `fm/lean/MUB/DimensionTenStabilizer.lean` · `fm/lean/MUB/WeylHeisenbergD6.lean`

### Earlier REFAC-00

M5 unified monograph, 25-claim ledger, attribution/license register, and 429-entry disposition ledger

**Status** `COMPLETE`. **Kind** `deliverable`.

**Holds On (Terms)** 100% SHA-256 reconciliation across 429 live entries and 607 historical PIN manifest rows

**Evidence** `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/paper/paper.md` · `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/paper/paper_claim_ledger.md` · `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/ATTRIBUTION_AND_LICENSES.md` · `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/monograph_disposition.jsonl`

### Earlier REFAC-01

Decompose and eliminate 0_mub_invariant_systems, 1_mub_omega_extension, and 2_mub_invariant_systems_20261201 into clean topical mub_derivations subdirectories

**Status** `COMPLETE`. **Kind** `refactoring`.

**Holds On (Terms)** Preserved SHA-256 provenance map and explicit Noah Erlwein (Apache-2.0 / CC BY 4.0) + Jeremy H. Carroll attribution

**Dependencies** All listed terms. [REFAC-00](#refac-00)

**Evidence** `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/provenance/inventory/check_decomposition_bijection.py` · `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/monograph_disposition.jsonl` · `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/archive/source_manifest.tsv`

### Earlier REFAC-02

100% Rust <-> Python calculation parity and standalone Apache-2.0 Rust + Lean duplication inside atlas/papers/006_quantum_mechanics_and_gravity/006_mub

**Status** `PARTIAL`. **Kind** `refactoring`.

**Holds On (Terms)** Zero PolyForm-Noncommercial-1.0.0 crate dependencies in standalone atlas/papers/006_quantum_mechanics_and_gravity/006_mub/code/rust · Automated parity tests between standalone mub_derivations and omega_codex code/rust/math/mub + fm/lean/MUB

**Dependencies** All listed terms. [REFAC-01](#refac-01), [REFAC-03](#refac-03)

**Evidence** `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/provenance/inventory/check_dual_home_parity.py` · `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/implementation/lean4/lakefile.toml` · `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/code/rust/Cargo.toml` · `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/implementation/code/python/check_parity.py` · `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/code/python/circle_cover.py`

### Earlier REFAC-03

Recent web literature search (Nov-Dec 2026) and retention of the NoFourMUBS MIT notice

**Status** `COMPLETE`. **Kind** `compliance`.

**Holds On (Terms)** Retain the upstream MIT copyright and permission notice with the distributed verification materials

**Evidence** `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/notes/literature_radar_2026_12.md`

## Supporting Fourier results

[FOURIER-TRIPLE-CLASS](#fourier-triple-class) → [FOURIER-TRANSPORT](#fourier-transport) → [FOURIER-RAY-COVER](#fourier-ray-cover) → [FOURIER-INDEX-GAP](#fourier-index-gap) → [GOAL-FOURIER-N6](#goal-fourier-n6)

Within the Fourier landing subproblem, one covered reference pair suffices for exact quartet exclusion. The global quantitative landing route also needs error bounds for near-unbiased inputs.

Local inputs are [FOURIER-TRANSPORT](#fourier-transport), [FOURIER-RAY-COVER](#fourier-ray-cover), [FOURIER-INDEX-GAP](#fourier-index-gap). The open exact landing is [NEXT-RAY-COVER](#next-ray-cover). The qualitative route is [GOAL-LOCAL-FOURIER](#goal-local-fourier) → [GOAL-EXH](#goal-exh) → [GOAL-N6-EQ-3](#goal-n6-eq-3). [Fourier theorem and proof](../../manuscripts/forced-rays/local-replacement/fourier-witness.md)
