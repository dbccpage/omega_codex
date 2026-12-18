# Slice E inventory — fm/lean/External (13 packages) + internal descent/kernel owners

AuthorityEffect: None. Repo `dbccpage/omega_codex`, ref `e47dfa4fa2a8c2693ca6efd86b62949f16485183`
(from returned blob URIs). Method: `/opt/hatch/bin/github call-read-tool get_file_contents`,
sequential, ~1.2s throttle, 429 fence (none hit; one false positive from "429" inside a SHA,
checked and discarded). Fetched: `fm/lean/External` listing, all 13 top-level listings,
unique LICENSE/NOTICE blobs (deduplicated by SHA), root aggregates ≤60KB, one sampled leaf
per package (+1–2 hops where the leaf was a re-export shim). Raw JSON in `../raw/`.
NOT fetched/verified: package compilation, full declaration census, `sorry` scan,
`cslib-frontier-main/CslibFrontier.lean` (1,349,276 B aggregate), `physlib-master/PhyslibAlpha.lean`.
Sampled decls are actual fetched declarations, not name inference; counts are per sampled file only.

## External packages

| package (tree sha) | top level | license / attribution | aggregate imports | sampled leaf: actual decls |
|---|---|---|---|---|
| AlgoLib-main `fc4db5d0` | AlgoLib.lean, AlgoLib/, LICENSE, tests/ | Apache-2.0 (blob `261eeb9e`), no NOTICE; header: Basil Rohner, Sorrachai Yingchareonthawornchai | 81 | `Theory/Graph/Coloring/Basic.lean` is **empty** (`module` only, 7 chars) despite being imported. `Theory/Graph/Basic.lean`: `structure Edge/Arc/Graph/SimpleGraph/DiGraph`, `SimpleGraph.toGraph`, `class HasVertexSet/HasEdgeSet`, `Graph.incidence` |
| BosonicLean-main `bc1d2395` | BosonicLean.lean, BosonicLean/, LICENSE, NOTICE, verify/ | Apache-2.0 `261eeb9e`; NOTICE: Copyright 2026 Erickson Tjoa; PhaseSpace/* + GaussianTNLean/MPS/* originate in TNLean (Apache-2.0, "TNLean contributors", modified) | 67 | `PhaseSpace/Subsystem.lean`: `theorem isAdmissible_subsystem` (only decl in file) |
| FermionicLean-main `5ed3ddf3` | FermionicLean.lean, FermionicLean/, LICENSE, NOTICE, verify/ | Apache-2.0 `261eeb9e`; NOTICE: Erickson Tjoa 2026 | 54 | `Fock/Parity.lean` (10 decls): `paritySign`, `parity`, `parity_mul_majorana_mul_parity`, `parity_mul_list_prod_mul_parity`, `trace_mul_list_prod_eq_zero_of_odd` |
| LeanQuantum-main `3848f1ed` | LICENSE, Quantumlib.lean, Quantumlib/, lakefile.lean | **MIT**, Copyright (c) 2025 INQWIRE; no NOTICE | 2 | `Quantumlib/Basic.lean`, `Data/Basic.lean`, `Data/Gate/Pauli.lean` are all pure re-export shims; no decl sampled at depth 3 — **fenced, decl-level content unverified** |
| LinearAQFT-main `ccdad120` | LICENSE, LinearAQFT.lean, LinearAQFT/, NOTICE, scripts/, slices/, verify/ | Apache-2.0 `261eeb9e`; NOTICE: Erickson Tjoa 2026 | 47, **incl. cross-package `BosonicLean.CStar.Examples`** | `Lattice/Kernel.lean` (22 decls): `kgOp`, `kernelNat`, `kernel`, `kgOp_kernel`, `kernel_support` |
| LocalAlgebrasLean-main `643d4a21` | LICENSE, LocalAlgebrasLean.lean, LocalAlgebrasLean/, NOTICE, verify/ | Apache-2.0 `261eeb9e`; NOTICE: Erickson Tjoa 2026 | 23 | `Net/HaagDuality.lean` (9 decls): `IsHaagDual`, `IsHaagDualOnSites`, `IsAdditive`, `isHaagDualOnSites_iff_isHaagDual` |
| LocalityLean-main `1371c350` | LICENSE, LocalityLean.lean, LocalityLean/, NOTICE, verify/ | Apache-2.0 `261eeb9e`; NOTICE: Erickson Tjoa 2026 | 24 | `Core/Graded.lean` (5 decls): `gradedComm`, `gradedComm_true_true`, `norm_gradedComm_le` |
| QCALean-main `bea4c092` | LICENSE, NOTICE, QCALean.lean, QCALean/, verify/ | Apache-2.0 `261eeb9e`; NOTICE: Erickson Tjoa 2026 | 31 | `Core/Form.lean` (34 decls): `involution`, `starVec`, `pairing`, `liftForm`, `starTranspose` |
| QIGame-main `9695f7e8` | Game.lean, Game/, LICENSE, Model.lean, Model/, NOTICE, images/, lakefile.lean | Apache-2.0 (variant blob, leading newline); NOTICE: Erickson Tjoa 2026 + GameSkeleton template MIT (Jon Eugster 2023) + cover image CC BY 4.0 (Robo-Images) | Game 12, Model 3 | `Model/Matrices.lean` (89 decls): `abbrev M/V`, `def X/Z/Y/H/ket0/ket1/P0/P1`, `P0_sq` |
| bignum-main `aaf376e6` | Bignum.lean, Bignum/, BignumTest/, LICENSE | Apache-2.0 `261eeb9e`, no NOTICE; header: Alexandre Rademaker, Guilherme Lima | 2 | `Relational.lean` re-export shim; `Relational/Basic.lean`: `abbrev Set/Rel`, `inductive Eventually`, `def Hoare/Ensures` |
| complexitylib-v1-dev `522ae50e` | Complexitylib.lean, Complexitylib/, LICENSE, research/, scripts/ | Apache-2.0 (variant blob), no NOTICE; header: Samuel Schlesinger | 16 | `BooleanAnalysis.lean` re-export shim; `BooleanAnalysis/FourierExpansion.lean`: `fourier_expansion`, `parityFun_orthonormal`, `parseval`, `fourierCoeff_eq_inner` |
| cslib-frontier-main `bfcfca4e` | CslibFrontier.lean (1.35MB), CslibFrontier/, CslibFrontierResults.lean, CslibFrontierResults/, CslibFrontierTests/, LICENSE, NOTICE (8,761 B), guide/, scripts/, tools/ | Apache-2.0 `261eeb9e`; NOTICE: extensive adapted-from attributions (e.g. OpenAI finite Fourier, rev `3344da59…`); header: Erik Demaine | Results 573 | `Results/Entries/SatisfiabilityHypothesis.lean`: no theorems — `register_result` registry entries citing sources/theorem names; `…/FineGrained/SatisfiabilityHypothesis.lean`: `width_toThreeSAT`, `SH_iff_KSAT` |
| physlib-master `7566f090` | .agents/, LICENSE, Physlib.lean, Physlib/, PhyslibAlpha.lean, QuantumInfo.lean, QuantumInfo/, docs/, scripts/ | Apache-2.0 `261eeb9e`, no NOTICE; QuantumInfo header: Alex Meiburg | Physlib 774, QuantumInfo 81 | `QuantumInfo/Channels/Pinching.lean` (24 decls): `pinching_kraus`, `pinching_sq_eq_self`, `pinching_map`, `pinching_self` |

Adversarial notes:
- No top-level README in any of the 13; only LeanQuantum/QIGame have a top-level
  `lakefile.lean`; none has top-level `lean-toolchain`. As vendored, most are not
  standalone-buildable snapshots (top-level evidence only; subdirs unchecked).
- 10/13 share the identical Apache-2.0 LICENSE blob `261eeb9e`; QIGame/complexitylib
  are whitespace variants; LeanQuantum is the sole MIT package. NOTICE present in 8/13.
- Empty/shim leaves (AlgoLib Coloring, LeanQuantum chain, bignum/complexitylib
  re-exports, cslib registry entries) mean aggregate import counts overstate
  declaration content; name-based relevance claims would be unsound.
- Cross-package coupling exists (LinearAQFT → BosonicLean); packages are not
  independent units for import/licence decisions. Licence compatibility for reuse
  is Apache-2.0/MIT at top level, but NOTICE attributions (TNLean, GameSkeleton,
  Robo-Images, cslib adapted-from list) must travel with any copied file.

## Internal canonical owners (local stages, read directly)

| concern | owner | what it actually owns |
|---|---|---|
| Set-level descent/factorization | `ana051_repair/stage/…/ANA-051-PFP-SYMGAME/lean/reconstructed/ProjectionFidelity.lean` (ns `Ana051`) | `Image`, `FiberConstant`, `Factors`, `Decodes`, `decoder_unique`, `fiberConstant_iff_factors(')`, `ObstructionAt/HasObstruction`, `obstruction_excludes_decoder`, `joint/joint_kernel`, `RealizedSection`, `checkFiberConstant` sound/complete. This is the canonical pair-witness descent theorem; Slice E does not reprove it. |
| Kernel/stable quotient (dynamics) | `ana666_complete/stage/…/ANA-666-ONE-AND-ALEPH/lean4/One/DifferentialAudit/FutureKernel.lean` | Uses `One.Kernel.Refines/FiberConstant/Factors/Joint` (owner `One/Core.lean`, per its header reconciliation); defines `FutureTable`, `Stable`, `Faithful`, `profile`, `Mergeable`, family law, greatest stable equivalence, separating-word extraction. Header fences verbatim-shape copies of Aleph `Pfp`/`ObservationalAdequacy` (not importable in that package). |
| Normal-form countermodels | `ana666_complete/…/DifferentialAudit/NormalFormCountermodels.lean` | RREF shape/cert/contract separations, `verifyRREF` soundness — IR-normalization owner-adjacent. |
| Rewrite/repair boundaries | `ana666_complete/…/DifferentialAudit/RepairBoundaries.lean` | `RewriteStep/RefusedStep`, `Carries`, `obstruction_persists_refused`, `collision_alone_not_obstruction`. |
| DDA/Hodge claim vs code | `ddc_python/stage/atlas/…/ANA-080-DDC/paper.md` vs `ddc_python/stage/code/python/ddc/cochain.py` (local stages read directly; provenance: supplied/sampled here, not re-fetched or recomputed in this slice) | Paper (marked `[INTERPRETIVE]`): DDA = finite exterior calculus over `C^1(K;Z)`, ΔE∈Im(d⁰), ΔC∈Im(δ¹), ΔH∈H¹(K); `D` letter = descent with loss ledger. Code: F2 `BinaryCochainSegment.diagnose` (φ = Hamming distance to im(prev), γ = weight of next(residual)), `triangle_closure`, Maurer–Cartan obstruction. **No Hodge decomposition is implemented**; φ/γ are F2 diagnostics, not ΔE/ΔC/ΔH components, and a binary class is not a rational harmonic component. Over Z the stated decomposition is false in general for two distinct recomputed reasons (torsion segment; triangle lattice index 3 with H¹=0); over Q it holds on the triangle+face fixture; over F2 an arbitrary segment can fail while the simplicial triangle decomposes (REPORT.md Hodge ledger provenance table). |
| Aleph | not in the three named stages except via FutureKernel header citations (`fm/lean/Aleph/0.2.3.1.5.FutureFaithfulCompression.lean`, `0.2.3.1.2.ObservationalAdequacy.lean`, `ANA-051…/PFP016FutureFaithfulness.lean`) | Cited, not re-fetched in this slice — fenced. |
