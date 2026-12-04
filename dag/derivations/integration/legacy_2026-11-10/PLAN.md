# Integration plan, wave 3: LGGR @0b026fa, PFP @8050c66 (no Rust), CW @15df75f into Omega Codex @2362584

**Inputs.** 63 unit maps with their verifier files: CW-00..05, LGGR-00..04 and PFP-00..57. The maps hold 2,054 results and 283 proposed slices. I applied all 364 verifier corrections and dropped the 18 slices the verifiers marked keep=false. Two of those were folded into other slices instead of being discarded: CW-03#5 went into the fiber-minimax slice, and PFP-25#0 into nonabelian holonomy. I checked the wave-1/2 plan (`research/integration/legacy_2026-11-09/PLAN.md`) and current main so that nothing below re-proposes S01–S54. Wave 1 is on main: IdentificationObstruction, LocalToGlobalConfluence, CabelloParity, AdmissionAcyclicity and others are present.

**Verdicts after corrections:**

| Repo | Results | Integrate Lean | Integrate check | Integrate doc | Duplicate | Reference | Skip |
|---|---|---|---|---|---|---|---|
| LGGR | 194 | 61 | 4 | 19 | 29 | 56 | 25 |
| PFP | 1,630 | 254 | 42 | 234 | 221 | 697 | 182 |
| CW | 230 | 54 | 16 | 15 | 33 | 78 | 34 |
| **Total** | **2,054** | **369** | **62** | **268** | **283** | **831** | **241** |

Verifiers often downgraded DUPLICATE because the Omega statement sits on another carrier (Int vs Q, abelian vs nonabelian, simplicial vs cyclic orientation), or the counterpart was only an archival copy or a claim-registry row with no Omega declaration.

**Binding rules** (AGENTS.md): reconstruct, never copy; each docstring names source path and commit; Lean 4.33 core only (every legacy package pins v4.34–4.35 and much uses Mathlib, `grind` or `Classical.choice`, so nothing builds as-is); axioms `propext`, `Quot.sound` only; admissions named; every minimum states task, comparison class and cost; formal, structural, operational and performed material stay separate.

**DAG ids.** The task asks for new ids from DER-95. MAP_BRIEF assigns DER-95 onward to wave 2 (PR #31), so this plan writes placeholders NEW-A01… The integrator assigns real ids from the main counter at merge time, after PR #31's last id.

## 1. What the three repos contribute that Omega lacks

### LGGR

1. **Tolerance-sum holonomy bound.** |cycle holonomy| ≤ Σ edge tolerances, and the bound is sharp. A field can be locally green on every edge yet carry nonzero holonomy (globally red). Omega has only the uniform paired bound `WdpBatch13.m1_int_paired_bound`. (LGGR-00/rep-cycle-defect-bound, /rep-false-green, /rep-hexagon-example; mirrored as PFP-15/cycle-defect-bound-sharp, /false-green)
2. **Universal-image (∀-along-q) descent.**
   - The adjunction with pullback, with soundness and maximality.
   - Exact descent iff fiber-constant.
   - Closure under composition and conjunction.

   (LGGR-00/role-lawvere-adjunction, /role-exact-descent-iff, /role-descent-composition; PFP-14/forall-along-map-maximal-descent; PFP-09/lawvere-forall-descent)
3. **Finite calibration coverage with a sharp minimum.** A detector is calibrated iff it agrees on one representative per class, and omitting any class admits a wrong detector. (LGGR-01/vl-calibration-completeness, /vl-calibration-sharpness; PFP-14/finite-calibration-completeness, /calibration-sharpness; PFP-56/calibration-completeness)
4. **Evaluator gluing defect Δ_E = e_g − e₁e₂.** It comes with a trichotomy, count-gap and moment identities, dashboard-insufficiency countermodels and a Bool-key minimum. A 2-adic thread is stagewise green and globally red. (LGGR-01/epk-delta-trichotomy, /epk-count-gap-identity, /epk-bool-key-minimality, /fp-2adic-local-green-global-red, /fp-moving-witness-iff)
5. **Probing and history results**, core-only in the source: Minkowski repair identities (LGGR-02/diag-minkowski, /skew-minkowski), Gram-kernel and sign-cube probing (LGGR-02/vi-gram-kernel), prefix-vs-endpoint admissibility (LGGR-03/prefix-vs-endpoint), k-disjoint-pair error floor (LGGR-03/disjoint-pairs-error-floor), forced sign under complementary slackness (LGGR-00/xi-dual-forced-sign).

### CW

6. **Task-relative action sufficiency.** A valid policy D→Act exists iff every occupied fiber has a common permitted action. Pairwise (Helly-2) intersection fails on a three-model fixture. Acting costs 1 on the two-test fixture, while identifying the model costs 11. (CW-00/policy-iff-occupied-fibers-common-action, /pairwise-intersections-miss-triple-conflict, /action-cost-1-identification-cost-11; CW-05/policy-iff-fibers, /three-way-fixture-costs)
7. **Report-grounded improvement must change the report.** On a carrier of size n, a grounded strict chain has length below n, and a charged version is bounded by min(n, B₀). (CW-01/report-collision-refutes-grounded-dominance, /finite-carrier-no-infinite-grounded-chain; CW-04 charged horizon)
8. **Determination, kernels, minima:** record determination operator (CW-01/record-determination-factive-introspective); kernel join as greatest common invariant (CW-03/common-invariant-join); adaptive depth 2 vs fixed 3 (CW-02/query-fixture-adaptive-gap); side-bit minimum 2^b ≥ max fiber multiplicity (CW-02/side-bit-minimum); closed-not-exact annulus with L1 minimum 9 (CW-01/closed-nonexact-annulus-l1-cost-9).
9. **Bell/contextuality:** CHSH floor |S|−2 ≤ 8·TV (CW-03/chsh-tv-repair-floor); CF ≤ (m−1)·N (CW-03/cf-le-m-minus-one-negative-mass); exact CF > 2N and > 4N certificates (CW-03/mermin-cf-gt-2n, /five-by-five-cf-gt-4n; LGGR-02/pstar-cf-vs-nmin); disjoint PR boxes add L1 defect but not CF (CW-04/cf-not-half-l1-defect).

### PFP (mathematics is about 2% of the files; see §5)

10. **General k-cycle weighted L1 minimum w_min·|h|.** The uniqueness and tie conditions are explicit, and there is a weighted null-space-property margin lemma. Omega has only the triangle and 4-cycle cases. (PFP-17/weighted-cycle-min-rho-h, /nsp-margin-le-dirderiv; PFP-24/k-cycle-weighted-l1-lightest-edge; PFP-05/c4-certificate-phi1-3; PFP-53/c005-single-cycle-weighted-l1-minimum; PFP-57/l1-vs-l2-triangle-tie)
11. **A general list certificate that derives the `weak_duality` field** of `DualWitnessCertificateCore` from box feasibility and the cocycle condition. Today that field is supplied, and `weak_duality_bound` is h→h. (PFP-13/l1-general-list-certificate, /l1-dot-le-weighted-norm) Countermodels for the certificate:
    - cocycle necessity (PFP-12/dual-witness-validator-omits-cocycle)
    - zero gap without the cocycle condition (PFP-17 clause countermodels)
    - integrality gap (PFP-27/spec-integer-dual-gap)
    - an optimum that is not divergence-free (PFP-13/l1of-optimum-not-divergence-free)
12. **d₁d₀ = K and δ₂K = 0 from additivity.** Omega's `CurvedDerivation.delta2_delta1_eq_commutator_core` assumes its own conclusion as `h_cancel`. (PFP-13/ced-d1d0-eq-curvature, /ced-curved-derivation)
13. **Parity certificates:** double-counting soundness and odd-dimension impossibility (PFP-46/c027-parity-certificate-soundness, /c027-no-parity-cert-in-odd-dimension); Mermin–Peres (PFP-11/mermin-peres-f2-no-section; LGGR-03/mermin-peres-parity); GHZ–Mermin (PFP-10/ghz-mermin-parity-no-go); Specker triangle (LGGR-03/specker-three-cycle); Tseitin (PFP-48/sat-tseitin-parity).
14. **Signed graphs:** Harary balance (PFP-16/harary-balance), frustration index as priced Z/2 minimum (PFP-45/frustration-index-switching-min), n-cycle parity consistency (PFP-52/wf9-xor-cycle-consistency).
15. **Nonabelian holonomy:** plaquette conjugation, torus seam flat iff commute (PFP-26/gauge-conjugates-plaquette, /torus-seam-flat-iff-commute), walk-transport covariance (PFP-31/walk-transport-covariance).
16. **Other finite results:** coherent non-trivial Z/2 associator (PFP-30/associator-z2-xyz), three-way Hodge orthogonality (PFP-31/three-way-split), LP/Farkas/ray soundness (PFP-53/c051-farkas-infeasibility), DFA bound from separated words (PFP-49/c056-separator-state-lower-bound), sorting-network minimum 5 at n=4 (PFP-50/sn-n4-minimum-5), toric k = dim H¹ (PFP-47/toric-k-equals-h1).

## 2. Cross-unit dedupe (merged slices)

| Merged slice | Unit slices folded in |
|---|---|
| A01 CycleL1Minimum | PFP-00#0, PFP-02#0, PFP-03#1, PFP-05#0, PFP-16#3, PFP-17#0/#2, PFP-23#1, PFP-24#0, PFP-53#1, PFP-57#0 (tie half) |
| A02 GeneralCertificate | PFP-13#0 |
| B01 DualWitness countermodels | PFP-12#0, PFP-13#3, PFP-17#1, PFP-27#0, PFP-21#0, PFP-44#0 |
| A03 ContextParityCertificates | LGGR-03#2, PFP-11#0, PFP-10#0, PFP-46#0 (Tseitin, PFP-48#0, stays B, same pattern) |
| A04 ActionSufficiency | CW-00#0/#1, CW-05#0 |
| A05 UniversalImageDescent | LGGR-00#1, PFP-09#0, PFP-14#1 |
| A06 RepresentativeCalibration | LGGR-01#1, PFP-14#0, PFP-56#1 |
| A08 ToleranceHolonomyBound | LGGR-00#0, PFP-15#0 |
| A09 CF/negative-mass check | CW-03#2, CW-04#2, LGGR-02#3, LGGR-04#0 (GHZ point dropped: not derivable from the repo) |
| B02 ObserverCoverage | LGGR-00#3, PFP-14#2 |
| B03 AdaptiveQueryBudget | CW-02#0, CW-01#4 (fixture section) |
| B04 FiberMinimax and error floor | CW-02#2, CW-03#5, LGGR-03#1 (the minimax part duplicates `ComponentReports.fiber_diameter_le`) |
| B05 ReportGroundedImprovement | CW-01#1, CW-04#0 (one owner) |
| B06 SignedGraphBalance | PFP-16#0, PFP-19#2, PFP-52#0, PFP-54#1 |
| B07 InvolutionCancellation | PFP-16#2, PFP-19#1 |
| B08 DetectorAdmissionLemmas | PFP-04#0, PFP-16#1, PFP-23#0, PFP-57#1 (correction note) |
| C-HODGE | PFP-27#5, PFP-41#1, PFP-31#1, PFP-36#0, PFP-51#0 |
| C-NONAB | PFP-26#0, PFP-25#0, PFP-31#0, PFP-36#1, PFP-44#1, PFP-26#3 (S3 half only) |
| C-FWDDIFF | PFP-30#3, PFP-32#0, PFP-33#0, PFP-35#1 |
| C-ASSOC | PFP-30#0, PFP-35#0 |
| C-PLANAR | PFP-06#1, PFP-07#4, PFP-08#0, PFP-10#1 (one file) |
| C-PREFIX | LGGR-03#0, LGGR-02#4 |
| C-LPCERT | PFP-49#1, PFP-53#0/#2 |
| C-SIDEBITS | CW-02#1, PFP-26#1 |
| C-CFBOUND | CW-02#3, CW-03#0/#3 |
| Folded into earlier-wave slices (not re-proposed) | LGGR-02#0 and PFP-52#3 go to S30 ObserverVisibility. PFP-40#1 and PFP-41#0 go to the S40 chord-square line. PFP-18#0 and PFP-20#0 go to the L57-research-06 reading-F work in S40. PFP-28#2 goes to the L57-textbook-03 quantifier-order slice. PFP-27#6, PFP-48#1 and PFP-51#1 extend S03 LocalToGlobalConfluence. |
| Ledgers | One PFP ledger, one LGGR ledger and one CW ledger under `research/integration/legacy_2026-11-10/`. `claim_registry.json` is generated by `build_registry.py`: rows enter through unit files and a MANIFEST pin, never by hand. |

Placement:
- Every Lean slice lands in `lean4/WitnessedDifference/` or `lean4/ProjectionObstruction/`, so no slice imports a root library.
- B05 and the side-bit slice need `pigeonhole_inj_le` from `ProfilePreorderAndGenerator`, so they go in `lean4/*.lean` as new lean_libs.

## 3. Ranked slices in dependency order

**Shared registries.** These files are exempt from the file-disjointness rule. Each slice adds append-only hunks, and the integrator merges them serially in A-id order, with A10 first.
- `lakefile.toml` roots
- `MODULES`/`RECEIPTS` in `scripts/check_primitive_difference.py`
- nodes and `lean_inventory` in `dag/derivation_dag.json`

**Common acceptance for every Lean slice:**
- `lake build <Module>` passes on Lean 4.33, core only.
- `python3 scripts/check_primitive_difference.py --module <M> --receipt docs/<receipt>.json` passes, then `--verify-receipt` passes, with no `Classical.choice` and no `sorryAx`.
- Every negative fixture is decided.
- `tests/test_<module>_mutations.py` makes the build fail when a hypothesis is deleted or a fixture literal is flipped.
- `python3 scripts/validate_derivation_dag.py` passes.

### Wave A: parallel, disjoint files, no inter-slice dependencies

| id | title | kind | target | imports | attach | decls |
|---|---|---|---|---|---|---|
| A01 | k-cycle weighted L1 minimum w_min·\|h\|, ties, C4 fixture | lean | WitnessedDifference/CycleL1Minimum.lean | WitnessedDifference.Obstruction | DER-51, DER-50, DER-14 | 18 |
| A02 | General list certificate derives `weak_duality` | lean | ProjectionObstruction/DualWitness/GeneralCertificate.lean | DualWitness.DiscreteLinearSystem, .ZeroGap | TFQ-0326, TFQ-0544 | 9 |
| A03 | Parity certificates: soundness, odd dimension, Mermin–Peres, GHZ, Specker | lean | WitnessedDifference/ContextParityCertificates.lean | – (pattern of CabelloParity) | DER-94, TFQ-0690 | 14 |
| A04 | Action sufficiency on listed carriers, Helly-2 failure, cost 1 vs 11 | lean | WitnessedDifference/ActionSufficiency.lean | WitnessedDifference.ProposalAdmissionBridge | DER-11, TFQ-0626, DER-52 | 14 |
| A05 | Universal-image descent adjunction | lean | WitnessedDifference/UniversalImageDescent.lean | WitnessedDifference.Descent | DER-43, TFQ-0626, TFQ-0660 | 10 |
| A06 | Representative calibration completeness and sharpness | lean | WitnessedDifference/RepresentativeCalibration.lean | – | TFQ-0589, TFQ-0684, DER-69 | 10 |
| A07 | d₁d₀=K and δ₂δ₁ = commutator from additivity | lean | ProjectionObstruction/Curvature/CurvatureCochain.lean | Curvature.CurvedDerivation, .ReggeBianchi | TFQ-0601, TFQ-0608, TFQ-0682 | 10 |
| A08 | Tolerance-sum holonomy bound and local-green/global-red witness | lean | WitnessedDifference/ToleranceHolonomyBound.lean | – | TFQ-0699, DER-15, DER-50 | 9 |
| A09 | Exact CF vs negative-mass certificate check | check | scripts/check_cf_negative_mass.py, tests/test_cf_negative_mass.py | code/python/src/wdp/obstruction.py | DER-94, TFQ-0690 | 0 |
| A10 | DAG and docstring text corrections | dag_nodes | dag/derivation_dag.json (text), research/reviews/2026-11-10-legacy-lggr-pfp-cw-text-corrections.md | – | DER-51, DER-47, TFQ-0601, TFQ-0608, TFQ-0326, IMG-05, TFQ-0549 | 0 |

Sources, specs and acceptance checks are in `waveA.json`. A07 adds a theorem without changing `delta2_delta1_eq_commutator_core` (cited by TFQ-0608's receipt). A10 is text only; the RP² docstring fix waits for B12 (re-receipt).

### Wave B: after wave A, or only one owner per file

| id | slice | depends | target |
|---|---|---|---|
| B01 | Certificate countermodels: cocycle necessity, zero gap without balance, integrality gap, triangle (1,1,1), diamond shared edge, non-divergence-free optimum | A02 | ProjectionObstruction/DualWitness/CertificateCountermodels.lean |
| B02 | Observer coverage bound and blind-mode countermodels | – | WitnessedDifference/ObserverCoverage.lean |
| B03 | Adaptive query budget, depth 2 vs 3 | – | WitnessedDifference/AdaptiveQueryBudget.lean |
| B04 | Greatest sound report-only acceptor; k-pair error floor | – | WitnessedDifference/FiberMinimaxAcceptor.lean |
| B05 | Report-grounded improvement plus charged horizon | – | fm/lean/Math/Order/ReportGroundedImprovement.lean |
| B06 | Harary balance plus n-cycle parity and F₂ triangle minimum | – | WitnessedDifference/SignedGraphBalance.lean |
| B07 | Sign-reversing involution cancellation (total and partial) | – | WitnessedDifference/InvolutionCancellation.lean |
| B08 | Detector admission Lemmas A–C (Nat n only; t=5/2 stays prose) | – | WitnessedDifference/DetectorAdmissionLemmas.lean |
| B09 | Kernel join and alignment, reusing `ObserverResolution.KernelLe` | – | WitnessedDifference/KernelJoin.lean |
| B10 | Annulus, closed but not exact, minimum 9 | – | WitnessedDifference/AnnulusRepairMinimum.lean |
| B11 | Record determination operator | – | WitnessedDifference/RecordDetermination.lean |
| B12 | Correct the WdpBatch2 RP² docstring (H²(RP²;Z)=Z/2) and re-receipt | A10 | WdpBatch2.lean (docstring only) |
| B13 | Tseitin handshake parity | A03 | WitnessedDifference/TseitinParity.lean |
| B14 | Exact L1 cochain classifier plus adversarial fixtures (rational, says so) | – | scripts/check_l1_cochain_classifier.py |
| B15 | Cycle balance by SNF and Φ₁ reference check (Φ₁ reconstructed; the source is dead code) | – | scripts/check_cycle_balance_phi1.py |
| B16 | Evaluator gluing defect, split into the Bool core and the carrier-mixing part | – | WitnessedDifference/EvaluatorGluingDefect.lean |
| B17 | Completion-relative 2-adic obstruction | – | WitnessedDifference/CompletionRelativeObstruction.lean |
| B18 | Mermin p* / Q58 CF tables in Lean, by decide on Int scale | A09 | WitnessedDifference/CfNegativeMassFixtures.lean |

### Wave C: needs wave B or larger reconstruction

C-NONAB (cite `SU2Curvature.curvature_gauge_invariance`); C-HODGE (Int scale ×3); C-CFBOUND (CF ≤ (m−1)N in certificate form, since core Lean cannot define CF as a sup); C-LPCERT (max form Ax≤b, not a restatement of `EmpiricalRepair.weak_duality`); C-SIDEBITS (codebook cost excluded); frustration index (on B06); C-PREFIX; C-ASSOC; C-FWDDIFF (first add `lt_irrefl`, `lt_trans`, `natQ`, `qpow` to Omega's Q); Minkowski repair and adjoint probing (61–63 decls each, split); toric CW surfaces (on WdpBatch2); DFA separated words; sorting networks with the 0-1 principle (Bool checker plus soundness); carrier transport vs acceptance; reserve sign bit; phase-loss collision; twisted transport (on ReggeBianchi). Last, low value: C-PLANAR, cut census 2^(n−2), small Ramsey thresholds, five-qubit distance.

### Wave D: ledgers and operational checks

- **Three dated ledgers** (LGGR, CW, PFP). PFP rows are tagged "historical/performed" wherever a checker was not rerun at 8050c66.
- **`reporting_rules.md`:** a single file merging PFP-07#3, PFP-10#2 and PFP-43#3.
- **Operational checks**, labelled operational, never formal:
  - DAG claim-scope vs receipt (PFP-07#2)
  - environment-wide axiom census (PFP-43#1)
  - gate mutation controls (PFP-18#2)
  - mutation census and probe battery (PFP-34#1, PFP-38#1)
- **One MSS evidence ledger** in place of three (PFP-29#1, PFP-33#1, PFP-38#0). It extends the `level_NN.md` evidence_grades and does not attach to DER-73.

## 4. Errors, overclaims and false OPEN cells

### Omega side (fixed by A02, A07, A10 and B12)

- `ProjectionObstruction.DualWitness.weak_duality_bound` is h→h. `DualWitnessCertificateCore.weak_duality` is a supplied field, so TFQ-0326 rests on an assumption. A02 discharges it.
- `CurvedDerivation.delta2_delta1_eq_commutator_core` takes the unfolded goal as `h_cancel`. Even so, TFQ-0608 is marked LEAN4_AND_PYTHON_VERIFIED. TFQ-0608's statement also conflates the Regge metric deficit with the additive cochain obstruction, against the OBL-R03 split in DER-53. A07 fixes the proof gap.
- TFQ-0601 states δ₂K = 0 without citing TFQ-0682 ReggeBianchi, which proves it on Int.
- DER-51's title calls C¹/im d₀ "H¹". `Obstruction.lean` defines that space as Q1, and H1 as ker κ.
- DER-47 claims "rooted spanning-tree gauge normalization, fundamental chords". `RootGaugeNormalization.lean` is a root-star gauge on complete tables, with no notion of tree or chord.
- The `WdpBatch2.rp2_delta1_double_right_inverse` docstring says H²(RP²;Z) = 0. That is false: the group is Z/2, and the right inverse exists only over Q. Separately, no theorem ties `rp2TotalBoundary` to `rp2Delta1Table`.
- IMG-05 speaks of "dimension-6 obstructions". Whether 4 MUBs exist in d=6 is an open problem.
- `WdpBatch7.readingFMu1Classes := 5` is a declared constant, proved by rfl.
- `ToricSyndromeCorrespondence.commutation_quotient_dimension` is only the arithmetic (2L²+2)−(2L²−2) = 4. Ranks are decided only for L = 3.

### Legacy, vacuous or mislabelled results

- **LGGR:** `false_green_*` proves only 0 < k·ε and |ε| ≤ τ (witness must be proved fresh); AF-03 is vacuous; `raw` path composition has no G1 hypothesis; LggrVIII has 142 theorems against "80 proofs" in the docs, mostly literal benchmark audits; CF/N_min values are hard-coded in Lean and Python.
- **CW:** all 656 Bell and 161 paper-001 theorems use Mathlib and Classical; `policy_iff_fibers` and `PrefixBounds` use `Classical.choice`; `RsiImpossible` asynchronous/rewired corollaries never model delay; "CF = Φ_w/2" is false (two PR boxes: CF 1, L1 4); `goal_dag` lists withdrawn rounds as completed; "Anomalon IS the Omega Engine" is an ownership claim.
- **PFP checkers:** the historical Genesis verifier always returns true (75/75 false accepts); `detectors.py:321` and `exact_math.py` raise NameError, so every red detector verdict and every Φ₁/Γ₂/Hodge path crashes at 8050c66; C055 max-sense checkers reject a valid dual; C045/C046 accept any refusal.
- **PFP statements:** TowerZeta/ShadowBoundary carry no zeta or RH content; `land_cycle_witness` "nearest" is not unique; the `l1_sparse_landing` support bound fails on the uniform 3-cycle; k23 "6 or 9/2" is refuted (atlas plan_qp_6); C041 Fin 11 label is wrong (5² ≡ 3); the WF10 H¹ torsion remark is vacuous; the obligations register cites SG_L0..L10 declarations that exist nowhere; the Hubbard dimer "not stoquastic" is doubtful; the QDDC formula ω + dα + [H,ω] is not Hermitian; 86/108 v2 certificates record carrier commit null; `qlevels.py` widens axioms to `Classical.choice`.

### False or misleading OPEN cells

- **CW charged bounded horizon:** the source is rightly [OPEN] pending a core re-proof; the mapper called it proved. B05 closes it.
- **FOC-006-C18:** typed [OPEN] while its status column reads DISCHARGED.
- **PFP "OPEN_OBSTRUCTION" for certified torsion:** this is certified, not open.
- **CW-04 all-task-deficiency:** open, and must not be listed as refuted.
- **G07 "width ≤ 11":** correctly OPEN, but it rests on a 3617-case census and must not be promoted.
- **MUB(6) > 3:** stays open. The HP_MATH_005/006 "exclude a fourth MUB" claim is an overclaim.

## 5. REFERENCE only, and the composition of PFP

**Keep as REFERENCE only:**
- **Mathlib-based estates as whole libraries.** This covers CW Bell (656 theorems), CW 001, PFP Qddc and CurvatureCochain, and LGGR V. Only the core-only pieces planned above are reconstructed. Strong dualities, Tsirelson, Born and trace-norm, and the integral Fine theorem go in ledger rows with their admissions.
- **Archival copies** in `research/recovered_sources/.../anomalon` and `atlas/.../local_green_global_red`: prior art, not integration.
- **Byte-identical relocations** (PFP-15 = LGGR 003/004; PFP-33 v2 engine; PFP-35/36/37 tower_research payload): counting them again would double-count.
- **Institutional, governance and LLM-harness prose** (CW 002/004–006, PFP EIS/PCIV/operad skills, swarm and steering pilots): operational or performed, no formal content.
- **Physics and number theory** (anomalies beyond abelian n<5, Batyrev, Verlinde, GV invariants, Cremmer–Julia, MUB(6)): external theorems or open problems.
- **PFP `level_engine` payload** (108 challenges; 52 generated Lean modules re-decide literal fixtures): ledger only, except C-ASSOC and C-FWDDIFF.

**Composition of PFP.** The catalog lists 28,137 non-Rust files (928 MB), plus 4,124 Rust files excluded.

| Share | What it is |
|---|---|
| 56.6% of files, 55% of bytes | Generated workflow and receipt data: YAML/JSON request, response, reservation, test_spec, expect, mutation, evidence and receipt files. `workflows/` alone holds 12,380 files (44%), of which `workflows/tasks` has 6,563. A further 3.2% is generated prose (RESTATEMENT, TASK and transcript notes), so about 60% in total. |
| about 21% | Python harness and adapter code, plus tests. |
| about 9% | Hand-written prose: papers, education and wiki. |
| 20% of bytes | Media and build artefacts. |
| 1.6% of files | Lean (462 files), mostly copies and generated fixtures. |

Of PFP's 1,630 mapped results, 254 (16%) are worth reconstructing in Lean and 42 as checks; 147 code slices survive verification before dedupe, many overlapping. By file count roughly 98% of PFP is workflow, harness or presentation material and about 2% carries new mathematics.
