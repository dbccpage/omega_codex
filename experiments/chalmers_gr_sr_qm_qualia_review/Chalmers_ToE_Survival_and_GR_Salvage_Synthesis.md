# Chalmers ToE Unification Program — Multi-Provider Survival Audit, 61/79-Node DAG Triage, and Constructive Lean 4.33.0 Salvage Synthesis (`WF-CHALMERS-SURVIVAL-AUDIT`)

**Date:** 2026-11-25  
**Workflow ID:** `WF-CHALMERS-SURVIVAL-AUDIT`  
**Authorized Objective:** Execute a multi-provider parallel derivation blast across 11 frontier reasoning models (`gpt-6.2-astra`, `gpt-6.2-sol`, `fugu-ultra-v2.0`, `fugu-max`, and 7 NVIDIA models including `nvidia/nemotron-3-ultra-550b-a55b`, `nvidia/nemotron-3.5-super-vl-120b-a12b`, `nvidia/nemotron-3-nano-omni-30b-a3b-reasoning`, `minimaxai/minimax-m3.1-flash`, `moonshotai/kimi-k3.1-pro`, `mistralai/mistral-large-4-1t-a52b`, `z-ai/glm-5.3-flash`), synthesize and verify the constructive Lean `4.33.0` core derivation modules (`set_option autoImplicit false`, zero Mathlib, zero `Classical.choice`, zero `sorry`, `#print axioms` within `{propext, Quot.sound}`), repair the mainline `DER-16574` subtype-escape and coordinate-free detector covariance defect, and triage all 61 Section 6.2 dependency-cone nodes plus 18 supplemental intake/ledger nodes to determine how the Chalmers Theory-of-Everything (ToE) unification program survives.

---

## 1. Executive Survival Verdict (Provisional Research Disposition: Two-Tier `Outcome S2`; Exact Path to `Outcome S1`)

Across independent evaluations by `gpt-6.2-astra` (`56,778` chars on `PKT_D4`), `gpt-6.2-sol` (`50,561` chars on `PKT_D4`), `fugu-ultra-v2.0` (`43,753` chars on `PKT_D4`, `18,666` chars on `PKT_D2`, `19,000` chars on `U8`, `10,732` chars on `U2`), `fugu-max` (`23,500` chars on `PKT_D4`), and the NVIDIA reasoning fleet (`nemotron-3-ultra-550b-a55b`, `nemotron-3.5-super-vl-120b-a12b`, `nemotron-3-nano-omni-30b-a3b-reasoning`, `minimax-m3.1-flash`), all models converged on the same structural and mathematical diagnosis:

1. **Why the Pre-Audit Snapshot Did Not Yet Support `Outcome S1` (Strong Dynamical & Perspectival Unification):**
   - In the pre-audit snapshot, `ChalmersCoreBridge` (`DER-16575`, `lean4/WitnessedDifference/ChalmersCoreBridge.lean`) bundled the four-projection core bridge wrapper, and `CechToHolonomyBridge` (`DER-16576`, `lean4/WitnessedDifference/CechToHolonomyBridge.lean`) formalized C5 $\mathbb{Z}_2$ Čech contextuality, the CH-07 19-sector $\mathbb{Q}(\sqrt{2})$ cocycle, and $S_3$ tidal holonomy, yet the sector constructions still lacked a single shared 4D Lorentzian interval table driving all four sectors simultaneously and lacked a coupled matter-geometry backreaction equation.
   - In `DER-16574` (`lean4/WitnessedDifference/MetricInducedReggeHolonomy.lean`), the legacy `MetricSimplexArmLoop.regauge` function wrote `assignedOverride := some (regaugeHolonomy M g)`, which violated `validPyth` (`M.assignedOverride = none`) for every gauge transformation—even the identity—and showed detector invariance only under `stabilizesE2`.
   - In `DER-16577` (`lean4/WitnessedDifference/DyadicEncounterHandover.lean`), the independent dark-copy bits (`darkA`, `darkB`) demonstrated that any third-person public trace (`q_pub`, `q_sealed`) is invariant under first-person presence flips unless explicit `FirstPersonEncounterTerms` (`OWE-117`) are supplied.

2. **What This Multi-Provider Derivation Blast Newly Constructed and Checked in Lean `4.33.0` (`EXIT=0`, Zero `sorry`, Zero `Classical.choice`):**
   - **Mainline `DER-16574` Subtype-Preserving Covariant Regauging Repair** ([`MetricInducedReggeHolonomy.lean`](../../lean4/WitnessedDifference/MetricInducedReggeHolonomy.lean) + [`test_chalmers_path1_path2_mainline.rs`](../../code/rust/src/checks/checks_g07/tests/test_chalmers_path1_path2_mainline.rs)):
     - Formalizes `MetricSimplexArmLoop.legacy_regauge_escapes_validPyth` (exposing the `assignedOverride = some ...` escape) and constructs `CovariantMetricLoop` with `So4Q.detector_invariance`, `CovariantMetricLoop.validPyth_regaugeCovariant`, `CovariantMetricLoop.inducedPPlus_regaugeCovariant`, and `CovariantMetricLoop.ofBase_pPlus_eq`—establishing coordinate-free detector readout invariance $\langle G v \mid (G R G^T) (G v) \rangle = \langle v \mid R v \rangle$ across **all** $G \in \mathrm{SO}(4, \mathbb{Q})$ without `stabilizesE2` while remaining strictly inside `validPyth`.
   - **Module 1 — Shared 1+3 Simplicial Cauchy Sandwich, Cover-Compatible Spin(2) Lift, 1-Bit Sheet Memory, and Proper Non-Cartesian Joint Image** ([`JointLorentzianCausalSpinor.lean`](lean4/JointLorentzianCausalSpinor.lean)):
     - Formalizes a single shared 1+3 simplicial squared-interval table `lSq : Vertex → Vertex → Q` over 6 base tetrahedra extruded into 24 pentachora (`cell`), checking table symmetry/zero-diagonal (`isSymmetricZeroDiagB`), vertical worldline proper-time (`hasTimelikeTracksB`), 3-minor spatial slice positivity (`isSpacelikeSliceB`), exact `(3, 1)` Sylvester inertia across all 24 4D pentachora (`hasLorentzianCellsB`, rejecting the hostile `(2, 2)` table `tampered22` via `tampered_2_2_rejected`), and 6-sector hinge holonomy (`starB`, `turn`) from one table.
     - Establishes in this model `tilt_receipt` (non-uniform lapse keeps vertical tracks timelike while tilting an upper spatial edge to `lSq = -3`, falsifying slice spacelikeness), `spin_obstruction` and `lift_receipt` (the 6-sector vector half-turn `(-1, 0)` has period 2 in $\mathrm{SO}(4, \mathbb{Q})$, whereas both $\mathrm{Spin}(2)$ lifts $(0, \pm 1)$ have order 4), a cover-compatible order-4 transition `traverseSpin` on `Spin2LiftState` (`stepLift_covers_turn`, `cover_spinAmp`, `spinAmp_traverseSpin`, `traverseSpin_order4`, `spin_traversal_readouts` returning quadratic readouts `[4, 2, 0, 2, 4]`), `one_bit_lower_bound` and `one_bit_upper_bound` (1-bit persistent sheet memory is necessary and sufficient for report descent over `qBaseVec`), and `proper_image` (the joint image in $\mathrm{SR} \times \mathrm{GR} \times \mathrm{QM}$ is a strictly proper subset of the Cartesian product of marginals, excluding the marginal-admissible triple `⟨1, negP, 4⟩`).
   - **Module 2 — Direct-Sum Wheeler–DeWitt (`C^1 ⊕ C^0`) Dual Certificate & Inhabited Coupled Matter-Geometry Equilibrium** ([`JointConstraintResidual.lean`](lean4/JointConstraintResidual.lean)):
     - Establishes in this model `naive_wdw_hamiltonian_blind_spot` and `naive_phi` (folding scalar Hamiltonian violation $H_\perp \in C^0$ into $\omega = p + d_0 H_\perp$ allows gauge translation $a \mapsto a + H_\perp$ to erase $H_\perp$ altogether).
     - Establishes in this model `joint_phi`, `direct_sum_wdw_dual_cert`, and `sharp_receipt` on $\Omega_{\mathrm{joint}} = (p, H) \in C^1 \oplus C^0$ with $D_{\mathrm{joint}}(\alpha) = (d_0 \alpha, 0)$, checking exact $\ell^1$ quotient minima via rational/integer dual witnesses $(y, z)$ with $d_0^T y = 0, \|y\|_\infty \le k, \|z\|_\infty \le k$.
     - Establishes in this model the unit-grid odd-source non-existence witness `f01` ($\neg \exists n : \mathbb{Z}, 2n - 1 = 0$) alongside the cleared half-grid (`D = 2`) coupled quadratic action `action8 x u w = 2*x^2 + u^2 + (w-u)^2 - 2*x*u`, establishing `first_variation` and the inhabited curved equilibrium `curved_equilibrium` at $(x, u, w) = (1, 2, 3)$ with nonzero matter stress `stressEnergy u = -2 ≠ 0`, nonzero hinge deficit `deficit x 0 = 1 ≠ 0`, discrete Bianchi closure `d2 (deficit x) = 0`, and zero direct-sum WDW residual.
   - **Module 3 — Truncated 3-Skeleton Non-Abelian Incidence Cochain DGA (Homogeneous Fiber Prototype Related to `OWE-3042`–`OWE-3054`), Sorkin $I_3 = 0$, and Causal-Poset Walk Holonomy Functor** ([`CausalPresheafReadout.lean`](lean4/CausalPresheafReadout.lean)):
     - Formalizes a truncated 3-skeleton (degrees `0`–`3`) non-abelian cochain differential graded algebra over an arbitrary strict causal poset (`Pos`) with homogeneous `Bool → Bool → Int` ($2 \times 2$ integer matrix) fiber (`M`): $b^2 = 0$ (`b_sq_zero`), cup associativity (`cup_assoc`), graded Leibniz rule (`b_leibniz`), covariant curvature commutator $D_a^2 x = F_a \smile x - x \smile F_a$ (`covariant_sq_eq_comm_curvature`), discrete Bianchi identity $D_a F_a = 0$ (`bianchi_identity`), triangle transport defect (`triangle_defect`), and the concrete non-abelian flat-$b$ witness `ex` where $b(\mathrm{lin}(\mathrm{ex})) = 0$ yet $F(\mathrm{ex}) = a \smile a \neq 0$ (`ex_closed`, `ex_receipt`, `ex_nonflat`). This truncated homogeneous prototype leaves `OWE-3042` (`AllDegreeCurvature.lean`, all-degree parity DGA) and `OWE-3054` (`HeterogeneousIncidence.lean`, heterogeneous endpoint-Hom cochains) as `OPEN_PROOF_OBLIGATION`.
     - Formalizes the Gaussian-integer decoherence functional `deco`, two-slit cross term `interference_two`, Sorkin grade-2 identity $I_3(A, B, C) = 0$ (`sorkin`), and the typed endpoint causal-poset walk functor `readW` (`read_cat`, `hol_tensor`, `hol_boundary_zero`, `hol_gauge`, `normal_form`) whose gauge-invariant loop class `hol s` directly controls the two-arm interference cross term $I_2 = \pm 2 \neq 0$ (`class_controls_cross_term`, `cross_nonzero`).
   - **Module 4 — Formal `Fork C` Non-Circular Independence Meta-Theorem (`CH-11` / `UM-07` / `OWE-117`)** ([`ForkCNonCircularIndependence.lean`](lean4/ForkCNonCircularIndependence.lean)):
     - Establishes in this model by structural induction on `BridgeExpr` (`no_premise_factors`, `no_premise_grounded`) that any `NonCircularTerms` candidate with `bridgePremiseSupplied = false` factors strictly through `pubTrace : Pi → Trace` and is `ThirdPersonGrounded` (cannot separate `(pi, true)` from `(pi, false)`).
     - Formalizes `separator_requires_terms` and `forkC`: when the two-state comparator is excluded (`¬ c.expr.UsesComparator`), any candidate that separates `(pi, true)` from `(pi, false)` must have `bridgePremiseSupplied = true` and supply an explicit `FirstPersonEncounterTerms` witness `t` that separates `(pi, true)` from `(pi, false)` while `pubTrace pi` is held fixed (`ExplicitTermsContrast`).

3. **Provisional Research Disposition (`Outcome S2` Across Unpromoted Exploratory Prototypes; Two-Tier Program Architecture):**
   - These four experimental Lean `4.33.0` modules reside in `experiments/chalmers_gr_sr_qm_qualia_review/lean4/` as unpromoted research prototypes; they are not yet promoted into `lean4/WitnessedDifference/` or certified in the live derivation DAG (where only `MetricInducedReggeHolonomy.lean` is promoted and bound to `DER-16574`).
   - **Tier I (Coupled Finite Physics Core):** Upgraded in prototype form across three constructive Lean `4.33.0` engines (`JointLorentzianCausalSpinor.lean`, `JointConstraintResidual.lean`, `CausalPresheafReadout.lean`) alongside the mainline `MetricInducedReggeHolonomy.lean` covariant-detector repair.
   - **Tier II (Bounded-Observer Epistemology & Encounter Terms):** Governed by `ForkCNonCircularIndependence.lean`, which shows in this model that third-person physical/behavioral closure leaves the constitutive presence contrast independent (`Fork C`) unless explicit first-person encounter `Terms` (`OWE-117`) are supplied.

---

## 2. Multi-Provider Parallel Blast Summary & Ledger (`76` Non-Empty Outputs Across 11 Models)

Raw outputs, prompts, token counts, latency logs, and budget tracking were written as local untracked run artifacts (not committed to git):
- Macro-Packets (`PKT_D1`..`PKT_D4`, 44 dispatches, 28 non-empty raw outputs): `survival_blast_runs/blast_status.json`
- Surgical Micro-Shards (`U1`..`U8`, 88 dispatches, 48 non-empty raw outputs): `micro_shard_runs/micro_shard_status.json`
- OpenAI Spend Ledger: `micro_shard_runs/openai_budget_ledger.json` — **`$4.30` spent on micro-shards (`4,295,580` micro-USD) + `~$3.10` on macro-packets = `~$7.40` total OpenAI spend**, well below the `$50–$100` notification threshold.

| Provider / Model | Macro-Packets (`PKT_D1`–`PKT_D4`) | Micro-Shards (`U1`–`U8`) | Key Contributions Harvested |
|---|---|---|---|
| **OpenAI `gpt-6.2-astra`** | **4/4 completed** (`15.3k`, `15.7k`, `19.2k`, `56.8k` chars) | **8/8 completed** (`8.8k`–`12.9k` chars each) | Complete zero-`sorry` Lean 4.33.0 modules for `PKT_D1`..`PKT_D3` and `U1`..`U8`, plus the 56.8k-char 61+18 node `PKT_D4` audit and CDDL packet spec. |
| **OpenAI `gpt-6.2-sol`** | **4/4 succeeded** (`16.6k`, `6.8k`, `13.1k`, `50.6k` chars) | **8/8 completed** (`7.7k`–`15.2k` chars each) | Constructive `BridgeExpr` induction for `U8` (`ForkCNonCircularIndependence.lean`), 1-bit sheet memory lower/upper bounds (`U2`), and 62-node `PKT_D4` triage. |
| **Sakana `fugu-ultra-v2.0`** | **3/4 completed** (`18.7k` on `PKT_D2`, `9.4k` on `PKT_D3`, `43.8k` on `PKT_D4`) | **`U2` (`10.7k` chars) & `U8` (`19.0k` chars) completed** | 745-line zero-`sorry` Lean 4.33.0 module for `PKT_D2`, graded cup commutator witness for `PKT_D3`, 43.8k-char `PKT_D4` synthesis, and `U2`/`U8` proofs. |
| **Sakana `fugu-max`** | **4/4 returned** (`4.3k` completed on `PKT_D1`, `23.5k` on `PKT_D4`) | **4/8 completed** (`U2`, `U4`, `U5`, `U8`) | Fast Lean 4 prototypes for `PKT_D1`, `U2`, `U4`, `U5`, `U8` and 58-node `PKT_D4` triage table. |
| **NVIDIA `nvidia/nemotron-3-ultra-550b-a55b`** | **3/4 succeeded** (`22.1k` on `PKT_D1`, `23.1k` on `PKT_D3`, `24.1k` on `PKT_D4`) | **6/8 completed** (`U1`, `U2`, `U3`, `U5`, `U7`, `U8`) | Full 25k-char `U1` regauge derivation, 32.9k-char `U5` coupled equilibrium derivation, and 24.1k-char `PKT_D4` triage. |
| **NVIDIA `nvidia/nemotron-3.5-super-vl-120b-a12b`** | **4/4 succeeded** (`24.3k`–`27.8k` chars each) | **8/8 completed** (`18.4k`–`38.4k` chars each) | Complete 12/12 sweep across every macro-packet and micro-shard with independent symbolic checks. |
| **NVIDIA `nvidia/nemotron-3-nano-omni-30b-a3b-reasoning`** | **4/4 succeeded** (`23.1k`–`28.0k` chars each) | **8/8 completed** (`16.7k`–`27.5k` chars each) | Complete 12/12 sweep across every macro-packet and micro-shard; fast chain-of-thought verification of matrix and cochain identities. |
| **NVIDIA `minimaxai/minimax-m3.1-flash`** | **2/4 succeeded** (`29.5k` on `PKT_D2`, `31.9k` on `PKT_D4`) | — | Detailed 31.9k-char `PKT_D4` survival analysis and 29.5k-char `PKT_D2` variational derivation. |

---

## 3. Stage 0 — Surgical DAG Truthfulness, Bucket Splits, and Manuscript Repairs (`F01`–`F05`)

### 3.1 Surgical Edge Repairs (`dag/derivation_dag.json`)

| Target Node | Spurious `derives` Edges to Remove | Declaration-Bound Replacement / Provenance Rule | Hostile Edge Mimic Falsifier |
|---|---|---|---|
| `DER-16573` (`ValidTimelikeJunction.lean`) | `derives(DER-16565, DER-16573)` (`inv_one_sub_div` rational inversion) | Bind only to consumed declarations: `DER-16570` (`Reasoning.EncounterClocks`, consumed via `encounter_clocks_uv_calibration_bridge`), `DER-14700` (if Lorentzian interval invariance declarations are imported), and `DER-14701` (`contextualizes` for `S3` loop holonomy unless directly imported). | Inject a synthetic node titled `"Timelike Junction Dark Copy"` whose theorem statement is `1 + 1 = 2`; declaration-fingerprint auditing must reject the `derives` edge. |
| `DER-16575` (`ChalmersCoreBridge.lean`) | `derives(DER-16565, DER-16575)`, `derives(DER-16566, DER-16575)`, `derives(DER-16568, DER-16575)`, `derives(DER-16569, DER-16575)` (`sumAbs`, `sumAbs_append`, `sumAbs_replicate`) | Bind `DER-13002` (report-descent obstruction), `DER-15009` (five-sector `N2` anti-collapse), `DER-16571` (`AuthenticatedEncounterWitness`, `contextualizes` or `derives` by declaration), and `DER-16573` (`ValidTimelikeJunction`). Never add a backward cycle `DER-16577 → DER-16575`. | Re-insert `DER-16566 → DER-16575` with valid DAG acyclicity; semantic declaration-use checker must reject. |
| `DER-16574` (`MetricInducedReggeHolonomy.lean`) | Synchronize `holds_on` array in `dag/derivation_dag.json` with the 6 module-header `Terms` (`metric_simplex_edge_table_terms` on `OWE-10709`, keeping `simplicial_metric_edge_terms` on `IMG-08`) | Set `DER-16574.holds_on` to `["S0_lean_core_host", "metric_simplex_edge_table_terms", "lorentzian_interval_terms", "pythagorean_normal_rotation_terms", "hinge_orientation_gluing_terms", "clock_phase_calibration_terms"]`. | Drop `clock_phase_calibration_terms` or `pythagorean_normal_rotation_terms` from `DER-16574.holds_on`; header-to-DAG set-equality check must fail. |

### 3.2 Honest Bucket Splits (`OWE-10701`, `OWE-10705`, `OWE-10706`, `OWE-11004`)

| Broad Parent Bucket | Narrow Discharged Scope (Retained on Finite Receipt) | Newly Split Open Proof Obligation (`OPEN_PROOF_OBLIGATION`) | Dropped-Term / Empty-Subtype Falsifier |
|---|---|---|---|
| `OWE-10701` | Radical-free polynomial Schläfli identity ($d=3,4$) and origin stellar-subdivision stiffness (`DER-15011`). | `OWE-10701-GEOMETRIC-ROOT-BRANCH`: oriented nondegenerate geometric square-root branches, active simplex Lorentzian signature, and boundary variation consistency. | Squared polynomial identity remains true on the negative/wrong square-root branch. |
| `OWE-10705` | Passive metric-to-holonomy and cleared half-grid (`D=2`) 3-variable quadratic equilibrium (`DER-16574` + `JointConstraintResidual.curved_equilibrium`). | `OWE-10705-BACKREACTION`: 4D simplicial Regge-plus-matter stationary action with interior hinge variations balanced by nonzero matter stress-energy on a shared Lorentzian complex. | Set matter action independent of `lSq`; passive holonomy tests stay green while geometric variation is unsourced. |
| `OWE-10706` | Finite dyadic curvature regulator and bad-aspect-ratio non-convergence witness (`DER-16578`). | `OWE-10706-LORENTZIAN-CONTINUUM`: shape-regular Lorentzian refinement family, comparison maps across mesh depths, and continuum PDE error control. | Single-mesh finite check passes on a degenerating aspect-ratio family. |
| `OWE-11004` | Authenticated finite testimony refinement (`DER-16571`) and 2-bit dyadic handover capacity (`DER-16577`). | `OWE-11004-CONSTITUTIVE-PRESENCE`: constitutive presence bridge or scoped `Fork C` independence boundary explicitly recording `OWE-117` (`FirstPersonEncounterTerms`). | Publicly identical dark copy (`darkA`/`darkB` flipped) passes all third-person and sealed testimony checks. |

### 3.3 Manuscript & Standalone Mirror Repairs (`F01`–`F05`)

| Defect ID | Target File / Claim | Surgical Repair | Verification / Red-Test Check |
|---|---|---|---|
| `F01` | `SD-06B` ([`paper.md`](../chalmers/paper.md), [`paper_claim_ledger.md`](../chalmers/paper_claim_ledger.md)) | State fixed-denominator equilibrium existence `Terms` explicitly; distinguish stationary properties of an inhabited equilibrium (`JointConstraintResidual.curved_equilibrium` at `D=2`) from unit-grid odd-source non-existence (`JointConstraintResidual.f01` at `D=1`). | `JointConstraintResidual.f01` (`¬ ∃ n : Int, 2 * n - 1 = 0`) vs. `curved_equilibrium` (`(x,u,w) = (1,2,3)`). |
| `F02` | `SD-08B` ([`paper.md`](../chalmers/paper.md)) | Include `FlatBoard` (zero plaquette defect) in `SD-08B`; contractibility of a $2 \times 2$ board alone does not trivialize a non-flat connection. | `CausalPresheafReadout.ex_nonflat`: $F(\mathrm{ex}) \neq 0$ on the contractible 3-chain $0 < 1 < 2$. |
| `F03` | `CH-03`, `CH-04`, `SD-02A` ([`paper_claim_ledger.md`](../chalmers/paper_claim_ledger.md)) | Narrow `LEAN4_CHECKED` scope to the proved projective $Z/X$ measurement, 4-state commutator proxy, and 5-angle pentagram (`MUB6.lean`), or split the broader POVM/CPTP/6th-angle claims into `OPEN_PROOF_OBLIGATION` rows. | Reject any claim-ledger matcher binding a 1-fixture theorem to an unrestricted quantifier. |
| `F04` | `srWitnessB` / `UM-06A` ([`ManyShadowsUnifiedCarrier.lean`](../chalmers/lean4/ManyShadowsUnifiedCarrier.lean#L54), [`drop_sr_causal_collapses_proper_time_asymmetry`](../chalmers/lean4/ManyShadowsUnifiedCarrier.lean#L224), [`valid_timelike_sr_factors`](../chalmers/lean4/ManyShadowsUnifiedCarrier.lean#L284), [`paper_claim_ledger.md`](../chalmers/paper_claim_ledger.md#L58)) | Preserve `srWitnessB` (`(65, -25, 52)` with `srWitnessB.holdLeg.validTimelike = false`) as the intentionally invalid unchecked stored-record counterexample used by `drop_sr_causal_collapses_proper_time_asymmetry`, and retain `valid_timelike_sr_factors` as its scope boundary ($\operatorname{Valid}(a)\land\operatorname{Valid}(b)\land q_{\mathrm{SR}}(a)=q_{\mathrm{SR}}(b)\implies\Delta\tau(a)=\Delta\tau(b)$). Introduce any valid closing physical-junction example using `(65, \pm 39, 52)` or `(65, \mp 25, 60)` from mainline `ValidTimelikeJunction.lean` as a separate fixture and claim rather than an in-place replacement of `srWitnessB`. | `ManyShadowsUnifiedCarrier.valid_timelike_sr_factors` (`LEAN4_CHECKED`); `TimelikeArmLeg::try_new(65, -25, 52)` returns `Err(TransportError::Kinematic)` in `test_chalmers_path1_path2_mainline.rs`. |
| `F05` | Theorem / Test / Live-Trial Census ([`README.md`](../chalmers/README.md), [`paper_claim_ledger.md`](../chalmers/paper_claim_ledger.md)) | Report theorem declarations, checked claim rows, Rust tests, and performed live empirical trials (`0` for `CH-01`, `QP-03`, `SD-04B`, `GR-08`) separately from a single parsed manifest. | Automated count assertion on declaration tokens vs. published table totals. |

---

## 4. Stage 1 & Stage 3 — Newly Verified Constructive Lean `4.33.0` Modules & Mainline `DER-16574` Repair

All five Lean `4.33.0` modules below were compiled and verified with `lake env lean` / `lake build` (`EXIT=0`, zero warnings, zero `sorry`, zero `Classical.choice`, `#print axioms` strictly within `{propext, Quot.sound}`):

### 4.1 Mainline `DER-16574` Repair: `lean4/WitnessedDifference/MetricInducedReggeHolonomy.lean`

- **File:** [`lean4/WitnessedDifference/MetricInducedReggeHolonomy.lean`](../../lean4/WitnessedDifference/MetricInducedReggeHolonomy.lean#L244-L303) & [`lines 1050–1112`](../../lean4/WitnessedDifference/MetricInducedReggeHolonomy.lean#L1050-L1112)
- **Rust Integration Test:** [`code/rust/src/checks/checks_g07/tests/test_chalmers_path1_path2_mainline.rs`](../../code/rust/src/checks/checks_g07/tests/test_chalmers_path1_path2_mainline.rs#L124-L157) & [`lines 580–615`](../../code/rust/src/checks/checks_g07/tests/test_chalmers_path1_path2_mainline.rs#L580-L615) (`3 passed; 0 failed`)
- **Verified Theorems & `#print axioms` Footprint:**
  - `So4Q.detector_invariance` (`[propext, Quot.sound]`):
    $$\forall G, R \in \mathrm{SO}(4, \mathbb{Q}),\ \forall v \in \mathbb{Q}^4,\quad \langle G v \mid (G R G^T)(G v) \rangle = \langle v \mid R v \rangle$$
  - `MetricSimplexArmLoop.legacy_regauge_escapes_validPyth` (`[propext]`):
    $$\forall M : \mathrm{MetricSimplexArmLoop},\ \forall g : \mathrm{VertexFrameGauge},\quad \neg (M.\mathrm{regauge}\ g).\mathrm{validPyth}$$
  - `CovariantMetricLoop.validPyth_regaugeCovariant` (`[propext, Quot.sound]`):
    $$\forall C : \mathrm{CovariantMetricLoop},\ \forall g : \mathrm{VertexFrameGauge},\quad C.\mathrm{validPyth} \to (C.\mathrm{regaugeCovariant}\ g).\mathrm{validPyth}$$
  - `CovariantMetricLoop.inducedPPlus_regaugeCovariant` (`[propext, Quot.sound]`):
    $$\forall C : \mathrm{CovariantMetricLoop},\ \forall g : \mathrm{VertexFrameGauge},\quad (C.\mathrm{regaugeCovariant}\ g).\mathrm{inducedPPlusNum4} = C.\mathrm{inducedPPlusNum4}$$
  - `CovariantMetricLoop.ofBase_pPlus_eq` (`[propext, Quot.sound]`):
    $$\forall M : \mathrm{MetricSimplexArmLoop},\quad (\mathrm{CovariantMetricLoop.mk}\ M\ []\ e_2).\mathrm{inducedPPlusNum4} = \mathrm{inducedPPlusNum4}\ M$$

### 4.2 Module 1: `experiments/chalmers_gr_sr_qm_qualia_review/lean4/JointLorentzianCausalSpinor.lean`

- **File:** [`experiments/chalmers_gr_sr_qm_qualia_review/lean4/JointLorentzianCausalSpinor.lean`](lean4/JointLorentzianCausalSpinor.lean) (`1025` lines, self-contained constructive rational field `Q`, `EXIT_1=0`)
- **Verified Theorems & `#print axioms` Footprint (`22` theorems):**
  - `mmV` (`[propext, Quot.sound]`): $4 \times 4$ matrix-vector associativity `(A B) x = A (B x)`.
  - `spin_obstruction` & `lift_receipt` (`[propext, Quot.sound]`): Under the double-cover $\mathrm{cover}(s) = s^2$, both lifts $(0, \pm 1)$ of the vector half-turn `negP = (-1, 0)` satisfy $s^2 = (-1, 0) \neq (1, 0)$ and have order 4.
  - `tilt_receipt` (`[propext, Quot.sound]`): `hasTimelikeTracksB tilted = true ∧ tilted.lSq (hi .a) (hi (.rim 0)) = -3 ∧ isSpacelikeSliceB tilted = false`.
  - `finite_certificates`, `tampered_2_2_witness_minors`, `tampered_2_2_rejected`, & `sector_receipt` (`[propext, Quot.sound]`): On `uniform b l`, `isSymmetricZeroDiagB = true`, `hasTimelikeTracksB = true`, `isSpacelikeSliceB = true`, `hasLorentzianCellsB = true` (all 24 pentachora pass exact `(3, 1)` Sylvester inertia via leading principal minors), and `starB = true` with `turn (uniform false false) = (1, 0)` and `turn (uniform true false) = (-1, 0)`. Hostile mutation `tampered22` preserves `isSymmetricZeroDiagB`, `hasTimelikeTracksB`, `isSpacelikeSliceB`, and `starB` yet yields cell `(0, 1)` leading minors `(4, -8, -14, 8)` (signature `(2, 2)`), rejecting `tampered22Loop.validPyth`.
  - `legacy_regauge_always_invalid`, `validPyth_regauge`, `covariant_readout`, `leg_receipt`, `recombiner_receipt` (`[propext, Quot.sound]`).
  - `proper_image` (`[propext, Quot.sound]`):
    $$(\forall o,\ \mathrm{Im}(\mathrm{obs})\ o \to \mathrm{marginal}\ o) \;\land\; (\exists o,\ \mathrm{marginal}\ o \land \neg \mathrm{Im}(\mathrm{obs})\ o)$$
    witnessed by `o = ⟨1, (-1, 0), 4⟩`.
  - `stepLift_covers_turn`, `cover_spinAmp`, `spinAmp_traverseSpin` (`[propext, Quot.sound]`), `traverseSpin_order4` (no axioms), `traverseSpin_twice_not_id`, `spin_traversal_readouts`, `one_bit_lower_bound`, `one_bit_upper_bound` (`[propext, Quot.sound]`): `traverseSpin` on `Spin2LiftState` acts by multiplication with `stepLift x.star` covering `turn (starLoop x.star)`, has exact order 4 on `.equilateral` with quadratic readouts `[4, 2, 0, 2, 4]`, and requires/uses 1 sheet bit to resolve the `qBaseVec` base-vector collision.

### 4.3 Module 2: `experiments/chalmers_gr_sr_qm_qualia_review/lean4/JointConstraintResidual.lean`

- **File:** [`experiments/chalmers_gr_sr_qm_qualia_review/lean4/JointConstraintResidual.lean`](lean4/JointConstraintResidual.lean) (`332` lines, `EXIT_2=0`)
- **Verified Theorems & `#print axioms` Footprint:**
  - `naive_wdw_hamiltonian_blind_spot` & `naive_phi` (`[propext, Quot.sound]`):
    $$\mathrm{IsPhi}(\mathrm{edgeCost}\ g\ (p + d_0 H))\ m \;\leftrightarrow\; \mathrm{IsPhi}(\mathrm{edgeCost}\ g\ p)\ m$$
  - `joint_residual` & `joint_phi` (`[propext, Quot.sound]`):
    $$\mathrm{IsPhi}(\mathrm{jointCost}\ g\ (p, H))\ (m + \|H\|_1) \;\leftrightarrow\; \mathrm{IsPhi}(\mathrm{edgeCost}\ g\ p)\ m$$
  - `direct_sum_wdw_dual_cert` & `sharp_receipt` (`[propext, Quot.sound]`):
    $$\langle y, p \rangle + \langle z, H \rangle \le k \cdot (\|p - d_0 a\|_1 + \|H\|_1)$$
    whenever $d_0^T y = 0$, $\|y\|_\infty \le k$, $\|z\|_\infty \le k$, with equality certified on `loopG`.
  - `f01` (`[propext, Quot.sound]`): $\neg \exists n : \mathbb{Z},\ 2n - 1 = 0$ (unit-grid odd-source non-existence).
  - `first_variation` & `curved_equilibrium` (`[propext, Quot.sound]`): Central first-variation identities for `action8 x u w = 2*x^2 + u^2 + (w-u)^2 - 2*x*u` and inhabited curved equilibrium at $(x, u, w) = (1, 2, 3)$ satisfying `gradGeom x + stressEnergy u = 0`, `ia x u - ib u w = 0`, `stressEnergy u = -2 ≠ 0`, `deficit x 0 = 1 ≠ 0`, `d2 (deficit x) = 0`, and `IsPhi (jointCost loopG ...) 0`.
  - `hostile_inputs` (`[propext]`): 6 concrete hostile-mimic counterexamples.

### 4.4 Module 3: `experiments/chalmers_gr_sr_qm_qualia_review/lean4/CausalPresheafReadout.lean`

- **File:** [`experiments/chalmers_gr_sr_qm_qualia_review/lean4/CausalPresheafReadout.lean`](lean4/CausalPresheafReadout.lean) (`433` lines, `EXIT_3=0`)
- **Verified Theorems & `#print axioms` Footprint:**
  - **Part 1 (Truncated 3-Skeleton Non-Abelian Cochain DGA with Homogeneous `Bool → Bool → Int` Fiber — Prototype Related to, Not Closing, `OWE-3042`–`OWE-3054`):**
    `b_sq_zero`, `cup_assoc`, `b_leibniz`, `covariant_sq_eq_comm_curvature`, `bianchi_identity`, `triangle_defect`, `ex_closed` (`[propext, Quot.sound]`), and `ex_receipt`, `ex_nonflat` (no axioms). All-degree parity DGA (`OWE-3042` `AllDegreeCurvature.lean`) and heterogeneous endpoint-Hom cochains (`OWE-3054` `HeterogeneousIncidence.lean`) remain open.
  - **Part 2 (Gaussian-Integer Decoherence Functional & Sorkin $I_3 = 0$):**
    `geq` (no axioms), `ker_left`, `ker_right`, `mass_join`, `interference_two`, `sorkin` (`[propext, Quot.sound]`).
  - **Part 3 (Typed Endpoint Causal-Poset Walk Functor & Holonomy-Controlled Cross Term):**
    `bit_assoc` (no axioms), `read_cat` (`[propext]`), `hol_tensor`, `hol_boundary_zero`, `hol_gauge`, `normal_form`, `arm_apart`, `class_controls_cross_term`, `cross_nonzero` (no axioms).

### 4.5 Module 4: `experiments/chalmers_gr_sr_qm_qualia_review/lean4/ForkCNonCircularIndependence.lean`

- **File:** [`experiments/chalmers_gr_sr_qm_qualia_review/lean4/ForkCNonCircularIndependence.lean`](lean4/ForkCNonCircularIndependence.lean) (`244` lines, `EXIT_4=0`)
- **Verified Theorems & `#print axioms` Footprint:**
  - `copies_share_report`, `no_grounded_separator`, `contrasting_verdict_not_grounded`, `no_premise_factors` (**no axioms**).
  - `separator_requires_terms`, `forkC` (`[propext]`):
    $$\forall c : \mathrm{BridgeCandidate}\ \Pi\ \mathrm{Trace},\quad \mathrm{NonCircularTerms}\ c \to$$
    $$\bigl(c.\mathrm{bridgePremiseSupplied} = \mathrm{false} \to \mathrm{ThirdPersonGrounded}\ (c.\mathrm{run}\ \mathrm{pubTrace}\ \mathrm{comp})\bigr) \;\land$$
    $$\bigl(\forall \pi : \Pi,\ \mathrm{SeparatesAt}\ (c.\mathrm{run}\ \mathrm{pubTrace}\ \mathrm{comp})\ \pi \to \mathrm{ExplicitTermsContrast}\ c\ \mathrm{pubTrace}\ \pi\bigr)$$

---

## 5. Stage 2 — Complete 61+18 Node Dependency-Cone Triage (`TIER_1`–`TIER_4`)

Legend:
- **`TIER_1_EXISTENTIAL_GATE` (`T1`):** Required finite mathematical content or falsifier control to certify `Outcome S2` (or test `Outcome S1`).
- **`TIER_2_CONTINUUM_OR_EXTENSION` (`T2`):** Downstream continuum-limit, infinite-completion, or multi-spin extension work that does not block finite cross-sector survival.
- **`TIER_3_IRREDUCIBLE_TERMS_BOUNDARY` (`T3`):** Proved by an existing finite countermodel (`DER-12302`, `DER-12710`, `DER-14700`, `DER-15030`, `DER-16577`, `ForkCNonCircularIndependence.lean`) to be underdetermined by weaker axioms; must remain an explicit `Terms` commitment (`holds_on`) rather than a claimed free theorem.
- **`TIER_4_ORTHOGONAL_ESTATE_WORK` (`T4`):** Orthogonal complexity, thermodynamic, or governance nodes not on the Chalmers SR+GR+QM+Qualia survival critical path.

### 5.1 All 25 Derived Nodes in Section 6.2 (`DER-*`)

| # | Node ID | Title / Role | Assigned Tier | Mathematical Justification & Discriminating Falsifier |
|---:|---|---|---|---|
| 1 | `DER-12302` | `AdditiveReadoutLeavesWeightOpen` | `TIER_3_IRREDUCIBLE_TERMS_BOUNDARY` | Finite additivity and normalization leave non-quadratic readout weights admissible; motivates `mixing_weight_keeping_terms`. |
| 2 | `DER-12310` | `BornWeightFromQuarterTurnAndMixing` | `TIER_1_EXISTENTIAL_GATE` | Finite quadratic weight selector on the amplitude carrier under quarter-turn and mixing `Terms`. |
| 3 | `DER-12710` | `ScaleFreeIncidenceLeavesRulerOpen` | `TIER_3_IRREDUCIBLE_TERMS_BOUNDARY` | Uniform length rescaling preserves incidence while altering dimensionful rulers; motivates explicit calibration `Terms`. |
| 4 | `DER-13002` | `ReportDescentObstruction` | `TIER_1_EXISTENTIAL_GATE` | Core fiber collision rule (`q x = q y ∧ p x ≠ p y → ¬ Descends q p`) used across all four sectors. |
| 5 | `DER-14500` | `GraphTallyCohomology` | `TIER_2_CONTINUUM_OR_EXTENSION` | Integer graph cycle/tree classification; 3-skeleton DGA and loop products operate directly without full graph classification. |
| 6 | `DER-14501` | `ContextualParityObstruction` | `TIER_1_EXISTENTIAL_GATE` | Mermin-Peres / contextual parity witness for bounded-measurement non-descent. |
| 7 | `DER-14502` | `LocalGlobalObstruction` | `TIER_1_EXISTENTIAL_GATE` | Shared `LocalGlobalSystem` structural interface for `Outcome S2` across cuts. |
| 8 | `DER-14503` | `SimplicialCoboundarySqZero` | `TIER_1_EXISTENTIAL_GATE` | Abelian incidence differential baseline $d^2 = 0$, upgraded to non-abelian $D_a^2 = [F_a, -]$ in `CausalPresheafReadout.lean`. |
| 9 | `DER-14601` | `BornObserverReadout` | `TIER_1_EXISTENTIAL_GATE` | Detector probability readout under mixing, inner separability, and coprime counting `Terms`. |
| 10 | `DER-14602` | `QuadraticPathSum` | `TIER_1_EXISTENTIAL_GATE` | Connects path composition to summed amplitudes and grade-2 interference ($I_3 = 0$). |
| 11 | `DER-14700` | `NullConeLeavesProperTimeOpen` | `TIER_3_IRREDUCIBLE_TERMS_BOUNDARY` | Null-cone preservation permits conformal/quartic clock mimics unless quadratic interval calibration is supplied. |
| 12 | `DER-14701` | `NonabelianCurvatureShadow` | `TIER_1_EXISTENTIAL_GATE` | Non-abelian loop holonomy vs. abelian $\mathbb{Z}/2$ parity shadow separation. |
| 13 | `DER-14702` | `TwoComponentWalkInterference` | `TIER_1_EXISTENTIAL_GATE` | Two-component spinor walk vs. scalar walk interference separation on the diamond graph. |
| 14 | `DER-15009` | `FiveSectorN2AntiCollapse` | `TIER_1_EXISTENTIAL_GATE` | Five-row `N2` anti-collapse table (`SR`, `GR`, `QM`, `Bridge`, `Mind`). |
| 15 | `DER-15011` | `CayleyMengerSchlafli` | `TIER_1_EXISTENTIAL_GATE` | Radical-free rational Schläfli identity ($d=3,4$) and origin stellar-subdivision Hessian rank. |
| 16 | `DER-15012` | `CurvatureRefinementObstruction` | `TIER_2_CONTINUUM_OR_EXTENSION` | Extrinsic vs. intrinsic refinement pathology constraining continuum limits (`OWE-10706-LORENTZIAN-CONTINUUM`). |
| 17 | `DER-15030` | `FiniteLorentzBoostNoGo` | `TIER_3_IRREDUCIBLE_TERMS_BOUNDARY` | Nontrivial rational Lorentz boosts generate infinite orbits on non-origin points; covariance must act on local frames (`CovariantMetricLoop`), never on a fixed finite point lattice. |
| 18 | `DER-16570` | `EncounterClocks` | `TIER_1_EXISTENTIAL_GATE` | Passage-time and radar $(u, v)$ clock calibration (`u * v` proper-time invariance). |
| 19 | `DER-16571` | `AuthenticatedEncounterWitness` | `TIER_1_EXISTENTIAL_GATE` | Authenticated testimony vs. unauthenticated replay separation on the epistemic tier. |
| 20 | `DER-16573` | `ValidTimelikeJunction` | `TIER_1_EXISTENTIAL_GATE` | Closing 2-leg timelike interferometer junction and exhaustive $6^4 = 1,296$ $S_3$ vertex regaugings. |
| 21 | `DER-16574` | `MetricInducedReggeHolonomy` | `TIER_1_EXISTENTIAL_GATE` | Metric-induced $\mathrm{SO}(4, \mathbb{Q})$ hinge holonomy and subtype-preserving covariant detector readout (`CovariantMetricLoop`). |
| 22 | `DER-16575` | `ChalmersCoreBridge` | `TIER_1_EXISTENTIAL_GATE` | Core four-projection bridge (`lean4/WitnessedDifference/ChalmersCoreBridge.lean`); benchmark target for public-trace grounding and shared-table upgrade (`JointLorentzianCausalSpinor.lean`). |
| 23 | `DER-16576` | `CechToHolonomyBridge` | `TIER_1_EXISTENTIAL_GATE` | C5 $\mathbb{Z}_2$ Čech contextuality, CH-07 19-sector $\mathbb{Q}(\sqrt{2})$ cocycle, and $S_3$ tidal holonomy (`lean4/WitnessedDifference/CechToHolonomyBridge.lean`); complemented by the separate walk-holonomy prototype in `CausalPresheafReadout.lean`. |
| 24 | `DER-16577` | `DyadicEncounterHandover` | `TIER_3_IRREDUCIBLE_TERMS_BOUNDARY` | 2-bit sealed testimony capacity and dark-copy (`darkA`/`darkB`) persistence under public and sealed projections (`lean4/WitnessedDifference/DyadicEncounterHandover.lean`). |
| 25 | `DER-16578` | `ReggeRenormalizationGate` | `TIER_2_CONTINUUM_OR_EXTENSION` | Finite dyadic curvature regulator and bad-aspect-ratio non-convergence witness (`lean4/WitnessedDifference/ReggeRenormalizationGate.lean`). |

### 5.2 All 26 Owed Nodes in Section 6.2 (`OWE-*`)

| # | Node ID | Title / Role | Assigned Tier | Mathematical Justification & Discriminating Falsifier |
|---:|---|---|---|---|
| 26 | `OWE-04` | `UnfreezingAlternatives` | `TIER_4_ORTHOGONAL_ESTATE_WORK` | Unfreezing alternatives does not supply a physical clock/current/detector coupling law. |
| 27 | `OWE-05` | `DiamondToRootGeneration` | `TIER_4_ORTHOGONAL_ESTATE_WORK` | Pre-genesis diamond-to-root generation is not consumed once a finite simplicial complex is given. |
| 28 | `OWE-07` | `EndogenousInvocation` | `TIER_4_ORTHOGONAL_ESTATE_WORK` | Internal invocation alone does not alter public detector observables without a new feedback law. |
| 29 | `OWE-08` | `EndogenousSheetFlip` | `TIER_2_CONTINUUM_OR_EXTENSION` | Optional endogenous holonomy extension; 1-bit sheet tracking (`Spin2LiftState` / `traverseSpin`) is prototyped in `JointLorentzianCausalSpinor.lean`. |
| 30 | `OWE-10` | `InfiniteCompletionContinuity` | `TIER_2_CONTINUUM_OR_EXTENSION` | Infinite completion is downstream of finite cross-sector coupling. |
| 31 | `OWE-13` | `MultiRoundRepairPersistence` | `TIER_4_ORTHOGONAL_ESTATE_WORK` | Multi-round repair orchestration runs beside, not inside, the physical action. |
| 32 | `OWE-16` | `RealEmbeddingScalarAction` | `TIER_2_CONTINUUM_OR_EXTENSION` | Explicit rational/Gaussian-integer pair arithmetic suffices for the finite interference gates. |
| 33 | `OWE-46` | `SmoothRealNoetherAnalysis` | `TIER_2_CONTINUUM_OR_EXTENSION` | Smooth real variational calculus is downstream of exact discrete first-variation (`JointConstraintResidual.first_variation`). |
| 34 | `OWE-48` | `ContinuousCircleHaarIntegration` | `TIER_2_CONTINUUM_OR_EXTENSION` | Continuous circle Haar integration is not required on finite rational/dyadic phase families. |
| 35 | `OWE-51` | `TuringComplexityPvNP` | `TIER_4_ORTHOGONAL_ESTATE_WORK` | No reduction between the Chalmers cross-sector coupling test and $P$ vs. $NP$. |
| 36 | `OWE-117` | `ContrastRequirementForSelD` | `TIER_3_IRREDUCIBLE_TERMS_BOUNDARY` | Proved by `ForkCNonCircularIndependence.forkC` to be an irreducible first-person `Terms` boundary relative to third-person traces. |
| 37 | `OWE-118` | `CoherentAmplitudeCarrier` | `TIER_1_EXISTENTIAL_GATE` | Amplitude carrier and coherent sum (`CausalPresheafReadout.mass_join`, `interference_two`) are required on the path route. |
| 38 | `OWE-9300` | `BoxFoldQuarterTurn` | `TIER_2_CONTINUUM_OR_EXTENSION` | Special box-fold geometry is optional once simplicial hinge transport (`MetricInducedReggeHolonomy.lean`) is active. |
| 39 | `OWE-10300` | `DeriveMixingWeightKeeping` | `TIER_3_IRREDUCIBLE_TERMS_BOUNDARY` | Blocked from weaker readout axioms by `DER-12302`; remains an explicit `Terms` commitment (`mixing_weight_keeping_terms`). |
| 40 | `OWE-10600` | `RationalLorentzBoostCalibration` | `TIER_3_IRREDUCIBLE_TERMS_BOUNDARY` | Blocked from null-cone preservation alone by `DER-14700`; interval calibration remains explicit `Terms`. |
| 41 | `OWE-10601` | `ScalarWalkToSpinorCoinSelection` | `TIER_3_IRREDUCIBLE_TERMS_BOUNDARY` | Step graph incidence does not determine internal coin multiplicity (`DER-14702`); walk coin remains explicit `Terms`. |
| 42 | `OWE-10700` | `BoxIncidenceQuarterTurn` | `TIER_3_IRREDUCIBLE_TERMS_BOUNDARY` | Incidence listing alone does not distinguish a right-angle box from a sheared parallelogram. |
| 43 | `OWE-10701` | `RadicalFreeSchlafliAndBranch` | `TIER_1_EXISTENTIAL_GATE` | Narrow polynomial identity discharged (`DER-15011`); active geometric branch split to `OWE-10701-GEOMETRIC-ROOT-BRANCH` (`T1`). |
| 44 | `OWE-10702` | `SpinLadderCasimirAreaSpectrum` | `TIER_2_CONTINUUM_OR_EXTENSION` | Higher-spin representation ladder and Casimir area law extend beyond the spin-$1/2$ / 2-component interferometer core. |
| 45 | `OWE-10703` | `Racah6jRecoupling` | `TIER_2_CONTINUUM_OR_EXTENSION` | Full $6j$ spin-network recoupling is an extension beyond two-path holonomy interference. |
| 46 | `OWE-10704` | `BarberoImmirziScaleSelection` | `TIER_3_IRREDUCIBLE_TERMS_BOUNDARY` | Blocked from scale-free incidence by `DER-12710`; reference ruler and dimensionless couplings cannot be conjured from incidence. |
| 47 | `OWE-10705` | `MatterGeometryBackreaction` | `TIER_1_EXISTENTIAL_GATE` | Narrow passive/half-grid equilibrium discharged (`DER-16574`, `JointConstraintResidual.curved_equilibrium`); full 4D simplicial backreaction split to `OWE-10705-BACKREACTION` (`T1`). |
| 48 | `OWE-10706` | `LorentzianReggeContinuumLimit` | `TIER_2_CONTINUUM_OR_EXTENSION` | Narrow finite regulator discharged (`DER-16578`); shape-regular Lorentzian continuum convergence split to `OWE-10706-LORENTZIAN-CONTINUUM` (`T2`). |
| 49 | `OWE-11000` | `EngineReceiptGovernance` | `TIER_4_ORTHOGONAL_ESTATE_WORK` | Repository release hygiene gate, not a mathematical or constitutive law. |
| 50 | `OWE-11002` | `ReportDescentGate` | `TIER_1_EXISTENTIAL_GATE` | Mandatory fiber-collision gate for every bounded-observer cut claim in `Outcome S2`. |
| 51 | `OWE-11004` | `TestimonyAndPresenceBoundary` | `TIER_3_IRREDUCIBLE_TERMS_BOUNDARY` | Narrow finite testimony/capacity discharged (`DER-16571`, `DER-16577`); constitutive presence split to `OWE-11004-CONSTITUTIVE-PRESENCE` (`T3`). |

### 5.3 All 10 Imagined Nodes in Section 6.2 (`IMG-*`)

| # | Node ID | Title / Role | Assigned Tier | Mathematical Justification & Discriminating Falsifier |
|---:|---|---|---|---|
| 52 | `IMG-01` | `HigherNonabelianCohomology` | `TIER_2_CONTINUUM_OR_EXTENSION` | General higher non-abelian gerbe classification extends the finite 3-skeleton DGA verified in `CausalPresheafReadout.lean`. |
| 53 | `IMG-02` | `CausalDiamondObserverCuts` | `TIER_1_EXISTENTIAL_GATE` | Finite causal-diamond restriction maps and walk holonomy readout (`CausalPresheafReadout.lean`). |
| 54 | `IMG-03` | `ParsevalCompletionBridge` | `TIER_2_CONTINUUM_OR_EXTENSION` | Infinite-dimensional Parseval completion is optional when the finite quadratic selector (`DER-12310`) is used. |
| 55 | `IMG-04` | `FullGleasonCptpDynamics` | `TIER_2_CONTINUUM_OR_EXTENSION` | Full continuum Gleason/CPTP theorem extends the finite calibrated Born detector readout. |
| 56 | `IMG-05` | `GeneralTensorMubComposites` | `TIER_2_CONTINUUM_OR_EXTENSION` | Multi-partite MUB tensor composites extend beyond the single shared-loop interferometer core. |
| 57 | `IMG-06` | `DiscreteVariationalNoether` | `TIER_1_EXISTENTIAL_GATE` | Finite discrete first-variation and direct-sum WDW residual (`JointConstraintResidual.lean`). |
| 58 | `IMG-07` | `FiniteFrameBundleGaugeAction` | `TIER_1_EXISTENTIAL_GATE` | Subtype-preserving frame bundle gauge action (`CovariantMetricLoop` in `MetricInducedReggeHolonomy.lean`). |
| 59 | `IMG-08` | `SimplicialReggeCurvatureAction` | `TIER_1_EXISTENTIAL_GATE` | Shared 1+3 simplicial metric edge table and hinge deficit action (`JointLorentzianCausalSpinor.lean`, `JointConstraintResidual.lean`). |
| 60 | `IMG-09` | `LandauerErasureThermodynamics` | `TIER_4_ORTHOGONAL_ESTATE_WORK` | Thermodynamic erasure heat is not an observable in the SR+GR+QM+Qualia survival criterion. |
| 61 | `IMG-10` | `ReflectiveSelfHostingClosure` | `TIER_4_ORTHOGONAL_ESTATE_WORK` | An internal self-checker without a map to matter or detector transitions leaves public traces unchanged. |

### 5.4 All 18 Supplemental Intake & Claim-Ledger Nodes (`OWE-3019`, `OWE-3021`, `OWE-3042`–`OWE-3054`, `CH-11`, `UM-07`, `SD-08A`)

| # | Node ID | Assigned Tier | Verification / Disposition Status |
|---:|---|---|---|
| 62 | `OWE-3019` | `TIER_4_ORTHOGONAL_ESTATE_WORK` | Unwired intake node outside the 3-skeleton DGA chain; do not add a `derives` edge without declaration consumption. |
| 63 | `OWE-3021` | `TIER_4_ORTHOGONAL_ESTATE_WORK` | Unwired intake node outside the 3-skeleton DGA chain. |
| 64–76 | `OWE-3042` .. `OWE-3054` (13 nodes) | `TIER_1_EXISTENTIAL_GATE` | **`OPEN_PROOF_OBLIGATION` (truncated specialization in [`CausalPresheafReadout.lean`](lean4/CausalPresheafReadout.lean#L35-L205)):** the prototype covers the 3-skeleton (`0`–`3`) DGA with homogeneous `Bool → Bool → Int` fiber (`b_sq_zero`, `cup_assoc`, `b_leibniz`, `covariant_sq_eq_comm_curvature`, `bianchi_identity`, `triangle_defect`, `ex_closed`, `ex_receipt`, `ex_nonflat`); full all-degree parity DGA (`OWE-3042` `AllDegreeCurvature.lean`) and heterogeneous endpoint-Hom cochains (`OWE-3054` `HeterogeneousIncidence.lean`) remain open. |
| 77 | `CH-11` | `TIER_3_IRREDUCIBLE_TERMS_BOUNDARY` | Formalized in [`ForkCNonCircularIndependence.lean`](lean4/ForkCNonCircularIndependence.lean): remains `OPEN_BRIDGE` / `Fork C` unless explicit `OWE-117` `FirstPersonEncounterTerms` are supplied. |
| 78 | `UM-07` | `TIER_3_IRREDUCIBLE_TERMS_BOUNDARY` | Four-pillar ledger mirror of `CH-11`; governed by `ForkCNonCircularIndependence.forkC`. |
| 79 | `SD-08A` | `TIER_3_IRREDUCIBLE_TERMS_BOUNDARY` | Constitutive enacted-process dark-copy frontier ([`paper_claim_ledger.md#L83`](../chalmers/paper_claim_ledger.md#L83)): remains `OPEN_BRIDGE`, aligned with `CH-11` / `UM-07` and [`ForkCNonCircularIndependence.forkC`](lean4/ForkCNonCircularIndependence.lean); closed-interferometer holonomy separation stays with `SD-08B` (`LEAN4_CHECKED`, with `FlatBoard` scope check in `F02`), continuum gravity/QFT refinement stays with `SD-08C` (`OPEN_BRIDGE`, `OWE-10706`), and geometry-to-transport derivation stays with `SD-08D` (`OPEN_BRIDGE`). |

---

## 6. Stage 3 — General Relativity Salvage vs. Track-B Hard Quarantine

### 6.1 Salvaged Track-A Mechanisms (Promoted & Formalized in Lean `4.33.0`)

1. **Mechanism #2 (Time-Foliated 3+1 Cauchy Simplicial Sandwich — Rank 1):** Formalized in [`JointLorentzianCausalSpinor.lean`](lean4/JointLorentzianCausalSpinor.lean#L443-L622) (`Shared1P3SimplicialLoop`, `hasTimelikeTracksB`, `isSpacelikeSliceB`, `starB`, `tilt_receipt`, `finite_certificates`).
2. **Mechanism #1 (Direct-Sum Wheeler–DeWitt $C^1 \oplus C^0$ Operator & Dual Witness Certificate — Rank 2):** Formalized in [`JointConstraintResidual.lean`](lean4/JointConstraintResidual.lean#L54-L245) (`naive_wdw_hamiltonian_blind_spot`, `naive_phi`, `joint_phi`, `direct_sum_wdw_dual_cert`, `sharp_receipt`, `curved_equilibrium`).
3. **Mechanism #6 (Causal-Poset Quantum Presheaf & Grade-2 Decoherence Functional — Rank 3):** Formalized in [`CausalPresheafReadout.lean`](lean4/CausalPresheafReadout.lean#L210-L405) (`deco`, `interference_two`, `sorkin`, `read_cat`, `hol_gauge`, `normal_form`, `class_controls_cross_term`).
4. **Mechanism #3 (Six-Sector Metric-Return Half-Turn, Spin(2) Lift Obstruction & 1-Bit Sheet Memory — Rank 4):** Formalized in [`JointLorentzianCausalSpinor.lean`](lean4/JointLorentzianCausalSpinor.lean#L442-L450) & [`lines 868–1001`](lean4/JointLorentzianCausalSpinor.lean#L868-L1001) (`spin_obstruction`, `lift_receipt`, `sector_receipt`, `stepLift_covers_turn`, `cover_spinAmp`, `spinAmp_traverseSpin`, `traverseSpin_order4`, `spin_traversal_readouts`, `one_bit_lower_bound`, `one_bit_upper_bound`).
5. **Mechanism #4 (Successor Probes vs. Predecessor Exactifying Lifts — Rank 5):** Retained as an audit gate distinguishing non-invasive cohomological probes from predecessor boundary additions that kill the obstruction.
6. **Mechanism #5 (Observer-Anchored Convergent Shell Series — Rank 6):** Retained with rational geometric tail bounds $C q^n / (1 - q)$ ($0 \le q < 1$) for `OWE-10706-LORENTZIAN-CONTINUUM`, keeping the flat-interior boundary total $2\pi(1 + 3R)$ strictly separate from interior curvature.
7. **Mechanism #7 (Interface-Unit Dimensional Compression — Rank 7):** Retained as a `Terms`-ledger dimensionality checker respecting `DER-12710` (incidence never selects an absolute physical scale).

### 6.2 Hard Quarantine Fence (Track-B Exploratory Heuristics in `experiments/general_relativity/`)

The following Track-B scripts and claims are **permanently quarantined** from supplying `derives` edges or `supplies_terms` to any Chalmers ToE survival node:
- **Triangle $\ell^1$ iteration $\to$ quartic Higgs potential / $246\text{ GeV}$ / $88.56\text{ TeV}$ (`master_l1_derivation.py`, `electroweak_l1_derivation.py`):** Exact iteration produces a linear profile ($R^2 = 1.0$, quartic excess $= 0$); `v_higgs = 246` and multiplier `360` are hardcoded inputs.
- **Summed hypercharge / 1,000-triple census $\to$ unique $\mathrm{SU}(3)\times\mathrm{SU}(2)\times\mathrm{U}(1)$ (`sm_uniqueness_audit.py`, `gut_l1_derivation.py`):** Zero hypercharge sum does not establish chiral anomaly cancellation; the census has competing finite shadows (`1-4-1` at distance `11` vs. `3-2-1` at distance `3`); $\mathrm{sinc}(\pi/6) = 3/\pi$ at one point is not a Lie-group selection theorem.
- **Flat boundary wall formula $2\pi(1+3R) \to 4\pi^3+\pi^2+\pi \approx 137.036$ (`electroweak_l1_derivation.py`):** All interior flat-triangle deficits vanish (`0.000000`); the boundary sum is an extensive perimeter turn count with no dimensionless coupling map.
- **`PL-GTOC-BB2` (2D vertex deficit $\Rightarrow$ 3D tetrahedra):** Refuted by intrinsic 2D non-flat triangulations and already retired in `dag/derivation_dag.json`.
- **Unconstrained 4D Regge/BI Monte Carlo $\to$ smooth manifold emergence (`bi_4d_emergence.py`):** Unpenalized runs crumple into high-valence spikes ($k=17$); regularity requires the ad-hoc penalty $\lambda(k-6)^2$.
- **Finite boost-invariant point lattice:** Excluded by `DER-15030` (`FiniteLorentzBoostNoGo`).

---

## 7. Stage 5 — Sequenced TDD PR Slice Roadmap to Complete `Outcome S2` Promotion and Test `Outcome S1`

| Slice Order | PR Slice Name | Target DAG Nodes & `holds_on` Terms | Lean `4.33.0` & Rust Verification Targets | Pass Criterion / Kill-or-Pivot Trigger |
|---:|---|---|---|---|
| **Slice 1 (Merged via PR #583)** | `chalmers-s1-covariant-regauge-and-4-survival-kernels` | `DER-16574`, `IMG-07`; `S0_lean_core_host` + 5 geometric/clock `Terms` | `lean4/WitnessedDifference/MetricInducedReggeHolonomy.lean` (`CovariantMetricLoop`, `So4Q.detector_invariance`, `legacy_regauge_escapes_validPyth`), `experiments/chalmers_gr_sr_qm_qualia_review/lean4/*.lean` (all 4 modules), `checks_g07::test_chalmers_path1_path2_mainline` | **MERGED (`EXIT=0` across all 5 Lean modules, regenerated `wdp_metric_induced_regge_holonomy_verification.json`, and `3/3` Rust tests).** |
| **Slice 2 (Done in Worktree)** | `chalmers-s2-dag-edge-bucket-sync` | `DER-16573`..`DER-16578`, `DER-15011`, `OWE-10709`..`OWE-10712`, `OWE-11005`, `F01`–`F05` | `dag/derivation_dag.json`, `dag/v2/`, `dag/next_owed.md`, `dag/terms_ledger.md`, `checks_g03` (`validate_derivation_dag`, `terms_ledger --check`, `next_owed --check`, `test_chalmers_s2_dag_provenance`) | DAG synchronization is complete: removed 5 spurious arithmetic `derives` edges (`DER-16565`/`16566`/`16568`/`16569`); added 4 declaration-consumed `derives` edges (`TFQ-0617`/`DER-15010 -> DER-16574`, `DER-13002`/`DER-15009 -> DER-16575`, excluding unused imports `DER-12710`/`DER-14701`); synced 6-term `DER-16574.holds_on` (`metric_simplex_edge_table_terms` on `OWE-10709`, preserving `IMG-08`); added `OWE-10710`..`OWE-10712`, `OWE-11005` (`OPEN_PROOF_OBLIGATION`) ready via `DERIVED` prerequisites (`DER-15011`, `DER-16574`, `DER-16578`, `DER-16577`). `F01`, `F04`, and `F05` are reflected in `experiments/chalmers/paper_claim_ledger.md` and `README.md`, while **`F02` and `F03` remain open for manuscript and claim-ledger recertification** (`F02`: `SD-08B` missing `FlatBoard` term in `paper_claim_ledger.md#L84` vs. `ClosedInterferometerRegge.thomas_wigner_flat_holonomy_factors_as_pure_coboundary`; `F03`: `SD-02A` at `paper_claim_ledger.md#L72` claiming 6 exact angles vs. 4 phases `{1, -i, -1, i}` in `EnactedProcessCalculus.lean#L339-L345`, and `CH-03` at `paper_claim_ledger.md#L27` claiming a general cut-blind POVM ceiling vs. fixed `twoBreidbartOp` in `GhzBellSeparation.lean#L627-L645`), keeping frozen `unified_package_receipt.json` unchanged. |
| **Slice 3** | `chalmers-s3-promote-shared-1p3-cauchy-spinor` | `DER-16570`, `DER-16573`, `DER-16574`, `DER-16575`, `OWE-10710`, `IMG-08` | Promote `JointLorentzianCausalSpinor.lean` into `lean4/WitnessedDifference/` and wire Rust replay in `checks_g07` | Single shared `lSq` table drives clocks, slice minors, 24-cell `(3, 1)` inertia (`tampered_2_2_rejected`), 6-sector holonomy, cover-compatible order-4 `Spin2LiftState` / `traverseSpin`, 1-bit sheet lift, and `proper_image` (`⟨1, negP, 4⟩` excluded). |
| **Slice 4** | `chalmers-s4-promote-direct-sum-wdw-and-backreaction` | `DER-15011`, `OWE-10711`, `IMG-06`, `IMG-08` | Promote `JointConstraintResidual.lean` into `lean4/WitnessedDifference/` and wire dual-certificate Rust checker | Direct-sum $C^1 \oplus C^0$ dual receipt + inhabited curved equilibrium (`(1,2,3)`) + extension from 3-variable cleared half-grid to 4D simplicial hinge variation. |
| **Slice 5** | `chalmers-s5-promote-3skeleton-dga-and-causal-presheaf` | `OWE-3042`..`OWE-3054`, `DER-14503`, `DER-14602`, `DER-16576`, `OWE-118`, `IMG-01`, `IMG-02` | Promote `CausalPresheafReadout.lean` into `lean4/WitnessedDifference/`; generalize beyond truncated 3-skeleton homogeneous fiber before discharging `OWE-3042`..`OWE-3054` | Non-abelian 3-skeleton DGA identities ($b^2=0$, $D_a^2=[F_a,-]$, $D_a F_a = 0$), Sorkin $I_3 = 0$, walk holonomy functor controlling $I_2 = \pm 2$, plus all-degree parity DGA (`OWE-3042`) and heterogeneous endpoint-Hom cochains (`OWE-3054`). |
| **Slice 6** | `chalmers-s6-promote-fork-c-independence-boundary` | `DER-16571`, `DER-16575`, `DER-16577`, `OWE-117`, `OWE-11002`, `OWE-11005`, `CH-11`, `UM-07` | Promote `ForkCNonCircularIndependence.lean` into `lean4/WitnessedDifference/` and update `experiments/chalmers/paper_claim_ledger.md` | Formal `Fork C` meta-theorem (`forkC`, `separator_requires_terms`) certifying the Two-Tier boundary unless explicit `OWE-117` `Terms` are supplied. |

---

## 8. Mandatory 4-Point Claim Hygiene Summary

1. **What this artifact and the checked Lean `4.33.0` / Rust checks support:**
   - They support that the mainline `DER-16574` subtype-escape defect (`MetricSimplexArmLoop.legacy_regauge_escapes_validPyth`) is repaired by `CovariantMetricLoop` (`So4Q.detector_invariance`, `validPyth_regaugeCovariant`, `inducedPPlus_regaugeCovariant`), keeping the detector readout invariant across all $G \in \mathrm{SO}(4, \mathbb{Q})$ without `stabilizesE2`.
   - They support in finite constructive Lean `4.33.0` models (`EXIT=0`, zero Mathlib, zero `Classical.choice`, zero `sorry`, `#print axioms` within `{propext, Quot.sound}`) that:
     1. A single shared 1+3 simplicial squared-interval table `lSq` (`JointLorentzianCausalSpinor.lean`, unpromoted prototype) determines table consistency (`isSymmetricZeroDiagB`), timelike worldline tracks, spacelike slice Gram minors (rejecting tilted lapse slices via `tilt_receipt`), exact `(3, 1)` Sylvester inertia across all 24 4D pentachora (`hasLorentzianCellsB`, rejecting the hostile `(2, 2)` table `tampered22` via `tampered_2_2_rejected`), 6-sector hinge holonomy, the order-4 $\mathrm{Spin}(2)$ lift obstruction (`spin_obstruction`), a cover-compatible order-4 state transition (`traverseSpin` on `Spin2LiftState` covering `turn (starLoop s)` with quadratic readouts `[4, 2, 0, 2, 4]`), the 1-bit persistent sheet memory bound (`one_bit_lower_bound`, `one_bit_upper_bound`) over `qBaseVec`, and a strictly proper non-Cartesian joint image in $\mathrm{SR} \times \mathrm{GR} \times \mathrm{QM}$ (`proper_image`).
     2. Lifting the Wheeler–DeWitt residual from $p + d_0 H_\perp \in C^1$ to the direct sum $(p, H_\perp) \in C^1 \oplus C^0$ (`JointConstraintResidual.lean`, unpromoted prototype) eliminates the scalar Hamiltonian coboundary blind spot (`naive_phi` vs. `joint_phi`), admits exact rational/integer dual certificates (`direct_sum_wdw_dual_cert`, `sharp_receipt`), and exhibits an inhabited coupled curved equilibrium on the cleared half-grid (`curved_equilibrium` at $(x, u, w) = (1, 2, 3)$) alongside the unit-grid odd-source non-existence witness (`f01`).
     3. The truncated 3-skeleton non-abelian incidence cochain DGA with homogeneous `Bool → Bool → Int` fiber (`CausalPresheafReadout.lean`, unpromoted prototype) satisfies $b^2 = 0$, cup associativity, the graded Leibniz rule, $D_a^2 x = F_a \smile x - x \smile F_a$, and the discrete Bianchi identity $D_a F_a = 0$ with an inhabited flat-$b$ non-zero-curvature witness (`ex_nonflat`), while the Gaussian-integer decoherence functional satisfies Sorkin's $I_3 = 0$ (`sorkin`) and the causal-poset walk holonomy functor controls the two-arm interference cross term $I_2 = \pm 2 \neq 0$ (`class_controls_cross_term`).
     4. Any non-circular constitutive bridge candidate (`ForkCNonCircularIndependence.lean`, unpromoted prototype) with `bridgePremiseSupplied = false` factors strictly through `pubTrace` (`no_premise_factors`) and cannot separate a subject from its dark copy (`no_premise_grounded`), whereas any separating bridge excluding the two-state comparator must supply an explicit `FirstPersonEncounterTerms` (`OWE-117`) contrast (`separator_requires_terms`, `forkC`).

2. **What they do not support:**
   - They do not support that full 4D continuum General Relativity, continuum Quantum Field Theory, or an unconditional derivation of the Born rule without `mixing_weight_keeping_terms` has been derived.
   - They do not support that the 3-variable cleared half-grid quadratic equilibrium (`action8` in `JointConstraintResidual.lean`) is already a full 4D simplicial Regge-plus-matter backreaction solution (`OWE-10705-BACKREACTION` remains open), nor that a shape-regular Lorentzian continuum limit (`OWE-10706-LORENTZIAN-CONTINUUM`) has been established, nor that `OWE-3042` (all-degree parity DGA) or `OWE-3054` (heterogeneous endpoint-Hom cochains) have been discharged.
   - They do not support that phenomenal consciousness (`CH-11` / `UM-07`) is derivable from third-person public traces without explicit first-person `Terms` (`OWE-117`), nor do they represent promoted live DAG theorems (aside from `MetricInducedReggeHolonomy.lean`) or performed live laboratory or physical interferometer trials (`0` performed live empirical trials for `CH-01`, `QP-03`, `SD-04B`, `GR-08`).

3. **The narrowest defensible claim:**
   - Under declared `Terms` (`S0_lean_core_host` and the sector/calibration/encounter `Terms` cataloged above), this research audit supports a provisional **Two-Tier `Outcome S2` research disposition** backed by one promoted and receipt-checked mainline module (`lean4/WitnessedDifference/MetricInducedReggeHolonomy.lean` on `DER-16574`, passing `check_primitive_difference --verify-receipt` and `test_chalmers_path1_path2_mainline.rs`) plus four unpromoted constructive Lean `4.33.0` prototype modules under `experiments/chalmers_gr_sr_qm_qualia_review/lean4/` (`JointLorentzianCausalSpinor.lean`, `JointConstraintResidual.lean`, `CausalPresheafReadout.lean`, `ForkCNonCircularIndependence.lean`): a coupled finite physical prototype (shared 1+3 simplicial metric table with 24-cell `(3, 1)` inertia, direct-sum $C^1 \oplus C^0$ WDW dual certificates, and truncated 3-skeleton non-abelian cochain DGA / walk holonomy readout) paired with a formally bounded encounter epistemology (`Fork C` conditional independence unless explicit `OWE-117` first-person `Terms` are supplied).

4. **The next test needed:**
   - Following **Slice 2 (`chalmers-s2-dag-edge-bucket-sync`)** (surgical `dag/derivation_dag.json` & `dag/v2/` edge removals, 4 declaration-consumed `derives` edges, 6-term `DER-16574.holds_on` sync with `metric_simplex_edge_table_terms` on `OWE-10709`, split obligations `OWE-10710`..`OWE-10712` and `OWE-11005` ready in `dag/next_owed.md`, with `F02` and `F03` open for dedicated `experiments/chalmers/` manuscript and claim-ledger recertification), execute **Slice 3 (`chalmers-s3-promote-shared-1p3-cauchy-spinor`)** to promote `JointLorentzianCausalSpinor.lean` into `lean4/WitnessedDifference/` and extend `JointConstraintResidual.curved_equilibrium` from the 3-variable cleared half-grid surrogate to an interior hinge variation of the 24-pentachoron 1+3 Cauchy sandwich (`OWE-10711`).

