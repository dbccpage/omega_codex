# Self-Maintaining Reasoning & CODA Atlas Convergence Architecture

**AuthorityEffect:** None.  
**Scope:** Architectural specification for molding existing Omega Engine packages around the Witnessed Difference Programme (WDP) derivations and unifying the CODA Atlas mathematical domains (`001_finite_obstruction_calculus`, `002_projection_obstruction`, `003_quantum_foundations`, `006_finite_qm`, `008_fsp`, `009_ms_majorana`, `010_mub6`).

---

## 1. Design Principle: Mold Existing Engine Packages, Do Not Duplicate Applications

The repository already contains the operational subsystems of the Omega Engine alongside the sealed mathematical reference derivations in `omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/000_witnessed_difference_programme/code/` and the typed contract frames in `omega_engine_applications/wdp_products/`.

Rather than constructing a parallel standalone application tree under `omega_engine_applications/wdp_products/`, our architecture treats `wdp_products/` strictly as **contract frames and protocol boundaries** (`frame.yaml` + `contracts.py`), while **molding the existing Omega Engine packages** to instantiate the witnessed output kernel and the five self-maintaining reasoning pillars (`P1`–`P5`):

| WDP Capability / DAG Node | Mathematical Reference Module (`000_witnessed_difference_programme/code/`) | Contract Frame (`omega_engine_applications/wdp_products/`) | Existing Omega Engine Package to Mold |
| :--- | :--- | :--- | :--- |
| **Shared Kernel (`PROD-KERNEL`)**: Typed refusal, receipt binding, independent certificate check | `witnessed_difference/receipts.py` (`make_receipt`, `verify_receipt`), `witnessed_difference/outcomes.py` (`Refused`, `RefusalCode`), `certified_progress/checker.py` (`check_certificate`) | `wdp_products/kernel/` (`ReceiptRecord`, `TypedRefusal`, `CheckReceipt`) | `omega_engine_operating_system/` (waist pipeline & packet seat), `omega_engine_pfp/domain/aggregates/code_change_gate_receipt.py`, `omega_engine_cognitive_operations/domain/refusal.py` & `result.py` |
| **Repair Routing (`PROD-KERNEL-ROUTING`)**: $\Phi_1$-decreasing repair policy with bounded closure damage $\Delta \Gamma_2$ | `witnessed_difference/finite_routing.py` (`Packet`, `check_lift`, `guarded_edit`, `terminalize`), `coda_application/use_cases/solve_l1_repair.py` | `wdp_products/kernel/frame.yaml` (`WDP-CH04-O01`, `WDP-CH04-D02`, `WDP-CH04-P04`, `WDP-CH04-P05`) | `omega_engine_pfp/domain/aggregates/code_change_repair.py`, `omega_engine_operating_system/` routing stage |
| **P1: Abstention & Impossibility Governor (`PROD-P1`, `REV-SMRM-P1-QUOTIENT`, `REV-SMRM-P1-LOSS`, `PROD-P1-KILL`)** | `certified_progress/reporting.py` (`report_termination`), `certified_progress/observation.py` (`refine_observation`, `quotient_model`, `refine_operation_presentation`), `certified_progress/structural.py` (`check_quotient`, `check_refinement`) | `wdp_products/p1_abstention_governor/` (`GovernorReport`, `TerminationLabel`, `derive_label`) | `omega_engine_pfp/controllers/turn_driver_controller.py`, `omega_engine_cognitive_operations/controllers/examine.py` |
| **P2: Provenance & Measurement Gate (`PROD-P2`, `REV-SMRM-P2-NUMERAL`, `PROD-P2-KILL`)** | `witnessed_difference/observation.py` (`classify_observation`), `witnessed_difference/measurement.py` (`measure`), `witnessed_difference/measurement_replay.py` (`replay_composed_measurement`, `verify_measurement_replay`) | `wdp_products/p2_provenance_gate/` (`G5Step`, `ValidationFailure`, `ValidationReport`, `OutputGate`) | `omega_engine_woland/domain/evidence.py`, `omega_engine_woland/domain/intergates/evaluator.py`, `omega_engine_governance/anomalon_councils/attribution_receipt_v1.py` |
| **P3: Guard / Antibody Transfer & Mining (`PROD-P3`, `REV-SMRM-P3-MINE`, `PROD-P3-KILL`)** | `antibody_transfer/checker.py` (`transfer`, `cost`, `verify`), `rejection_reuse/core.py` (`parent_packet`, `bundle_matches`, `named_arena`, `scan_arena`, `ledger`), `rejection_reuse/trace_checker.py` (`check_trace`) | `wdp_products/p3_guard_transfer/` (`GuardRule`, `TransferVerdict`, `BreakEven`, `GuardTransferChecker`) | `omega_engine_epistemic_immune_system/domain/` (`clonal_selection.py`, `danger_gate.py`, `guard_activation.py`, `provisional_promotion.py`, `thymus.py`), `omega_engine_cognitive_operations/domain/antibody.py` |
| **P4: Observation-Budget & Future-Preserving Planner (`PROD-P4`, `REV-SMRM-P4-FUTURE`, `PROD-P4-KILL`)** | `finite_observation/solver.py` (`solve`, `verify`, `unresolved_pairs`), `observer_completion/distinct_image.py` (`produce_shelf`, `check_shelf`), `realizable_observation/core.py` (`construct`, `fixed_suite_cost`), `realizable_observation/checker.py` (`check_construction`) | `wdp_products/p4_observation_budget/` (`Instrument`, `CompletionTarget`, `SuiteVerdict`, `ObservationPlanner`) | `omega_engine_cognitive_operations/domain/probe.py`, `omega_engine_pfp/domain/aggregates/learning_policy.py` |
| **P5: Continuous Claim-Ledger Certification (`PROD-P5`, `PROD-P5-KILL`)** | `witnessed_difference/claims.py` (`validate_claim_map`), `witnessed_difference/relative_status.py` (`ClaimStatus`, `route_claim`) | `wdp_products/p5_claim_certification/` (`Status`, `EvidencePointers`, `ClaimNode`, `CertificationService`) | `omega_engine_governance/contracts/` (`c2s1_bijection.py`, `c2s2_uncontracted_refuse.py`, `c2s3_parity_refuse.py`), `omega_engine_library/` |

---

## 2. Wave 1 Mathematical Derivations & Verification Contracts

### 2.1 `PROD-KERNEL` — Witnessed Output Kernel Closure
- **Relational Contract**: Every state transition or output emission in a declared finite arena must terminate in an explicit sum type:
  $$\mathrm{KernelOutput}(T) = \mathrm{TypedRefusal} \;\sqcup\; \bigl(T \times \mathrm{ReceiptRecord} \times \mathrm{CheckReceipt}\bigr).$$
- **Producer/Checker Separation**: The certificate checker (`certified_progress.checker.check_certificate`) is structurally isolated from the solver (`certified_progress.producer.solve_progress`). A forged or suboptimal `WIN_OPTIMAL` certificate is rejected without ever invoking the solver to substitute a valid strategy.
- **Engine Molding Target**: `omega_engine_operating_system` waist packets and `omega_engine_pfp.domain.aggregates.code_change_gate_receipt` bind `ReceiptRecord` digests (`input_digest`, `output_digest`, `receipt_digest`) and `CheckReceipt` verdicts before any action commits.

### 2.2 `PROD-KERNEL-ROUTING` — Separately Checked $\Phi_1$-Decreasing Repair Routing (`WDP-CH04-O01`)
- **Relational Contract**: On a cochain complex $C^0 \xrightarrow{d_0} C^1 \xrightarrow{d_1} C^2$, a repair packet (`witnessed_difference.finite_routing.Packet`) carries an independently verified $\ell_1$ quotient certificate (`MatrixQuotientCertificate`, verifying $\Phi_1([\delta]) = \min_{\alpha \in C^0} \|\delta - d_0\alpha\|_1 = \langle y, \delta\rangle$ via dual witness $y$) and the exact nilpotency check $d_1 d_0 = 0$.
- **Diagnostic Trichotomy (`WDP-CH04-P04`)**:
  - Row 0 (`ExactCertified`): $\Phi_1 = 0$ ($\delta \in \operatorname{im} d_0$).
  - Row 1 (`ClosedCertified` / `StabilizedSurvivor`): $\Phi_1 > 0$ and closure defect $\Gamma_2 = \|d_1 r\|_1 = 0$.
  - Row 2 (`ActiveCertified`): $\Phi_1 > 0$ and $\Gamma_2 > 0$.
- **Guarded Repair Step (`WDP-CH04-P05`)**: `guarded_edit(before, after, damage_budget)` accepts a transition `before -> after` on the same complex $(d_0, d_1, w)$ if and only if:
  1. $\Phi_1(\text{after}) < \Phi_1(\text{before})$ (strict descent of quotient residual; otherwise refuses `Refusal.NO_DESCENT`), and
  2. $\Gamma_2(\text{after}) - \Gamma_2(\text{before}) \le \text{damage\_budget}$ (bounded closure damage keeping $R_{\mathrm{cl}}$ controlled; otherwise refuses `Refusal.DAMAGE`).
- **Countermodel Boundary (`WDP-REPAIR-POLICY`)**: Over infinite rational sequences without a positive minimum step floor, strict $\Phi_1$ decrease with bounded $R_{\mathrm{cl}}$ does not by itself force finite termination ($h_n = 2^{-n}$); hence finite termination requires either a finite carrier or an explicit positive step-size floor $\Delta \Phi_1 \ge \varepsilon > 0$.
- **Engine Molding Target**: `omega_engine_pfp.domain.aggregates.code_change_repair` routes repair proposals through `guarded_edit` and `terminalize`.

### 2.3 `REV-SMRM-P1-QUOTIENT` — Arena Compression by Coarsest Congruence Quotient (`WDP-CHS-P08`, `WDP-CHS-P12`)
- **Relational Contract**: Given a finite belief arena $\mathcal{A}$ (`certified_progress.model.compile_model`) and an initial observation partition, `certified_progress.observation.refine_observation` and `refine_operation_presentation` compute the **coarsest congruence partition** $\mathcal{B}/\!\equiv$ in at most $|\mathcal{B}| - |\text{seed}|$ strict split rounds, where two belief states $b_1 \equiv b_2$ share a block iff they agree on:
  1. Target membership ($b \in T$),
  2. Valid task resolutions ($\mathrm{Res}(b)$), and
  3. For every enabled action $a$ of cost $c$, the induced set of successor congruence blocks $\{[y]_{\equiv} : y \in \mathrm{succ}(b, a)\}$.
- **Independent Re-Verification**:
  - `certified_progress.structural.check_refinement(model, seed, certificate)` and `check_quotient(model, blocks, table)` independently verify every split round and quotient transition row without importing the partition producer.
  - `certified_progress.observation.quotient_model(model, blocks)` constructs the compressed arena $\mathcal{A}/\!\equiv$, and `certified_progress.checker.check_certificate` re-verifies that the optimal winning value $V^*(b_0)$ and termination label are preserved identically on the compressed quotient arena while reducing state count.
- **Engine Molding Target**: `omega_engine_pfp.controllers.turn_driver_controller` compresses multi-step belief graphs prior to strategy synthesis and attaches the `check_refinement` receipt.

### 2.4 `REV-SMRM-P2-NUMERAL` — Numeral-Precision Refusal & Composed Measurement Replay (`WDP-CH13-O01`, `WDP-CH13-O02`)
- **Relational Contract**:
  1. **Refusal of Unjustified Numerals**: An observation record (`witnessed_difference.observation.classify_observation`) records a raw mark and witness but **cannot** emit a quantitative numeral unless extended by a validated measurement packet (`witnessed_difference.measurement.measure`) carrying a non-empty measurand, unit scale (`ScaleKind`), calibration record (`Calibration`), non-negative rational uncertainty budget (`UncertaintyBudget`), provenance, traceability, and exact affine value map (`ValueMap`). Missing any metrological component or supplying a non-rational mark returns `Refused`.
  2. **Composed Stage Replay (`WDP-CH13-O01`, `WDP-CH13-O02`)**: `witnessed_difference.measurement_replay.replay_composed_measurement` and `verify_measurement_replay` propagate an initial `BoundedReading(indication, input_radius)` across a chain of `AffineCalibrationStage` maps and reject:
     - **Altered records** where packet fields or re-accessed witness marks differ from recomputed `measure()` (`RefusalCode.CERTIFICATE_MISMATCH` / `WITNESS_MISMATCH`),
     - **Mismatched nominal maps** where composed stage gain/offset differs from `value_map` (`RefusalCode.VALUE_MAP_MISMATCH`),
     - **Understated uncertainty** where the propagated stage enclosure radius exceeds `stated_uncertainty` (`RefusalCode.INVALID_UNCERTAINTY`), and
     - **Rehashed false enclosures** where a candidate `MeasurementReplay` carries a valid self-hash over a fabricated `corrected_enclosure` that disagrees with sequential stage recomputation (`RefusalCode.CERTIFICATE_MISMATCH`).
- **Engine Molding Target**: `omega_engine_woland.domain.evidence` and `omega_engine_woland.domain.intergates.evaluator` enforce `verify_measurement_replay` before any quantitative metric or benchmark numeral is admitted into a report.

### 2.5 `REV-SMRM-P3-MINE` — Mining Rejections into Typed Guard Rules with Certificates (`GEN-WDP-48`)
- **Relational Contract**: When a candidate fails verification (CI failure, reviewer refutation, or parent check rejection), the rejection miner (`rejection_reuse.core`, `rejection_reuse.trace_checker.check_trace`, and `antibody_transfer.checker.transfer` / `verify`) packages the rejection into a typed guard rule bundle containing:
  1. **Source Rejection Rule & Parent Digest**: `parent_packet(d, level)` bound by `packet_digest` (`parent_sha256`),
  2. **Source Soundness Certificate**: Exact check on the finite source carrier confirming that no valid candidate is rejected by the guard ($\forall p \in X_{\text{level}},\, \mathrm{valid}(p) \implies \neg \mathrm{rejects}(p)$),
  3. **Adapter / Pullback Audit**: Explicit verification that transporting the guard across representation levels ($X_0 \xrightarrow{f_{01}} X_1 \xrightarrow{f_{12}} X_2$ with decoders $g_{10}, g_{21}$) uses the verified pullback map ($R \circ f_{01}$ on $X_0$, $R \circ g_{21}$ on $X_2$) and preserves soundness on the target carrier (`antibody_transfer.checker.transfer`), and
  4. **Multi-Episode Fuel Accounting**: `rejection_reuse.trace_checker.check_trace` verifies that parent solution, rule learning, bundle verification, installation, transport, and guarded child emissions all execute within a single un-reset fuel ledger (`spent = 17 <= 18`).
- **Engine Molding Target**: `omega_engine_epistemic_immune_system.domain.provisional_promotion` and `guard_activation` attach `(parent_sha256, soundness_certificate, adapter_audit)` to every promoted antibody in `pharmacy_catalog`.

### 2.6 `REV-SMRM-P4-FUTURE` & `PROD-P4-KILL` — Future-Preserving Observation (§14.7) & P4 Kill-Condition Audit
- **Relational Contract (`REV-SMRM-P4-FUTURE`, §14.7)**:
  - A destructive or state-changing probe can answer a question about the *initial* state while corrupting the state's equivalence class with respect to *future* enabled operations.
  - `realizable_observation.core.construct(instance, answers_only=False)` builds a finite relation arena whose nodes are binary relations $Z \subseteq X_{\text{init}} \times X_{\text{post}}$ tracking pairs `(original_state, current_post_state)`.
  - A relation node $Z$ is terminal under `answers_only=False` if and only if:
    1. Every initial state $x$ in $Z$ belongs to the same protected future class $\mathrm{cls}(x) = c^*$ ($\lvert\{\mathrm{cls}(x) : (x,y)\in Z\}\rvert = 1$), **and**
    2. Every post-state $y$ remains in the **same** protected future class as its origin $x$ ($\forall (x,y)\in Z,\, \mathrm{cls}(x) = \mathrm{cls}(y)$).
  - On the canonical §14.7 instance (`realizable_observation.core.example()`), a destructive `flip_read` alone resolves the initial class at cost `1/2` (`answers_only=True`) but flips the post-state mode and destroys the protected future class; the least-cost **future-preserving** adaptive procedure (`flip_read` at `1/2`, `restore` at `1/4`, then `read_branch` at `1`) achieves total cost `7/4`, strictly beating the best fixed non-disturbing suite (`fixed_suite_cost = 1` when `read_branch` is available, or `3` when only `read_A`/`read_B` are non-disturbing), and is independently verified by `realizable_observation.checker.check_construction`.
- **P4 Kill-Condition Evaluation (`PROD-P4-KILL`)**:
  - Evaluates the two kill conditions declared in `p4_observation_budget/frame.yaml` across pilot instrument menus (`finite_observation.replay_examples` and `realizable_observation.core`):
    1. *Kill Condition 1 ("Pilot menus exceed what the exact solver finishes on")*: Falsified — `finite_observation.solver.solve` and `verify` finish deterministically in exact rational arithmetic across all pilot menus (`raw`, `quotient`, `both`, and §14.7 realizable observation).
    2. *Kill Condition 2 ("The planned suite never differs from what the buyer already uses")*: Falsified — on pilot menus where the buyer's baseline runs the full menu or an expensive monolithic probe (`cost = 5` or `cost = 6`), the planner selects the exact minimum-cost sufficient sub-suite (`cost = 7/2` or `cost = 1` / `7/4`), strictly reducing observation spend while preserving separation.

---

## 2.7 Wave 2 Runtime Bindings Across Existing Omega Engine Packages (`PROD-P1`..`PROD-P5`)

Without adding any new application modules under `omega_engine_applications/wdp_products/`, Wave 2 molds the existing Omega Engine runtime packages (`omega_engine_pfp`, `omega_engine_cognitive_operations`, `omega_engine_epistemic_immune_system`, and `omega_engine_woland`) around the verified WDP kernel and Wave 1 contracts via Clean Architecture `use_cases/` ports and `infrastructure/` adapters:

| DAG Node | Omega Engine Package | Clean Architecture Use-Case Port (`use_cases/`) | WDP Reference & Contract Adapter (`infrastructure/`) | Work Packet & Verification Suite |
| :--- | :--- | :--- | :--- | :--- |
| **`PROD-P1`** (Abstention & Impossibility Governor) | `omega_engine_pfp` | `omega_engine_pfp/use_cases/abstention_governor.py` (`AbstentionGovernorPort`, `EvaluateAbstentionGovernorUseCase`) | `omega_engine_pfp/infrastructure/wdp_abstention_governor_adapter.py` (`WdpAbstentionGovernorAdapter` binding `certified_progress.observation.refine_observation` / `quotient_model`, `WdpAbstentionGovernor`, and `WdpReceiptIssuer`) | `omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/000_witnessed_difference_programme/code/derivation_controls/prod_p1/`, `omega_engine_applications/tests/test_wave2_runtime_bindings.py` |
| **`PROD-P2`** (Provenance & Measurement Output Gate) | `omega_engine_cognitive_operations` | `omega_engine_cognitive_operations/use_cases/provenance_output_gate.py` (`ProvenanceMeasurementRequest`, `ProvenanceOutputGatePort`, `evaluate_provenance_output_gate`) | `omega_engine_cognitive_operations/infrastructure/wdp_provenance_output_gate_adapter.py` (`WdpProvenanceOutputGateAdapter` binding 12-step G.5 `WdpOutputGate`, `witnessed_difference.measurement.measure`, `verify_measurement_replay`, and `WdpReceiptIssuer`) | `omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/000_witnessed_difference_programme/code/derivation_controls/prod_p2/`, `omega_engine_applications/tests/test_wave2_runtime_bindings.py` |
| **`PROD-P3`** (Transferable Guard / Antibody Library) | `omega_engine_epistemic_immune_system` | `omega_engine_epistemic_immune_system/use_cases/transferable_guard_library.py` (`GuardTransferRefusal`, `GuardTransferEvaluationRequest`, `TransferableGuardLibraryPort`, `evaluate_guard_transfer`) | `omega_engine_epistemic_immune_system/infrastructure/wdp_transferable_guard_adapter.py` (`WdpTransferableGuardAdapter` binding `WdpGuardTransferChecker`, `rejection_reuse.core` / `trace_checker`, `evaluate_pilot_p3_kill_conditions`, and `WdpReceiptIssuer`) | `omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/000_witnessed_difference_programme/code/derivation_controls/prod_p3/`, `omega_engine_applications/tests/test_wave2_runtime_bindings.py` |
| **`PROD-P4`** (Observation-Budget & Future-Preserving Planner) | `omega_engine_cognitive_operations` | `omega_engine_cognitive_operations/use_cases/observation_budget_planner.py` (`ObservationBudgetRequest`, `ObservationBudgetPlannerPort`, `plan_observation_budget`) | `omega_engine_cognitive_operations/infrastructure/wdp_observation_budget_adapter.py` (`WdpObservationBudgetAdapter` binding `WdpObservationPlanner`, `realizable_observation.core.construct` / `checker.check_construction`, and `WdpReceiptIssuer`) | `omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/000_witnessed_difference_programme/code/derivation_controls/prod_p4/`, `omega_engine_applications/tests/test_wave2_runtime_bindings.py` |
| **`PROD-P5`** (Continuous Claim-Ledger Certification) | `omega_engine_woland` | `omega_engine_woland/use_cases/claim_ledger_certification_use_case.py` (`ClaimLedgerEntrySpecV1`, `ClaimLedgerCertificationPort`, `evaluate_claim_ledger_certification`) | `omega_engine_woland/infrastructure/wdp_claim_ledger_certification_adapter.py` (`WdpClaimLedgerCertificationAdapter` binding `WdpCertificationService`, `map_claim_status`, `validate_claim_map`, and `WdpReceiptIssuer`) | `omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/000_witnessed_difference_programme/code/derivation_controls/prod_p5/`, `omega_engine_applications/tests/test_wave2_runtime_bindings.py` |

---

## 3. Convergence of the CODA Atlas Across Physical & Mathematical Estates

A central structural finding of the repository is that six domains developed across `omega_engine_atlas/coda_atlas/F004_papers/` instantiate the **same five relational invariants**:

```mermaid
flowchart LR
    subgraph Core["Primitive Relational Spine (WDP & PO-000)"]
        R1["1. Distinction & Congruence Quotient\nX / ~_O and coarsest behavioral congruence"]
        R2["2. Cochain Coboundary & Cycle Quotient\nC^0 -> d_0 -> C^1 -> d_1 -> C^2\nPhi_1([w]) = min ||w - d_0 a||_1"]
        R3["3. Local Green / Global Red Gap\nker(W_e) != 0 or marginal blindness\nD_e = 0 while global I(s) > 0"]
        R4["4. Phase / Sign Fiber Holonomy\nU(1), Z_2, or stabilizer parity\nin the kernel of coarse projection"]
        R5["5. P1-P5 Witnessed Governance\nTyped refusal, G.5 provenance,\nantibody transfer, budget & ledger"]
    end

    PO["002_projection_obstruction\n(PO-000 v6.9.16)"]
    FQM["006_finite_qm &\n003_quantum_foundations (204..212)"]
    FSP["008_fsp\n(Meron & Hubbard Sign Problem)"]
    MAJ["009_ms_majorana\n(Microsoft Majorana Problem)"]
    MUB["010_mub6\n(Dimension-6 MUBs)"]

    Core --> PO
    Core --> FQM
    Core --> FSP
    Core --> MAJ
    Core --> MUB
```

### Cross-Estate Structural Correspondence Table

| Relational Invariant | `001` WDP & `002` `PO-000` | `006_finite_qm` & `003` (`204..212`) | `008_fsp` (Meron & Hubbard) | `009_ms_majorana` (`MAJ-C1..C20`) | `010_mub6` (`MUB6-C01..C37`) |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **1. Distinction & Congruence Quotient** | Observation kernel $\ker(\mathcal{O})$, coarsest belief congruence (`WDP-CHS-P08`/`P12`), and two-level incidence poset $\mathcal{P}_{\le 2}(V)$ (`PO-000` Thm 4.3.A). | Static sufficiency $p(x)=p(y)\Rightarrow q(x)=q(y)$ (`FQM-E6`) and autonomous Krylov row-space closure $\mathcal{O}_*$ (`quantum_to_classical_descent`). | Flip-orbit congruence `PARTITION BY state_orbit_hash` (`MeronCharacter.lean`: `MSP-01..03`) vs. sign-odd observable breakdown (`WDP-21-16-FSP`). | Detector projection kernel `MeasurementProjection` (`MAJ-C1`, `MAJ-C10`) and syndrome observer quotient $(\mathcal{E}-\mathcal{E})\cap\ker Q \subseteq B$ (`WDP-21-16-MAJORANA`). | Gauge/dephasing quotient `ZeroRel` (`TargetA7ZeroRelVariety.lean`), 6-chart minor cover (`MUB6-C21`), and flat-moment equivalence (`MUB6-C36`). |
| **2. Cochain Coboundary & $\Phi_1$ Cycle Quotient** | $\ell_1$ cycle-repair quotient $\Phi([\omega]) = \inf_\alpha \|\omega - d_0\alpha\|_1 = \sup_{\gamma\in Z_1, \|\gamma\|_\infty\le 1}\langle\gamma,\omega\rangle$ (`PO-000` Thm 7.12) and guarded $\Phi_1$ descent (`finite_routing.py`). | Exact sequence $0 \to B\cap K \to K \to (K+B)/B \to 0$ separating raw invisibility $h$ from quotient unsoundness $k-h$ (`FQM-E7..E9`). | RREF linear coboundary normalizer $N_D(c)$ & spanning-forest $\mathbb{F}_2$ switching normal form $N_T(s)$ (`NormalFormLaws.lean`, dual witness $\Phi_1=5/2$). | $\mathbb{F}_2$ complex $C^0 \xrightarrow{d_0} C^1 \xrightarrow{d_1} C^2$ with $O(n^3)$ trichotomy (`Exact`, `ClosedResidual`, `OpenObstruction`, `MAJ-C2..C4`) and $\ell_1=\ell_2$ Hamming weight (`MAJ-C17`). | Directed nerve cochain coboundary & 4D Bianchi nilpotency $d_3(d_2 F)=0$ (`Discrete4DBianchiSpectralContraction.lean`), fenced from full $\mathrm{CHM}(6)$ coverage (`WDP-21-16-MUB6`). |
| **3. Local Green / Global Red Visibility Gap** | Full edge coverage with $\delta_e(s)\in\ker(W_e)$ gives $J^\alpha(s)=0$ while $I(s)>0$ (`PO-000` §7.4, `po000_l004_observer_visibility.lean`). | Local marginal compatibility with non-PSD global frame reconstruction (`H054` Rayleigh quotient $-1/2$) or nonzero $H^1$ (`qm_gomc_07_lggr_composition`). | 3-leaf star site graph is a tree ($b_1=0$, Local Green), yet 2-fermion Fock graph has a 6-hop exchange cycle with CAR product $-1$ (`CLAIM-HUBBARD-003`, Global Red). | Vanishing face syndrome $d_1\omega=0$ (Local Green) on cylinder ($\dim H^1=1$) and torus ($\dim H^1=2$) hides non-contractible logical cycles (`MAJ-C11`, `MAJ-C12`). | Local slice/box exclusions (`CONTRACTED_UNRESOLVED_BOX`, `MUB6-C27`) and weak projector countermodels (`zeroActionInterfaceModel`, `MUB6-C34`) fail to close global quartet varieties. |
| **4. Phase / Sign / Stabilizer Obstruction** | $k$-body parity cumulants ($\kappa_k\ne 0$ with $\kappa_{\le k-1}=0$, Thm 5.17.A) and girth-$\ge 4$ graph states where $\rho_{uv}(t_*)=I_4/4$ yet $(d+1)$-body stabilizer forces $\mathrm{dist}(\rho,\mathcal{M})\ge r_d^{\mathrm{Q}}$ (Thm 7.11). | Phase-blind $L^1$ report fiber (`QuotientFiber.lean`), $U(1)$ walk holonomy cross-term (`207:QM207-C3`), and Mermin-Peres / Cabello $\mathbb{F}_2$ 2-cochain contextuality (`206:QM206-C6`, `209:QM209-C3`). | Meron flip-orbit sign cancellation (`MeronClusterInvolution.lean`) and Hubbard palindromic positivity ($\eta T\eta T=I$) vs. doped/frustrated negative-determinant witnesses (`CLAIM-HUBBARD-005..011`). | Kitaev sweet-spot edge-mode decoupling, $\mathbb{Z}_2$ fermion parity, Pfaffian sign, and Ising fusion $d_\sigma^2=2$ (`MAJ-C6..C9`, `MajoranaGinCore.lean`). | $U(1)^6$ Hadamard phase fibers, `Fin 4` parity cancellation ($1+(-1)^{\alpha_2(m)}=0$, `MUB6-C06`), and isolated Tao matrix $S_6$ breaking all 20 balanced masks with Eisenstein norm $9$ (`MUB6-C07`). |
| **5. Self-Maintaining Reasoning Gates (P1–P5)** | Kernel + P1–P5 frames, G.5 12-step gate, Q.4 antibody amortization, §14.7 future-preserving observation, Ch. 20 5-status claim lattice. | Group Parameter & Entropy Dichotomy (`GroupParameter.lean`, `EntropyDichotomy.lean`) refusing transcendental parameters on algebraic carriers; 834-row audited claim ledger. | Explicit withdrawal of leaked LLM pilot claims (`MSP-17`), false sign bound counterexample (`normal_form_audit.md`), and hyperplane budget cap $\binom{m}{r}\le 10^5$. | Retraction of legacy $\dim H^1=0$ carrier (`MAJ-C13`), Gray-code traversal budget cap degrading to `ClosedResidual` (`MAJ-C15`), and bath transfer bounds (`MAJ-C18..C20`). | Publication gate set to `NO-GO` while `G1` is `OPEN` and `R6,R7` are `NOT_A_CERTIFICATE` (`MUB6-C08`); Antibody `#A-G1-001` blocking unconstrained $I_{55}$ claims on $S_6$; IEEE-754 search quarantined (`DOC-MUB6-PROVENANCE-BRIDGE-001`). |

---

## 4. Incremental Molding Roadmap

1. **Wave 1 (Completed in PR #940 — Documentation & Verification Suite)**:
   - Verify `PROD-P4-KILL`, `PROD-KERNEL`, `PROD-KERNEL-ROUTING`, `REV-SMRM-P1-QUOTIENT`, `REV-SMRM-P2-NUMERAL`, `REV-SMRM-P3-MINE`, and `REV-SMRM-P4-FUTURE` directly against the WDP reference implementations and contract schemas (`omega_engine_applications/tests/test_wave1_derivations_and_architecture.py`).
2. **Wave 2 (Completed — Top-Level Pillar Closures `PROD-P1`..`PROD-P5`)**:
   - Bound the existing Omega Engine runtime packages (`omega_engine_pfp`, `omega_engine_cognitive_operations`, `omega_engine_epistemic_immune_system`, `omega_engine_woland`) to the verified WDP reference checks and `wdp_products` contract protocols (`omega_engine_applications/tests/test_wave2_runtime_bindings.py`).
3. **Wave 3 (Cross-Estate Source Reconciliation & Remaining WDP Formalization)**:
   - Reconcile remaining ledger/documentation conflicts across `006_finite_qm`, `007_finite_to_continuum`, `009_ms_majorana`, and `010_mub6` (`PLAN-QP-C1`..`PLAN-QP-C9`, `BRIDGE-MUB6-COVERAGE`, `BRIDGE-CLOSURE-RATIO-LOWER`).

