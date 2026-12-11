# 04 — Managing DDC Outputs & Building Woland Tasks on $C^0 \to C^1 \to C^2 \to \dots \to C^k$ Prime Algorithms

**AuthorityEffect:** None.  
**Status:** Design Specification (Pillar 4)  
**Source Baselines (Read-Only):**
- **`[ANOMALON_1ccfd859cc]`**: `C:\Users\a343o\source\repos\anomalon` on `fix/reconcile-local-wip-security-ea049b0a` @ `1ccfd859ccfd9f074571f4a463ada4dd6c7b280e`
- **`[CODEX_PFP_d8260ceb]`**: `experiments/pfp/` in `omega_codex`
- **`[CODEX_WOLAND_REVIEW]`**: `experiments/woland/` (`00_INDEX.md`–`08`, `90_DECOMPOSITION_AND_RECOMPOSITION_BLUEPRINT.md`, `FILE_COVERAGE_LEDGER.md`)
- **`[FROZEN_V0.0RC]`**: `experiments/woland/_archive/` (untouched historical snapshot)

**Scope Fence & Tagging Convention:**
- **`[EXISTING_OBSERVED]`**: Symbols, types, functions, invariants, and runtime behavior directly observed on disk in `[ANOMALON_1ccfd859cc]` or `[CODEX_WOLAND_REVIEW]`.
- **`[PROPOSED_DESIGN]`**: Target recomposition contracts, integration seams, and closed-loop workflows proposed for future implementation; not yet wired as a single end-to-end runtime.
- **`[OPEN_RESIDUAL]`**: Known gaps, unimplemented obligations, non-authoritative shells, or unproved converses explicitly preserved without smoothing over them.

**Terminology Contract (`Terms`):** A result has force only on declared **`Terms`** (`holds_on`, `supplies_terms`, `Receipt`) agreed between parties. Where inspected Rust code retains legacy `admit` / `AdmissionRefusal` / `AdmittedDeclaration` / `LicensedLiftAdmission` identifiers, exact code symbol names are preserved verbatim in backticks while their operational meaning is governed by `Terms`.

---

## Claim Hygiene Summary

1. **What this document supports:** A source-grounded architectural specification of (a) Discrete Deformation Calculus (`DDC`) output types, parsers, episode/cycle detectors, and DFA dialects in `omega_wdp::ddc` and `omega_woland::stage::ddc_tape_evaluator`; (b) the finite $C^0 \to C^1 \to \dots \to C^k$ cohomological/homological/sheaf/LGGR stack across `omega_wdp`, `omega_homology`, `omega_holonomy`, `omega_sheaf_theory`, `omega_local_green_global_red_lggr`, and `omega_higher_category_theory`; (c) the Prime Algorithms (`Prime -1`, `Prime 000`, `Prime 001`, `Prime 002`) and their exact lift/continuation laws; (d) how `omega_woland`, `omega_woland_bench`, `WF_RESEARCH_PFP`, and `omega_wdp_action_host` construct tasks on this substrate; and (e) the existing and proposed LLM-free exact solving and deterministic structural learning loops.
2. **What it does not support:** Runtime execution results on `[ANOMALON_1ccfd859cc]`, general soundness of `adequacy.rs` (`BSC-CERT` remains open), Lean 4 mechanization of the connected-context seat-cover converse (`WSC-11` / `G4`), learned cross-domain operand transfer (T6 `relation_roles` is host-supplied), or automated authority promotion (all components emit `AuthorityEffect::None` and require external host/human authorization).
3. **Narrowest defensible claim:** `[ANOMALON_1ccfd859cc]` already implements type-enforced `AdmittedDeclaration`, `StepPermit` / `TerminalPermit` linear caps, exact `BigRational` / $\mathbb{F}_2$ cochain and functional certifiers, and host-sovereign Woland/bench harnesses under `AuthorityEffect::None`, while leaving explicit gaps (`PrimeDescentCoordinator` detached from `Prime 002`, `DDCTapeEvaluator` using `Rational64` vs `DdcTapeParser` using `BigRational`, `G1`–`G10` seat-cover residuals, and `adequacy.rs` never returning `Adequate`) that define concrete integration targets for recomposition.
4. **Next verification/test needed:** Rebase/verify the workspace build (`cargo test --offline` on `omega_wdp`, `omega_homology`, `omega_holonomy`, `omega_sheaf_theory`, `omega_local_green_global_red_lggr`, `omega_woland`, `omega_woland_bench`, `omega_solvers`, `omega_functional`, `alpha_engine`), then write and run a cross-crate integration test (`[PROPOSED_DESIGN]`) wiring `PrimeDescentCoordinator` through `admit` -> `can_continue_n` -> `write_step` -> `terminalize` on a `BinaryCochainSegment` degree climb ($C^1 \to C^2$) and verifying refusal when `SameCarrierExhaustion` or `DetectorAdequacy` is violated.

---

## 1. Managing DDC (Discrete Deformation Calculus) Outputs

### 1.1 Canonical 8-Letter Alphabet & Typed Step Discipline `[EXISTING_OBSERVED]`

The DDC operational alphabet is defined in **one** single source of truth in `omega_types::ddc_op` (`omega_types/src/ddc_op.rs`, re-exported by `omega_wdp::ddc::ddc_alphabet` and `omega_operad_canon`; enforced against duplication by `tests/omega_wdp/test_ddc_single_alphabet.rs`):

| Letter | Variant (`DdcOp`) | Operational Role | Key Invariant / Constraint |
|---|---|---|---|
| `E` | `ExactRepair` | Discharge defect outright ($\text{residual} \to 0$) | Requires `residual == 0 && phi1 == 0 && gamma2 == 0` (`assign_letter`); witness dominance forbids `E` when $\Gamma_2 > 0$. |
| `R` | `ResidualProjection` | Carry forward what repair could not remove | Must not move $\Phi_1$ (`after.phi1 == before.phi1` in `assign_letter`; `prime_algorithm_0` step 5/10). |
| `C` | `ContextExposure` | Declare/split carrier and its 2-window | Required before measuring $\Phi_1, \Gamma_2$ (`Prime 000` admission). |
| `I` | `Integration` | Append to the local ledger | Records declared slots, post-terminal notes, or step integration. |
| `Λ` | `Lift` | Structural lift / carrier extension (`"Λ" \| "\\Lambda" \| "Lambda" \| "Meta"` in `from_letter`; strict `"Λ"` in `from_canonical_letter`) | Lift trigger is not lift license; requires `step9_licensed_lift_gate` + `NineUpLiftBits` + `SameCarrierExhaustion`. |
| `D` | `Descent` | Descent / re-index (e.g., refine window $P_n \to P_{2n}$) | Requires non-empty `LossLedger` and reduction in $\Phi_1$ or $\Gamma_2$ (`is_descent_transition`). |
| `M` | `Refusal` | Typed refusal (lawful terminal) | Emitted on invalid witness, refusal reason, or $\Phi_1 = 0 \land \Gamma_2 > 0$ incongruence. |
| `T` | `Terminalize` | Terminalization | Records terminal status (`AuthorityEffect::None`); absorbing in `DdcTapeParser` and `DDCTapeDFA`. |

Inside `omega_wdp::ddc::ddc_alphabet`:

- **`DdcStep` & `StepOutcome`:** Every `DdcStep { op: DdcOp, outcome: StepOutcome }` is structurally required to carry either `StepOutcome::Executed { log: String }` or `StepOutcome::RefusedToExecute { reason: RefusalReason }`. A logless transition cannot be constructed.
- **Closed `RefusalReason` Vocabulary (10 variants):**
  - `REFUSED_INVALID_WITNESS`
  - `REFUSED_BUDGET_EXHAUSTED`
  - `REFUSED_NON_ZERO_CURL`
  - `REFUSED_UNLICENSED_LIFT`
  - `REFUSED_LIFT_TRIGGER`
  - `REFUSED_MISSING_LOSS_LEDGER`
  - `REFUSED_MISSING_RECEIPT`
  - `REFUSED_REQUIRES_LIFT`
  - `REFUSED_DETECTOR_INADEQUATE`
  - `REFUSED_OPEN_OBSTRUCTION`
- **`DdcTrace` & Hole 7 Closure (`emit_gated_terminal` vs `emit`):**
  - `DdcTrace::emit(&mut self, step)` appends steps on the raw path; emitting `DdcOp::Terminalize` via `emit` yields `TraceTerminal::UnverifiedTerminal` rather than `TraceTerminal::Terminalized`.
  - Only `DdcTrace::emit_gated_terminal(&mut self, step)` sets `gated_terminal = true` to produce `TraceTerminal::Terminalized` (closing Hole 7).
  - **Out-of-Window Import Firewall (`DdcTrace::import`):** There is deliberately no `DdcOp` variant for an external theorem/continuum import (e.g., Gleason's theorem, continuum path integral). Calling `trace.import(what)` forces `trace.terminal()` to return `TraceTerminal::OracleNeeded { import }`, and `terminal()` checks `self.oracle` *first* so appending `T` later cannot erase an outstanding oracle dependency.
  - **No-Authority Firewall (`OE010-04`):** `DdcTrace::authority_effect(&self)` unconditionally returns `AuthorityEffect::None`.

### 1.2 Dual Trace Schemas, Host Letter Assignment & Exact Rational Tape Parsing `[EXISTING_OBSERVED]`

```text
  Raw JSONL / Runtime Steps
     │
     ├──► DdcTraceStep / DdcStepRowV1 (ddc_trace.rs)
     │      - compute_ddc_row_hash (SHA-256 over seq, letter, actor, before, after, witness, refusal, prev_step_hash)
     │      - assign_letter(before: &StateMetrics, after: &StateMetrics) -> DdcOp
     │      - TraceLogger appends JSONL with authority_effect: "None"
     │
     └──► DdcTapeParser (parser.rs)
            ├── parse_jsonl / parse_records
            ├── parse_fraction_str / parse_residual_field (BigRational, MAX_DECIMAL_EXPONENT = 4096)
            │     └─ Refuses JSON floats, "NaN", "inf", "1/0" -> INVALID_RESIDUAL_TEXT
            ├── SHA-256 chain check (parent_sha256 == prev_record_sha256) -> HASH_CHAIN_BROKEN
            ├── Candidate law verification:
            │     1. CanonicalAlphabet (letter in {E, R, C, I, Λ, D, M, T})
            │     2. TerminalAbsorbing (no letter after T)
            │     3. ExactRepairIncreasedPhi1 (step E may not raise phi_1)
            └── Outputs DdcTapeReceipt (exact residual_delta, residual_effect, authority_effect: "None")
```

Key implementation details verified in `omega_wdp::ddc::parser` and `ddc_trace`:
- **No-Float Residual Ingress (`parser.rs`):** `parse_residual_field` accepts JSON `null` (`None`), JSON integers (exact `BigRational::from_integer`), or strings parsed via `parse_fraction_str` (`"p/q"` or exact decimal `[+-]d[.d][(e|E)[+-]d]` bounded by `MAX_DECIMAL_EXPONENT = 4096` so `"0.1"` becomes `1/10`, never binary IEEE-754). Any JSON non-integral number (such as `0.1`), boolean, array, or `"NaN"`/`"inf"`/`"1/0"` fails closed with `DdcParserRefusal { code: "INVALID_RESIDUAL_TEXT", ... }`.
- **Residual Contraction Classification:** `DdcTapeReceipt` computes `residual_delta = terminal_total - initial_total` over `BigRational` (`phi_1 + gamma_2`) and classifies `residual_effect` into `"exact"` (`terminal_total == 0`), `"contractive"` (`delta < 0`), `"non_contractive"`, or `"unknown"`, while keeping `authority_effect == "None"`.
- **Host Letter Assignment (`ddc_trace.rs::assign_letter`):** Enforces a strict precedence order: `is_terminal -> T`, `refusal.is_some() -> M`, `is_licensed_lift -> Λ`, `has_carrier && !before.has_carrier -> C`, `is_descent_transition -> D`, `residual == 0 && phi1 == 0 && gamma2 == 0 -> E`, `residual == 0 && (gamma2 > 0 || phi1 > 0) -> M` (witness dominance), `residual > 0 && phi1 == before.phi1 -> R`, else `I`.

### 1.3 Episode Segmentation, Futile Cycle Detection, N-Gram Mining & DFA Dialects `[EXISTING_OBSERVED]`

1. **`EpisodeSegmenter` (`omega_wdp::ddc::episode`):**
   - Opens an `ObstructionEpisodeV1` whenever `after_phi1 > 0 || after_gamma2 > 0`.
   - Closes on `M` -> `EpisodeStatus::Refused`, `T` -> `EpisodeStatus::Terminalized`, or `after_phi1 == 0 && after_gamma2 == 0` -> `EpisodeStatus::Resolved`.
   - **Witness Dominance Invariant:** If `after_phi1 == 0` while `after_gamma2 > 0`, the episode **never** resolves; it remains `EpisodeStatus::OpenObstruction` so $\Phi_1 = 0$ cannot mask an open closure defect $\Gamma_2 > 0$.
2. **`MoveNetwork` (`omega_wdp::ddc::move_network`):**
   - Represents deformation trajectories as a directed graph of `MoveNode { state_id, phi1, gamma2 }` and `MoveEdge { from_state, to_state, action_rune, token_cost, delta_phi1, delta_gamma2 }`.
   - `detect_futile_cycles()` performs bounded DFS (up to path length `8`) and records deduplicated canonical rotations of simple cycles satisfying `net_delta_phi1 == 0 && net_delta_gamma2 == 0 && total_token_cost > 0` (`FutileCycle { is_futile: true, ... }`).
   - `count_cycle_traversals(trajectory, cycle)` measures how many times a trajectory traverses a known futile loop.
3. **`mine_ddc_ngrams` (`omega_wdp::ddc::motif`):**
   - Deterministically counts exact $n$-grams up to `max_n.min(6)` across DDC operational words (`DdcMotifLedgerV1` with `BTreeMap<usize, BTreeMap<String, u64>>` and `authority_effect: "None"`).
4. **`DDCTapeDFA` & `DdcTapeEvaluator` (`omega_woland::stage::ddc_tape_evaluator`):**
   - Validates letter-algebra tapes across three versioned dialects (`DdcDialect`):
     - `LegacyV1`: allows `M` followed by `T` (or end-of-tape); complete tape ends in `T`; `T` is absorbing (`DDC_DFA_VIOLATION` on trailing letters).
     - `OearsV1`: `M` is itself terminal and cannot be followed by any letter (including `T`); complete tape ends in `T`.
     - `ExperimentalZV1`: tape must start with `E` or `R`, replaces `M` with `Z`, requires `Z` and `I` to transition strictly to `T`, and requires complete tapes to end in `T`.
   - **Checkpoints, Rollback & Compensation Branches:** `DdcTapeEvaluator` maintains `Rational64` step histories (`sliding_window_metric`, `sliding_window_gamma2`), validates `parent_sha256 == head_sha256` per step, supports `checkpoint()` -> `rollback(idx, reason)` (archiving `RolledBackStep`s and appending a hash-chained `"rollback"` record), and supports `record_compensation_branch(branch_id, steps)` (refusing duplicate branch IDs with `DDC_DIVERGENT_BRANCH` and requiring `authority_effect == "None"`).

### 1.4 Cross-Cutting DDC Alignment `[OPEN_RESIDUAL]` & `[PROPOSED_DESIGN]`

- **`[OPEN_RESIDUAL]` Metric Type Split & Dialect Duplication:** `omega_wdp::ddc::parser` uses arbitrary-precision `BigRational` (`phi_1`, `gamma_2`), `omega_wdp::ddc::episode` / `ddc_trace::StateMetrics` use `u64`, `move_network` uses `i64`, and `omega_woland::stage::ddc_tape_evaluator::DdcTapeEvaluator` uses fixed-width `Rational64` (`i64` numerator/denominator, refusing overflow with `DDC_METRIC_OVERFLOW`). Similarly, `DdcTapeParser` hardcodes `TerminalAbsorbing` and `ExactRepairIncreasedPhi1` over `"E".."T"`, whereas `DDCTapeDFA` encodes dialect-specific terminal rules (`LegacyV1` vs `OearsV1` vs `ExperimentalZV1`).
- **`[PROPOSED_DESIGN]` Unified DDC Output Pipeline:** Route all runtime DDC emission through one canonical producer that (1) emits `DdcStep` / `DdcStepRowV1` using `omega_types::ddc_op::DdcOp`, (2) parses residuals with `BigRational` (`parser::parse_fraction_str`) while keeping `Rational64` only as an explicit bounded fast-path view, (3) feeds completed tapes automatically into `EpisodeSegmenter` -> `MoveNetwork::detect_futile_cycles` -> `mine_ddc_ngrams` as part of post-round digestion (`AuthorityEffect::None`), and (4) binds `DdcDialect` explicitly into `SwarmSpecialization` so `OearsV1` and `LegacyV1` rules cannot be mixed silently within one run.

---

## 2. Cohomological Infrastructure: $C^0 \to C^1 \to C^2 \to \dots \to C^k$

### 2.1 Exact Multi-Degree Cochain, Homology, Holonomy, Sheaf & LGGR Stack `[EXISTING_OBSERVED]`

The workspace distributes the $C^0 \to C^1 \to \dots \to C^k$ mathematical substrate across six specialized crates, all fenced to `AuthorityEffect::None`:

| Layer / Crate | Key Types & Operations | Mathematical Scope | Known Bounds / Residuals |
|---|---|---|---|
| **`omega_wdp::ddc::mod`** (2-window $C^0 \to C^1 \to C^2$) | `Cochain0<V>`, `Boundary1<V>`/`Cochain1<V>`, `FiniteWindow<V>`, `FiniteWindowScan<V>`, `FiniteLambdaStepCertificate`, `FiniteLambdaLedger::require_chained` | Signed oriented-edge $\ell^1$ tension (`checked_l1_tension`), $\Gamma_2$ triangle closure (`checked_gamma2`), PaperFOC005 monotone multi-step chain validation. | Rejects `i64::MIN` in `Boundary1` to keep signed reads total; `FiniteDiagnostic` carries `UnverifiedScalarClaim` provenance until bound via `omega_functional`. |
| **`omega_wdp::ddc::degree_tower`** ($C^{k-1} \to C^k \to C^{k+1}$ over $\mathbb{F}_2$) | `BinaryLinearMap`, `BinaryCochainSegment`, `DegreeDiagnostic`, `DegreeTrichotomy`, `DetectThenRepairPacket::verify`, `simplex_boundary_segment` | Verifies $d_k \circ d_{k-1} = 0$ on basis vectors (`CochainIdentityViolation`), computes exact binary $\Phi$ (`Phi1Functional::binary`) and $\Gamma$ (`Gamma2Functional::binary`), classifies `Exact` / `StabilizedSurvivor` / `Open`, verifies minimal-Hamming `DetectThenRepairPacket`. | Supports simplex boundaries from degree $1$ up to `MAX_SIMPLEX_DEGREE = 62`; exhaustive binary domain search capped at `MAX_EXHAUSTIVE_DOMAIN_DIM`. |
| **`omega_homology`** | `F2ChainComplex` (`f2_cohomology.rs`), `invariant_factors` (`smith_normal_form.rs`), `SpectralDegreeWitness` (`spectral_sequence.rs`), `GraphCohomologyF2`, `homological_perturbation`, `mayervietoris_ss` | Exact $\mathbb{F}_2$ chains/cocycles/coboundaries/$H^k$ and lift torsors over $Z^k$ and $H^k$; integer SNF torsion $\bigoplus \mathbb{Z}/d_i$; Mayer-Vietoris & spectral page degree drop checks. | SNF refuses `i128` overflow (`TorsionError::OverflowCeiling`); `spectral_sequence.rs` is marked best-effort shell; TDA modules are best-effort shells unless marked otherwise. |
| **`omega_holonomy`** | `DiscreteConnection`, `curvature_commutator`, `group_commutator`, `plaquette_curvature`, `verify_discrete_bianchi_identity`, `ConnectionLaplacian`, `signed_transport` | Non-abelian/abelian discrete gauge transport, plaquette curvature $F_\Box = U(\partial \Box) - I_d$, Lie/group commutators, discrete Bianchi product check. | `verify_discrete_bianchi_identity` requires caller-transported loops to one common basepoint for non-abelian connections (`Q8` tetrahedron counterexample noted in doc). |
| **`omega_sheaf_theory`** | `CechCochain`, `cech_coboundary_rational`, `compute_cech_h0`, `compute_cech_h1_obstruction`, `FunctionCover`, `glue_on_union`, `classify_presheaf_gluing`, `TriangleCechSquare` | Exact rational Čech $H^0$/$H^1$ on nerve covers, unique function gluing vs overlap incompatibility, general presheaf fiber classification (`0` / `1` / `>1`), `ReportQueryProblem` ($f \circ E = q$). | Depends on `omega_category_theory::finite_report_descent` / `finite_report_query`; empty overlaps cannot be ignored for general presheaves. |
| **`omega_local_green_global_red_lggr`** (`omega_epk`) | `lggr_engine` (`FormalExponent`, `GluingDefect` $\Delta_E$), `lggr_iv` (`check_completion_reflection`), `lggr_v` (`check_soundness`), `lggr_vi` (`check_postprocessing_and_probing`), `adequacy.rs` | Symbolic `FormalExponent` ($c \cdot e^{-\beta A}$ over $\mathbb{Q}$, zero `exp` calls); LGGR V exact `BigRational` rank soundness $\operatorname{rank}(QD) = \operatorname{rank}(D)$ with witness $v \in \ker(QD)\setminus \ker(D)$; LGGR VI postprocessing monotonicity & Gram match. | `MAX_LGGR_CELLS = 4096`; `[OPEN_RESIDUAL]` `adequacy.rs` never returns `Adequate` (`BSC-CERT` open; `DetectorAdequacyVerdictKind` stops at `NumericallySupported` / `NumericalUnresolved`). |
| **`omega_higher_category_theory`** | `check_pentagon_coherence`, `ExchangeQuadruple`, `operadic_nerve` (`ColouredOperad`, `fill_inner_horn_2_1`), `dendroidal_set`, `dg_category`, `double_category`, `stable_infinity` | Bicategory pentagon/triangle checks, middle-four interchange, coloured operadic nerve to quasi-categories with constructive inner horn 2-1 filler under `OperationLimits` (`reserve_exact`). | Finite bounded verification only; zero floats. |

### 2.2 Decision Criterion: When & How to Push Onward from $C^0 \to C^1 \to C^2$ to Higher $C^k$ `[EXISTING_OBSERVED]`

A core architectural invariant across `omega_wdp::ddc::degree_tower` and `omega_wdp::prime_algos::prime_algorithm_2` is that **failing to resolve at degree $n$ does not license climbing to degree $n+1$ or lifting the carrier**. Pushing onward is governed by a strict 3-branch trichotomy plus explicit constructive gates:

```text
  Current Degree Segment C^{k-1} ──d_{k-1}──► C^k ──d_k──► C^{k+1}  (with d_k ∘ d_{k-1} = 0)
         │
         ▼  diagnose(residual) -> (Phi_k, Gamma_{k+1})
         │
         ├──► Branch 1: Exact (Phi == 0, Gamma == 0)
         │      └─ No climb needed; same-carrier repair exists (E) or already exact.
         │         Eligible for ObligationClosure + Gamma2Zero -> Terminalize (T).
         │
         ├──► Branch 2: Open (Gamma > 0)
         │      └─ Cochain is NOT a cocycle (closure defect live).
         │         Action: Stay at degree k; execute ResidualUpdate (E / D) reducing Gamma -> 0.
         │         Verified by DetectThenRepairPacket::verify (after == Exact, cost == Phi).
         │
         └──► Branch 3: StabilizedSurvivor (Phi > 0 AND Gamma == 0)
                └─ Genuine cohomology class [r] ∈ H^k ≠ 0!
                   NEVER repairable by same-carrier ResidualUpdate.
                   Must pass BOTH Decision Gates to push to C^{k+1} or CarrierLift (Λ):
                     │
                     ├── Gate A (Higher-Degree Continuation: CanContinue_n in Prime 002)
                     │     1. Exhibit (n+1)-dim obligation: ObligationWitness::exhibit(..., deg > n, scope)
                     │        [Law 1: NoDegreeLaundering]
                     │     2. Revalidate detector at exact new degree (not >=):
                     │        DetectorAdequacy::by_running(detector, claim, counterclaim, deg, scope)
                     │        [Law 5: DetectorRevalidation]
                     │     3. Keep claims above n_0 explicitly conditional:
                     │        claims_above_n0_are_conditional == true
                     │        [Law 6: FirstUnresolvedDegreeHonesty]
                     │     4. Maintain residual non-increase (or book audited LossLedger) & budget > 0.
                     │
                     └── Gate B (Carrier Lift / Representation Extension: Λ)
                           1. Exhaust same-carrier space by actually running it:
                              SameCarrierExhaustion::by_searching(candidates, repairs, scope)
                              (Refuses EmptySearchSpace and refuses if any repair exists)
                              [Law 2: NoLiftLaundering; CODA-3: trigger != license]
                           2. Pass step9_licensed_lift_gate(generators, NineUpLiftBits, PaperEr003LiftCertificate)
                              -> Sealed LicensedLiftAdmission (all 9 bits + 7 checklist fields + hashes)
                           3. Bind admission to exhaustion and scope:
                              BoundLiftAdmission::bind(&admission, &exhaustion, scope)
                           4. Book any dropped skeleton data in sealed LossLedger [Law 4: OldSkeletonPreservation]
                              and re-enter target carrier at TransportStatus::Proposed [Prime 001].
```

Notice the distinction enforced in `prime_algorithm_2.rs`:
- **Why `DetectorAdequacy::by_running` checks `ev.detector.degree() == claim.degree` (never `>=`):** Adequacy is degree-relative and carrier-relative; a detector that separates a residual pair at degree 9 provides no evidence at degree 2, and `claim_digest` must match `scope.residual()` so an unrelated pair cannot be laundered into adequacy.
- **Why `SameCarrierExhaustion::by_searching` rejects empty iterators and requires executing the predicate:** A lift trigger (`StabilizedSurvivor`) only reports that $\Phi > 0 \land \Gamma = 0$ on the current probe; `SameCarrierExhaustion` verifies that no repair exists within the declared same-carrier candidate space before `BoundLiftAdmission::bind` can succeed.
- **Why `step9_licensed_lift_gate` refuses deserialization on `LicensedLiftAdmission`:** `LicensedLiftAdmission` derives `Serialize` (for receipts) but deliberately omits `Deserialize` so callers cannot craft JSON admissions bypassing the 9-bit / `PaperEr003LiftCertificate` checks (`exhaustion_trace`, `refusal_or_failure_witness`, `generator_traceability`, `preservation`, `conservativity`, `obstruction_resolution`, `minimality`, `replayability`, `authority_preservation`).

---

## 3. The Prime Algorithms (`omega_wdp::prime_algos`) & Building Woland Tasks on Them

### 3.1 The Prime Triad + Prime -1 Architecture `[EXISTING_OBSERVED]`

```text
  Untrusted Raw Proposal ──► [Prime -1: CandidateProposalV1] (raw_payload_hash, enters_dda_trace=false)
                                     │
                                     ▼  DeclarationFill + justify_cochain + Option<CochainWindow>
                             [Prime 000 Phase 1: admit()] (7-step gate BEFORE any measurement!)
                              ├─ Step 1: carrier non-empty
                              ├─ Step 2: primitive_difference (δ) non-empty
                              ├─ Step 3: zero_rel non-empty
                              ├─ Step 4: cochain justified AND d1 ∘ d0 == 0
                              ├─ Step 7: observer declared (refuses view-from-nowhere)
                              └─ Step 8: witnesses non-empty
                                     │
                 ┌───────────────────┴───────────────────┐
                 ▼ Err(AdmissionRefusal)                 ▼ Ok(AdmittedDeclaration) [private fields]
       to_receipt() -> PrimeTerminal::Refusal    [Prime 000 Phase 2: run_admitted()] (12-step fill)
       (phi1=None, gamma2=None; unmeasured!)      ├─ Steps 1..4: record admitted declarations
                                                  ├─ Step 5: Q¹ residual core
                                                  ├─ Step 6: measure (Φ₁, Γ₂) -> DefectBranch
                                                  ├─ Steps 7..8: observer & witnesses
                                                  ├─ Step 9: step9_licensed_lift_gate (NineUpLiftBits)
                                                  ├─ Step 10: route survivors
                                                  ├─ Step 11: terminalize (PrimeTerminal)
                                                  └─ Step 12: literature compare (post-terminal only)
                                                         │
                                     ┌───────────────────┴───────────────────┐
                                     ▼ (cross-carrier move)                  ▼ (step continuation / halt)
                             [Prime 001: transport()]               [Prime 002: OpenControlState]
                              ├─ Refuses SameCarrier                 ├─ can_continue_n() checks:
                              ├─ Verifies sealed LossLedger          │   9 CONTINUATION_CONJUNCTS
                              │  (empty != absent; >0 counts)        │   + 6 AntiCheatLaws
                              └─ Returns TransportedPacket           │   + BoundedStopping (Budget)
                                 ALWAYS TransportStatus::Proposed    │   + ResidualNonIncrease (same d0)
                                 (_source_was_admitted ignored)      │  -> issues linear StepPermit
                                                                     ├─ write_step() consumes StepPermit
                                                                     │   (StepOp has NO Terminalize!)
                                                                     └─ terminalize() consumes:
                                                                         OpenControlState + TerminalPermit
                                                                         + Gamma2Zero (exact 0 over Q)
                                                                         -> TerminalControlState (T)
```

Key structural invariants across `prime_algos/`:
1. **Prime -1 (`prime_candidate.rs`):** Quarantines raw untrusted proposals in `CandidateProposalV1` (`authority_effect: "None"`, `enters_dda_trace: false`) and records hash-chained transitions across `PrimeStage::{PrimeMinus1, Prime000, Prime001, Prime002}` via `PrimeTraceLogger`.
2. **Prime 000 (`prime_algorithm_0_admission.rs`, `prime_algorithm_0.rs`, `licensed_lift_gate.rs`):**
   - **Compile-time Phase Separation:** `run_admitted` accepts only `&AdmittedDeclaration`, whose fields are private with `admit()` as its sole constructor; measuring $(\Phi_1, \Gamma_2)$ before passing the 7 declaration `Terms` is unrepresentable in Rust.
   - **Provenance Honesty:** `EvidenceProvenance::{FixtureDrivenStructuralDemo, VerifierProduced}` prevents fixture-constant adapters from masquerading as verifier-computed receipts.
   - **Receipt Integrity:** `PrimeAlgorithm0Receipt::authority_is_none()` checks the field rather than hardcoding a constant getter, and `PrimeStepRecord` records `phi1_after`, `gamma2_after`, and `loss_ledger` per step so `R`-invariance and `D`-loss booking are decidable from the receipt (`prime_algorithm_0_conformance.rs`).
3. **Prime 001 (`prime_algorithm_1.rs`):**
   - `transport(...)` accepts `_source_was_admitted: bool` and deliberately discards it for status purposes: `TransportedPacket::status()` is always `TransportStatus::Proposed`.
   - `LossLedger` is sealed on construction (`empty` vs `booked`, rejecting zero-count entries and blank keys as `sound: false`) and commits its scope, entries, and soundness via domain `"oeprm.ledger.v1"`.
4. **Prime 002 (`prime_algorithm_2.rs`):**
   - **No-Rewind Typestate:** `OpenControlState` (alias `ControlState`) is **not `Clone`** and **not `Deserialize`**, blocking state-snapshot rollback evasion; `terminalize` consumes `OpenControlState` by value and returns `TerminalControlState` (`TerminalState`), making `can_continue_n` post-terminalization a compile-time error.
   - **Single-Use Linear Permits:** `StepPermit` and `TerminalPermit` are neither `Clone` nor `Deserialize`, and are consumed by value in `write_step` and `terminalize`. `admit_write` re-verifies permit scope, `licensed_claim`, `evidence`, `d0`, and `StepOp::Lift(bound)` at the write site before spending 1 budget unit.
   - **No Anomalon Evasion (`AntiCheatLaw::NoAnomalonEvasion`):** Tracks `seen_residuals: BTreeMap<Vec<u8>, Hash256>` mapping `residual_content` -> first `residual_label`; re-presenting the same content under a new label is refused as evasion while re-presenting under the same label remains valid.
   - **Exact Zero Terminalization:** `Gamma2Zero::verify(&BigRational, scope)` rejects any non-zero $\Gamma_2$ (e.g., $10^{-9}$) without float rounding, and `ObligationRegistry::issue_terminal_permit` requires `open_obligations.is_empty()`.
5. **`PrimeDescentCoordinator` & `coda/` (`descent_engine.rs`, `coda/`):**
   - `PrimeDescentCoordinator` runs `solver_of_solvers::solve(carrier, omega)` to emit `DescentExecutionReceipt` (`DIAGNOSTIC_ONLY`, `laws_passed: false`, `authority_effect: "None"`) and explicitly refuses `ExternalAuthorityGrant` (`EXTERNAL_GRANT_VERIFIER_UNAVAILABLE`). `[OPEN_RESIDUAL]`: `descent_engine.rs` notes in its header that Prime 002 permit/terminalization integration is not yet wired there.
   - `omega_wdp::coda` arranges 9 layers (`Layer1Foc` through `Layer9CodaGtla`) plus `coda_gtla::evaluate_exact`. Crucially, `Layer1Foc` separates the **flat locus** ($K = d_1 d_0 = 0$, using `ExactCochainComplexQ` + `solve_l1_quotient`) from the **curved locus** ($K \neq 0$, using `solve_l1_curved_constrained` with closure slack $\tau \ge 0$), and `Layer9CodaGtla` emits disjoint `TerminalKind::{Authorized, ClosedResidual, Refused}` with `authority_token: None`.

### 3.2 Building Woland Tasks on Top of the Prime & Cohomological Stack `[EXISTING_OBSERVED]`

Woland tasks assemble on top of `omega_wdp` through four cooperating Rust subsystems:

1. **Declarative Narrowing Contract (`omega_woland::specialization`):**
   - Every Woland swarm declares a `SwarmSpecialization` rooted at `WOLAND_ANCESTOR = "omega.woland.swarm.v1"` (`BASE_ID = "woland.base"`), requiring `/woland` skill, `authority_effect == "None"`, a monotonic 7-act `stage_plan` (`ACTS = ["I", "II", "III", "IV", "V", "VI", "VII"]`), and subsets of the 11 closed `PortName`s (including `CodaEvaluation`, `LggrGluing`, `ImmuneAntibodies`, `OeopLearning`, `OeopAntiSkill`, `PromptGenealogy`) and `RoutingTerminal`s.
   - `validate_within(&ceiling)` enforces strict narrowing: a child specialization cannot widen ports, routing terminals, or `BudgetDefaults` (`max_rounds` in `1..=10`, `compute_budget >= 1`, `max_cost_microusd`).
2. **Lore-Free Circuit Arena (`omega_woland::stage`):**
   - `DeterministicScheduler` enforces `max_parallelism == 1` (`OEAS_SCHEDULER_CONFIGURATION_REFUSED`), validates `SwarmDefinition` / `SwarmProfile` / `SceneGraph` / `LicensedWorkflowPlan` independence across seats and scenes (`OEAS_COMPOSITION_REFUSED`), and drives `SwarmRuntime`.
   - Every circuit step in `SwarmRuntime` injects `ModelPort`, `SchedulerPort`, `ValuatorPort`, `ContinuationPort`, `EmitterSuite`, and `OscillationDetector`, requires a producer-supplied `DdcStep` (`DDA_STEP_REQUIRED`), and binds valuation receipts to a frozen `EvaluatorEpoch` (`probe_ids`, `weights`).
3. **Host-Controlled Research Loop (`omega_woland::research_loop` — `WF_RESEARCH_PFP`):**
   - Runs 9 `Phase`s (`Ingest`, `Census`, `Plan`, `Snapshot`, `Produce`, `Delta`, `Falsify`, `Route`, `Receipt`) over 8 PFP stages. `stage_executor_is_allowed` pins Stage 5 (`Delta`) exclusively to `Executor::Host`.
   - `BudgetLedger` enforces a never-reset reservation ledger (`Pending -> Settled | Reconciled | Released`).
   - `routing::route` computes 11 host `Disposition`s purely from host facts (ignoring model stage-8 advisory output), prioritizing witness-dominance / stall checks over budget exhaustion and projecting many-to-one onto `RoutingTerminal`.
   - `invalidation::plan_repair` uses Kahn's topological sort over `DependencyGraph` (refusing cycles) to invalidate downstream artifacts on repair.
4. **Minimal Action Host & Exam Lane 1 (`omega_wdp_action_host` & `omega_woland_bench`):**
   - `omega_wdp_action_host/src/main.rs` exposes a 55-line stdin/stdout JSON CLI (`solve` / `check` capped at 2,000,000 bytes) around `omega_wdp::action_observation`, stamping `owner_source_sha256` and `host_source_sha256` on every reply with `authority_effect: "None"`.
   - `omega_woland_bench` implements **Omega Exam Lane 1**: identical $\mathbb{Z}_2$ 1-cochain sign/gauge tasks rendered in 4 disguises (`math`, `physics`, `alliances`, `ledger`) plus Condorcet tournament controls across `PlainCheap`, `WCold`, `WWarm`, and `HostOnly` arms.
     - In `WCold` / `WWarm`, the model is restricted to **carrier extraction** (`extract_prompt` + `check_carrier` keyless shape validation against the instance text), while the host solves exact $\mathbb{F}_2$ coboundary/parity (`host_solve` via `omega_homology::GraphCohomologyF2` and `host_solve_independent` via `omega_symbol_game_runtime::f2::GaugeBoard`).
     - Responses are graded into 6 classes (`CORRECT_WITNESSED`, `CORRECT_UNWITNESSED`, `WRONG`, `MALFORMED`, `REFUSED_JUSTIFIED`, `REFUSED_UNJUSTIFIED`), explicitly flagging `CORRECT_UNWITNESSED` and `WRONG` as `is_bluff() == true`.
     - Commit-reveal (`freeze` -> `manifest.json` + `keys.sealed.jsonl`) keeps keys sealed until all triples of an instance settle; unclosed intents become `AmbiguousHold` and are never resent.
5. **Seat-Cover Gluing & Out-of-Model Guard (`omega_woland/src/{seat_cover.rs, gluing_wal.rs, out_of_model_guard.rs}`):**
   - `WalGluingLedger` (`gluing_wal.rs`) provides an fsync-ed, hash-chained WAL checking presheaf constant compatibility and `ReportQueryProblem` ($f \circ E = q$) factorization collisions.
   - `out_of_model_guard.rs` validates `DomainDeclaration` (`Z2SignGauge`), `DomainEvidence`, and `SeatGluing` against text-grounded `EdgeEvidence` using `GraphCohomologyF2` and `GaugeBoard` (11 closed `GUARD_CODES`).
   - `seat_cover.rs` parses `SEAT_REPLY_SCHEMA = "omega.woland.seat-reply.v1"` (`FUNCTION` and `GAUGE_F2` sections, 18 `SEAT_REFUSAL_CODES`, bounded by `BUDGET_VERTICES = 4096`, `BUDGET_EDGES = 4096`, `BUDGET_PRODUCT = 1 << 22`).
   - **`[OPEN_RESIDUAL]` (`seat_cover_correspondence.md`, Gaps `G1`–`G10`):** `WSC-11` (connected-context converse: coboundary instance + connected contexts imply gauge glue) has only a finite Rust check (`test_woland_seat_cover_proposal.rs`) and remains open in Lean (`G4`), while disconnected contexts have an explicit countermodel (`seat_no_glue_is_not_instance_obstruction`). `G5` notes no formal update optimizer exists (`minimum_hamming_residual` is a nearest-point distance, not an update rule), `G6` notes `omega_epk/src/adequacy.rs` never returns `Adequate`, `G8` notes no map exists from DDC operand choice to verdict change, and `G10` notes quorum (`until_quorum`) is an undefined host policy rather than a gluing condition.

### 3.3 `[PROPOSED_DESIGN]` Canonical Woland Task Lifecycle Over Prime 000–002

```text
  [1. SwarmSpecialization::validate_within(woland.base)]
         │  (selects PortName::CodaEvaluation, LggrGluing, etc.; DdcDialect pinned)
         ▼
  [2. CandidateProposalV1 (Prime -1)] ──► [3. Prime 000 admit()] ──► AdmittedDeclaration
                                                                            │
  [4. SwarmRuntime Circuit Step (N=1 DeterministicScheduler)] ◄─────────────┘
         │  - Model / Solver proposes carrier or residual update (AuthorityEffect: None)
         │  - Host measures (Φ₁, Γ₂) on exact carrier (omega_functional / omega_homology)
         │  - Host assigns DdcOp via assign_letter() + DdcStep::executed/refused
         │
         ├──► If Γ₂ > 0 (Open): DetectThenRepairPacket::verify -> E / D (same level)
         ├──► If Φ₁ > 0, Γ₂ = 0 (StabilizedSurvivor):
         │      - SameCarrierExhaustion::by_searching -> step9_licensed_lift_gate -> Λ
         │      - OR Prime 002 can_continue_n (ObligationWitness + DetectorAdequacy) -> C^{k+1}
         │      - Cross-carrier transitions go through Prime 001 transport() -> Proposed + LossLedger
         │
         ▼  When open_obligations empty AND Gamma2Zero::verify(0) succeeds:
  [5. Prime 002 terminalize(OpenControlState, TerminalPermit, Gamma2Zero)]
         │  -> TerminalControlState + DdcTrace::emit_gated_terminal(T)
         ▼
  [6. Post-Terminal Digestion (LLM-Free)]
      EpisodeSegmenter -> MoveNetwork::detect_futile_cycles -> mine_ddc_ngrams -> Bench / PCiv Ledger
```

`[PROPOSED_DESIGN]` closes the current seam split by (1) wiring `PrimeDescentCoordinator` (`descent_engine.rs`) to hold an `OpenControlState` and issue `StepPermit` / `TerminalPermit` rather than stopping at `DIAGNOSTIC_ONLY`, and (2) attaching `EpisodeSegmenter` + `MoveNetwork` directly to `DdcTapeEvaluator` checkpoints so detected `FutileCycle`s trigger `rollback()` or `Disposition::RepairNextRound` / `Refused` automatically.

---

## 4. Solving & Learning Without LLMs

### 4.1 Exact Deterministic Solving Without LLMs `[EXISTING_OBSERVED]`

The workspace already executes end-to-end mathematical solving, residual certification, and replay verification with **zero LLM calls**:

1. **`omega_functional` + `omega_solvers`:**
   - `Phi1Functional::verify_exact_certificate` replays primal-dual $L^1$ exactness ($m_{\text{primal}} = m_{\text{dual}}$, $d_0^T \phi = 0$, $\|\phi\|_\infty \le 1$) over `BigRational` (`VerifiedExactPhi1`).
   - `Gamma2Functional` computes exact closure defect $\Gamma_2$ over `BigRational` and $\mathbb{F}_2$.
   - `omega_solvers` provides exact deterministic solvers across linear/topological/combinatorial domains: `solver_cohomology_simplicial_l1` (`solve_l1_quotient`, `solve_l1_curved_constrained`), `solver_lp_exact_simplex`, `solver_convex_farkas_feasibility`, `solver_hodge_rational_decomp`, `solver_sat_dpll` / `solver_sat_unsat_core`, `solver_cohomology_mayer_vietoris`, `solver_flow_network_simplex` / `solver_flow_gomory_hu`, `solver_crn_deficiency`, and `cert_normal_forms::finite_dpo`.
2. **`omega_wdp::coda::coda_gtla::evaluate_exact` & `Layer1Foc`:**
   - Runs `validate_primitive_difference` -> `ExactPhi1Certificate` + `ExactGamma2Result` -> `classify_exact` -> `CheckedPacket` deterministically over `BigRational` (`Layer1Foc` handles both flat $K=0$ and curved $K \neq 0$ presentations).
3. **`omega_woland_bench` `HostOnly` Arm & `host_solve`:**
   - Grades every benchmark instance offline via `host_solve` (`omega_homology::GraphCohomologyF2`) cross-checked by `host_solve_independent` (`omega_symbol_game_runtime::f2::GaugeBoard`), with zero API calls (`calls: 0, cost_microusd: 0`) and zero floats.
4. **`alpha_engine` (Default Offline Build):**
   - Runs Paper 6 replayable proposal/evaluation/licensing over `omega_wdp::primitives` without the `real_api` feature, cross-checking deterministic output byte-for-byte against `alpha_engine_receipt.json`.
5. **`omega_replay::T3Verifier` & `omega_context_verify`:**
   - Replays $\Phi_1$ primal-dual identities and verifies evidence bundles in an empty-environment child process with zero network crates linked.

### 4.2 Deterministic Structural Learning Without LLMs `[EXISTING_OBSERVED]` & `[PROPOSED_DESIGN]`

Multiple deterministic learning and memory-consolidation mechanisms already exist without requiring an LLM in the loop for validation, selection, or trajectory mining, alongside clear `[OPEN_RESIDUAL]` boundaries where current miners still rely on model-generated candidates or host lexical tables:

| Mechanism | Location (`[EXISTING_OBSERVED]`) | LLM-Free Operation | Current Boundary / `[PROPOSED_DESIGN]` |
|---|---|---|---|
| **DDC Motif & Cycle Mining** | `omega_wdp::ddc::{episode, motif, move_network}` | `EpisodeSegmenter` segments open/resolved/refused episodes under witness dominance ($\Gamma_2 > 0$); `MoveNetwork::detect_futile_cycles` finds zero-progress loops ($\le 8$ steps, $\Delta\Phi_1=\Delta\Gamma_2=0, \text{cost}>0$); `mine_ddc_ngrams` tabulates exact counts up to $n=6$ (`DdcMotifLedgerV1`). | `[PROPOSED_DESIGN]`: Feed `FutileCycle` patterns back into `DDCTapeDFA` / `SwarmRuntime::oscillation_detector` to block futile move sequences before spending model tokens, and prune `MoveNetwork` edges deterministically. |
| **Bench Failure Mining, Thymus & Reuse Cache** | `omega_woland_bench::learn::{mine, formulary, transport, reuse, warm}` | `mine()` deterministically turns graded carrier-extraction errors into `OperandText` + `AntiSkillSpecV2`; `reproduce_twice()` re-verifies with both `host_solve` and `host_solve_independent`; `ThymusGate` screens against a 24-instance Condorcet self-panel; `BenchFormulary::admit_rule_a` gates behind `ADMISSION_RULE_A_SHA256`; `ReuseIndex::from_ledger` builds a zero-call SHA-256 cache of `CORRECT_WITNESSED` parts for `T9a`. | `[OPEN_RESIDUAL]`: `mine()` operates on settled `WCold`/`WWarm` LLM extraction outcomes, and `T6` `transport()` uses host-declared `relation_roles` (`manifest.rs`), not model-learned cross-domain transfer. `[PROPOSED_DESIGN]`: Generalize `ReuseIndex` to key on canonical quotient / isomorphism hashes (`GraphCohomologyF2` canonical form) rather than raw byte text. |
| **Whole-Corpus Self-Digestion** | `omega_engine_woland/use_cases/self_digestion.py` | Deterministically validates `(Detector, Outcome)` rules across the entire `corpus` (`MIN_SUPPORT_RUNS = 2`, strict `outcome_idx > trigger_idx`, zero counterexamples, non-vacuous firing), emitting dormant `oewas.typed-capability.v1` lessons. | `[EXISTING_OBSERVED]`: Candidate proposals come from a model pass (`MAX_PASSES = 5`), while validation/admission is 100% deterministic host replay. `[PROPOSED_DESIGN]`: Add a deterministic candidate generator over `(role, failure_code, check_exit, native_all_pass)` + `MoveNetwork` motifs so self-digestion runs completely offline when no model is configured. |
| **Lamarckian Retro-Inheritance & Operad Reuse** | `omega_prompt_civilization/src/lamarckian.rs`, `pfp_operads/src/{mining, ledger, learning}.rs` | `LamarckianCochainTrackerV1` enforces monotonic `CochainResidualV1` reduction ($\Delta\Phi_1 \le 0$), `ProtectedSpanV1` integrity, and exact `Rational64` / `(1/2)^d` attenuation ($1 \le d \le 10$); `pfp_operads::mining::reuse` matches `(source_colours, target_colour, arity)` signatures deterministically. | `[EXISTING_OBSERVED]` Note: `pfp_operads` implements term/ledger/mining/reuse modules rather than a single type named `PFPOperad`. `[PROPOSED_DESIGN]`: Emit a typed `DdcMotifLedgerV1` -> `SkillOperandV1` bridge so solved `omega_solvers` certificates and `MoveNetwork` anti-cycles become reusable operands without LLM generation. |

---

## 5. Source & Contract Grounding Table

| Component / Concept | Verified Source Path (`[ANOMALON_1ccfd859cc]` / `[CODEX_WOLAND_REVIEW]`) | Key Verified Symbols |
|---|---|---|
| **DDC Single Alphabet** | `omega_engine/crates_rs/omega_types/src/ddc_op.rs`, `tests/omega_wdp/test_ddc_single_alphabet.rs` | `DdcOp`, `CANONICAL_LETTERS`, `from_canonical_letter`, `from_letter` |
| **DDC Steps, Trace & Hole 7** | `omega_engine/crates_rs/omega_wdp/src/ddc/ddc_alphabet.rs` | `DdcStep`, `StepOutcome`, `RefusalReason` (10), `DdcTrace`, `emit_gated_terminal`, `import`, `TraceTerminal::OracleNeeded`, `authority_effect` |
| **DDC Parser & Exact Fraction** | `omega_engine/crates_rs/omega_wdp/src/ddc/parser.rs` | `DdcTapeParser`, `parse_fraction_str`, `MAX_DECIMAL_EXPONENT`, `INVALID_RESIDUAL_TEXT`, `HASH_CHAIN_BROKEN`, `DdcTapeReceipt` |
| **DDC Trace Rows, Episodes, Cycles, Motifs** | `omega_engine/crates_rs/omega_wdp/src/ddc/{ddc_trace,episode,move_network,motif}.rs` | `DdcStepRowV1`, `assign_letter`, `EpisodeSegmenter`, `EpisodeStatus`, `MoveNetwork`, `FutileCycle`, `mine_ddc_ngrams`, `DdcMotifLedgerV1` |
| **2-Window & Degree Tower** | `omega_engine/crates_rs/omega_wdp/src/ddc/{mod,degree_tower}.rs` | `FiniteWindow`, `Cochain0`, `Boundary1`, `FiniteLambdaLedger::require_chained`, `BinaryLinearMap`, `BinaryCochainSegment`, `MAX_SIMPLEX_DEGREE`, `DegreeTrichotomy`, `DetectThenRepairPacket` |
| **Homology, Holonomy, Sheaf, LGGR, HCT** | `omega_engine/crates_rs/{omega_homology,omega_holonomy,omega_sheaf_theory,omega_local_green_global_red_lggr,omega_higher_category_theory}/src/` | `F2ChainComplex`, `invariant_factors`, `SpectralDegreeWitness`, `plaquette_curvature`, `verify_discrete_bianchi_identity`, `cech_coboundary_rational`, `FunctionCover`, `lggr_v::check_soundness`, `adequacy`, `operadic_nerve::fill_inner_horn_2_1` |
| **Prime Algorithms (-1, 000, 001, 002, Descent)** | `omega_engine/crates_rs/omega_wdp/src/prime_algos/{prime_candidate,prime_algorithm_0_admission,prime_algorithm_0,licensed_lift_gate,prime_algorithm_1,prime_algorithm_2,descent_engine}.rs` | `CandidateProposalV1`, `admit`, `AdmittedDeclaration`, `run_admitted`, `EvidenceProvenance`, `step9_licensed_lift_gate`, `NineUpLiftBits`, `transport`, `LossLedger`, `can_continue_n`, `CONTINUATION_CONJUNCTS`, `AntiCheatLaw::SIX`, `StepPermit`, `TerminalPermit`, `OpenControlState`, `TerminalControlState`, `SameCarrierExhaustion`, `DetectorAdequacy`, `PrimeDescentCoordinator` |
| **CODA 9-Layer & GTLA** | `omega_engine/crates_rs/omega_wdp/src/coda/{mod,coda_gtla,layer1_foc,layer9_coda_gtla,pipeline}.rs` | `Layer1Foc`..`Layer9CodaGtla`, `evaluate_exact`, `CodaStageCensus`, `TerminalKind` |
| **Woland Tasks, DFA, Research Loop, Bench** | `omega_engine/crates_rs/omega_woland/src/{specialization,gluing_wal,out_of_model_guard,seat_cover}.rs`, `stage/{ddc_tape_evaluator,run_swarm,scheduler}.rs`, `research_loop/{mod,phase,routing}.rs`, `omega_wdp_action_host/src/main.rs`, `omega_woland_bench/src/` | `SwarmSpecialization`, `PortName` (11), `ACTS` (7), `DDCTapeDFA`, `DdcDialect`, `DdcTapeEvaluator`, `SwarmRuntime`, `DeterministicScheduler`, `Phase`, `Disposition` (11), `WalGluingLedger`, `guard_seat_gluing`, `HostOutcome`, `WarmLearner`, `BenchFormulary`, `ReuseIndex`, `transport` |
| **LLM-Free Solvers & Learning** | `omega_engine/crates_rs/{omega_solvers,omega_functional,alpha_engine,omega_prompt_civilization}/src/`, `omega_engine_woland/use_cases/self_digestion.py`, `omega_engine_woland/documentation/seat_cover_correspondence.md` | `Phi1Functional`, `Gamma2Functional`, `solve_l1_quotient`, `solve_l1_curved_constrained`, `LamarckianCochainTrackerV1`, `load_corpus`, `WSC-01`..`WSC-18`, `G1`–`G10` |

---

## 6. Open Residuals & Falsifiable Next Gates

1. **`[OPEN_RESIDUAL]` `PrimeDescentCoordinator` Detached from `Prime 002`:**
   - *Observed state:* `omega_wdp/src/prime_algos/descent_engine.rs` stops at `DIAGNOSTIC_ONLY` with `laws_passed: false` and never creates `OpenControlState`, `StepPermit`, or `TerminalPermit`.
   - *Falsifiable next gate:* Construct a test in `tests/omega_wdp/` driving a non-trivial $C^0 \to C^1 \to C^2$ instance through `admit()` -> `PrimeDescentCoordinator` -> `can_continue_n()` -> `write_step()` -> `terminalize()`, asserting that omitting `ObligationWitness` at degree 2 fails with `AntiCheatLaw::NoDegreeLaundering` and omitting `SameCarrierExhaustion` prevents `StepOp::Lift`.
2. **`[OPEN_RESIDUAL]` `DDCTapeEvaluator` (`Rational64`) vs `DdcTapeParser` (`BigRational`) & Dialect Drift:**
   - *Observed state:* `DdcTapeEvaluator` truncates/checks `Rational64` (`DDC_METRIC_OVERFLOW`) and supports `ExperimentalZV1` (`Z`), whereas `DdcTapeParser` uses `BigRational` (`MAX_DECIMAL_EXPONENT = 4096`) and enforces `CanonicalAlphabet` (`M`, not `Z`) + `TerminalAbsorbing`.
   - *Falsifiable next gate:* Replay a shared corpus of `LegacyV1` and `OearsV1` tapes containing $> 64$-bit exact rationals (e.g., $1/10^{25}$) across both `DdcTapeParser` and an upgraded `BigRational`-backed `DdcTapeEvaluator`, verifying zero `DDC_METRIC_OVERFLOW` discrepancies.
3. **`[OPEN_RESIDUAL]` Detector Adequacy (`BSC-CERT` in `omega_epk/src/adequacy.rs`):**
   - *Observed state:* `adequacy.rs` holds no `Adequate` verdict variant; `Prime 002`'s `DetectorAdequacy::by_running` checks sampled repeatability on one `(claim, counterclaim)` pair and documents that full detector honesty requires out-of-process attestation.
   - *Falsifiable next gate:* Keep all `adequacy.rs` outputs non-authoritative (`AuthorityEffect::None`) and test a hostile oscillating detector (`A, B, A, B` across calls) to bound what `DetectorAdequacy::by_running`'s 2-sample repeatability check catches vs misses.
4. **`[OPEN_RESIDUAL]` Seat-Cover Correspondence Gaps (`G1`–`G10` in `seat_cover_correspondence.md`):**
   - *Observed state:* `WSC-11` (connected-context converse) lacks a general Lean 4 proof (`G4`); `max_parallel == 1` is enforced in `omega_woland/src/stage/scheduler.rs` and `scene_plan.rs` (parallel fork/join under LGGR deferred); `G5` has no formal update optimizer; `G8` has no formal map from DDC operand selection to verdict changes.
   - *Falsifiable next gate:* Mechanize `WSC-11` in `WitnessedDifference/SeatCoverGluing.lean` for connected finite covers, and add a negative control test confirming disconnected covers still trigger `SEATS_DISAGREE` on solvable path instances.
5. **`[OPEN_RESIDUAL]` Cross-Disguise Transfer & LLM-Free Mining (`omega_woland_bench`):**
   - *Observed state:* `T6` operand transfer (`learn/transport.rs`) relies on host-declared `relation_roles`, and `self_digestion.py` / `learn/mine.rs` mine from LLM-generated proposals or LLM carrier extractions.
   - *Falsifiable next gate:* Execute `woland_bench` offline under `HostOnly` and scripted personas (`perfect`, `bluffer`, `misreader`, `parrot`, `stumbler`), verifying 100% bluff capture (`CORRECT_UNWITNESSED` / `WRONG`), zero `CORRECT_WITNESSED` for `parrot`, and deterministic `ReuseIndex` cache hits on `T9a` composites with `calls == 0`.
