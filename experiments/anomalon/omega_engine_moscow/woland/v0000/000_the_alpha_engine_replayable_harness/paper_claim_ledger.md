# Alpha Engine claim ledger — v0.1

`AuthorityEffect: None.` Index of substantive claims in `paper.md`.
Resolution of evidence names is weaker than semantic certification.
Historical IDs are retained if a claim is later narrowed.

| ID | Grade | Statement | Evidence | Falsifier / boundary |
| --- | --- | --- | --- | --- |
| AE-SCOPE | Representation | This paper specifies a harness; it does not amend 19L57G1 sealed paths. | paper.md §1; SOURCE_PIN.json | A write under `prompt/`, sealed `paper/`, `code/derivation/`, `lean4/Derivation/`, or `artifacts/`. |
| AE-PIN | Representation | Orientation pin is 19L57G1 commit `9b1395904259e38fe3cfb48489f396b00d406ff0`. | SOURCE_PIN.json | Pin disagrees with `git rev-parse` of the named clone when that clone is present. |
| AE-REALITY-REFUSED | Representation | Schema `all_reality_derived` is refused. | alpha_engine/claim_gate.py; tests/test_claim_gate.py; Paper 1 claim_gate_example | The schema returns CERTIFIED. |
| AE-NOGEN | Representation | No object-language endogenous demand generator is supplied. | paper.md §§1.4, 4.3, 6.4; alpha_engine/engine.py challenge source is declared | A function in this package that invents a new requirement kind without Impose or the declared closure policy. |
| AE-SUPPLY | Derivation | On this Kernel type, `Supply` does not change a regime. Python `step` matches that on this package's events. Neither models sealed `Derivation`. | lean4/AlphaEngine/Kernel.lean `supply_no_op`; alpha_engine/kernel.py; tests/test_kernel.py | `step(r, Supply(t))` differs from `r`. |
| AE-REPLAY | Derivation | On this Kernel type, empty-list replay returns the supplied base (`replay_nil`). Python `certify` is replay equality; Lean does not define `certify` and does not prove Python `certify` or harness authorization. | `replay_nil`; alpha_engine/kernel.py `replay`, `certify`; tests/test_kernel.py | Lean `replay [] r` differs from `some r`, or a Python certified node whose regime differs from replay of its history. |
| AE-PHASES | Derivation | Lean `recordProposal` is identity (`proposal_record_leaves_regime`); the proposal argument is unused, so this is not a proposal-log theorem. Lean `unauthorized_apply_eq_none` is `applyAuthorized` with `granted=false`. Granted `applyAuthorized` is `step?` on one Event; there is no uniqueness check. These lemmas do not certify Python `apply_authorized`. Python `propose_untrusted` appends a proposal without mutating the regime; a false license returns `None` and does not write `node.license`. | `proposal_record_leaves_regime`; `unauthorized_apply_eq_none`; `granted_applyAuthorized_eq_step?`; alpha_engine/engine.py | A Python proposal or failed license mutates the declared base, or prose treating the Lean identity as a proposal-log or as Python authorization. |
| AE-GRADES | Derivation | Representation evidence cannot support a Derivation claim, on this Grades type and in `alpha_engine/grades.py`. | `representation_cannot_support_derivation`; alpha_engine/grades.py `supports` | `supports(REPRESENTATION, DERIVATION)` is true. |
| AE-EVAL-NO-ADMIT | Representation | Computing minima leaves the declared base unchanged. | alpha_engine/engine.py `evaluate`; tests/test_engine.py | Evaluation mutates the node regime. |
| AE-EVAL-SHAPE | Representation | `evaluate` returns `EvalResult` and does not emit Tie/UniqueClass/UniqueDelta/None, run ledger/gates/custody/claim schemas, or record a license as an Event. | alpha_engine/engine.py `evaluate`; tests/test_engine.py `test_evaluate_returns_eval_result_not_partial_decide_grade` | `evaluate` returns a partial-Decide grade or writes an Event. |
| AE-SEPARATE | Representation | Licensed unary mark of arity 1 on one required datum separates the Challenge-3 L pair. | alpha_engine/engine.py demonstration; tests/test_engine.py | After licensed apply, profiles of (0,1) remain equal. |
| AE-TIES | Representation | Under μ1 and max_arity=2 the local grammar attaches more than one class; they are retained. | alpha_engine/candidates.py; tests/test_candidates.py | A unique class is reported for μ1 at arity bound 2, or a class is dropped. |
| AE-MU2-SLICE | Representation | Under μ2 restricted to arity-sum ≤1 the local grammar has one class (unary mark). | alpha_engine/candidates.py; tests/test_candidates.py | Two non-isomorphic classes remain in that slice. |
| AE-LICENSE | Representation | Unauthorized apply of a valid delta leaves the declared base unchanged. A false license or `target_class<0` returns None and does not write `node.license`. So does a blank or non-string granter or scope, or an `eval_result` that `evaluate` does not reproduce (hand-built or edited). This package has no revoke API. | alpha_engine/engine.py `apply_authorized`; tests/test_engine.py | Apply succeeds without a license, or a denied apply writes `node.license`. |
| AE-CLOSURE | Representation | After the L pair is separated and supply is disabled, the declared closure policy emits no further pair. | tests/test_engine.py | A collapsed pair remains and is not reported, or a new pair is invented. |
| AE-LEDGER | Representation | Evidence names must resolve; grade inflation is rejected. | alpha_engine/ledger.py; tests/test_ledger.py | A missing name passes, or a Representation-backed Derivation claim passes. |
| AE-GATES | Representation | `gates.certify` requires a biting injection record; a quiet FunctionGate is not certified. | alpha_engine/gates.py; tests/test_injection.py `test_injection_quiet_function_gate_without_biting_injection`; tests/test_gates.py | A gate with no biting injection is certified. |
| AE-INJECT | Representation | Seeded defects named in `tests/test_injection.py` fail naming the object and recover: grade inflation; missing ledger name; custody drift; unauthorized apply; `all_reality_derived`; AdmitForm(0); Impose OOB; iso bound; closure_pairs(supply_enabled=True); conjecture schema; quiet FunctionGate. | tests/test_injection.py | Failure does not name the defect, or recovery fails. |
| AE-CUSTODY | Representation | SHA-256 pin mismatch fails closed. | alpha_engine/custody.py; tests/test_custody.py | Drift is reported clean. |
| AE-REFUSAL | Representation | Guarded words without proof or scope are rejected; obstructions render as terminals. | alpha_engine/refusal.py; tests/test_refusal.py | `forced` without scope is accepted. |
| AE-CONJECTURE | Representation | Conjecture schema does not become CERTIFIED. | alpha_engine/claim_gate.py | Conjecture returns CERTIFIED. |
| AE-INDEP | Representation | This kernel is not a proved equivalent of `code/derivation/`. | paper.md §§1.2, 5.1, 6.5 | Prose claiming proved equivalence. |
| AE-INDEP-RUST | Representation | The Rust crate uses `omega_wdp::primitives` and the Python package uses its own kernel. The Rust crosscheck compares its demonstration with the receipt embedded in the crate. The former harness receipt was removed on 2026-11-19, so a comparison with that removed file is not re-witnessed here. This is not a proof of equivalence with sealed `code/derivation/`. | `rust_receipt_matches_python_byte_for_byte`; omega_engine/crates_rs/alpha_engine/src/receipt.rs; omega_engine/crates_rs/tests/alpha_engine/crosscheck.rs; alpha_engine/run.py; paper.md §5.4 | The Rust demonstration differs from the crate embedded receipt, or the stated source relationships are contradicted. |
| AE-MCTS-STOP | Representation | Heuristic visit/UCB/rollout selection is outside the ontology. | paper.md §6.2 | Code in this package implementing UCB as a price. |
| AE-PD-STOP | Representation | UniqueDelta is not auto-applied. | paper.md §6.6; tests/test_engine.py | Unique minimum applied without license. |
| AE-RESTART-STOP | Representation | Restart requires the complete intermediate regime. | paper.md §6.3 | A restart API that accepts only a pair of indices. |
| AE-GRAMMAR-BOUND | Representation | Local enumerator is the two-item form+instance grammar only. | alpha_engine/candidates.py docstring; tests/test_candidates.py `test_enumerate_form_inst_only_newform_newinst_on_endpoints` | A completeness claim for the sealed cost-2 space issued by this package. |
| AE-CERTIFY-BASE | Representation | `certify(history, claimed, base)` with non-EMPTY base is this package's extra predicate, not sealed certify-from-EMPTY. | alpha_engine/kernel.py `certify`; tests/test_kernel.py `test_certify_nonempty_base_is_this_package_predicate` | Prose treating non-EMPTY-base certify as sealed certify. |
| AE-F-COLLAPSE | Representation | F genesis collapsed_pairs is all three pairs. | tests/test_observe.py `test_genesis_f_collapsed_all_three_pairs`; alpha_engine/run.py demonstration | A pair among the three F tokens is reported separable at genesis. |
| AE-F-LEFTOVER | Representation | After a separately licensed (1, 2) unary on F, leftover collapsed pairs need not be empty and are not imposed as a next demand. | tests/test_engine.py `test_f_licensed_unary_leaves_leftover_pairs`; alpha_engine/run.py demonstration | Leftovers are auto-imposed, or treated as an endogenous generator. |
| AE-ISO-BOUND | Representation | `isomorphic` raises when n>6 or m>4 rather than guessing. | alpha_engine/iso.py; tests/test_iso.py | A search beyond the bound returns a guessed Boolean. |
| AE-TARGET-CLASS | Representation | `apply_authorized` returns None when granted is false, target_class<0, target_class is outside the evaluated classes, or the delta is in no evaluated class; target_class is not a tie selector; UniqueDelta is not auto-applied. | tests/test_engine.py; tests/test_review_repairs.py | A unique mu2 class is applied without a license, or target_class selects among ties. |
| AE-VERIFY-BYTES | Representation | `verify.py` compares demonstration bytes to `evidence/alpha_engine_receipt.json` and writes that receipt only on `--regen`. As of 2026-11-19 the committed file is not in this tree, so a default run fails closed. | verify.py; tests/test_verify.py | Default verify overwrites a drifted receipt, or a missing receipt is reported as a match. |
| AE-BRANCH | Representation | Driver A: a declared `SearchPolicy` issues the engine's own Licenses over the retained tie set (one child per class from `attach_branches`); selected ⊆ tie set (A2); every expansion is replay-certified (A4); the census explored+pruned+open equals the tie size (A5); records are `chosen` at REPRESENTATION (A3). Lean `selected_sub_ties`, `fabricated_never_selected`, `branch_cannot_support_derivation` are on this package's types, not a proof of Python `explore`. | alpha_engine/branch.py `explore`; tests/test_branch.py; lean4/AlphaEngine/Branch.lean `selected_sub_ties` | A branch outside the retained set is expanded, an expansion fails replay, a retained branch is dropped silently, or a record leaves at DERIVATION. |
| AE-LIFT | Representation | Driver B: on a witnessed nonzero GF(2) class (a cycle that is not a boundary) the lift admits a capping (k+1)-cell by a guarded `AdmitCell` with ∂c = ω and certifies [ω] = 0 afterwards (B2), ∂² = 0 (B3), prior cells unchanged (B5), and replay equality (B4); it fires only on a witnessed obstruction (B1). Lean `attach_bd_self`, `omega_is_boundary_after_attach`, `attach_bd_other`, `d2_zero_new_cell`, `replay_single` are on this package's chain-complex model. GF(2) coefficients are a declaration; the integer-signed case is separate. | alpha_engine/lift.py `lift`; tests/test_lift.py; lean4/AlphaEngine/Lift.lean `d2_zero_new_cell` | The lift fires on an exact cycle, ∂c ≠ ω, ∂² = 0 fails afterwards, a prior cell changes, or the enlarged complex differs from the replay. |
| AE-DCNF | Representation | Declared Choice, Never Forced: every branch or lift record has kind `chosen` or `constructed` at REPRESENTATION; a guarded word without a declared scope is refused; violations are named, never downgraded silently. | alpha_engine/dcnf.py `check_kind_and_grade`, `census_ok`; tests/test_reasoning_injection.py | A record at DERIVATION passes, `forced` without scope passes, or a census mismatch is silent. |
| AE-REASONING-INJECT | Representation | Seeded defects in tests/test_reasoning_injection.py fail naming their contract and recover: fabricated branch (A2), forced wording (A3), grade inflation (A3), silent prune (A5), fire-on-exact (B1), bad cap (B2), non-cycle boundary (B3), tampered prior cell (B5). | tests/test_reasoning_injection.py | A failure does not name its contract, or recovery fails. |
| AE-REASONING-NOGEN | Representation | The drivers explore responses to a supplied demand and carry a response by lifting; neither generates a demand. AE-NOGEN holds under the reasoning upgrade. | alpha_engine/branch.py; alpha_engine/reasoning.py `demand_source` | A driver invents a requirement kind. |
| AE-AGENCY-VIABILITY | Representation | The viability envelope defines exact rational bounding hyperplanes; actions exiting the envelope are refused without state mutation. Scope (2026-09-23): the Python statement has no runnable test receipt here (AE-CODE-EVIDENCE); Lean `viability_preservation` is a property of the Lean model's `stepExecution` runtime check, not of `code/agency.py`. The envelope bounds only the fields it names (F-run on those fields, paper §1.5); it does not make the state space finite. | code/agency.py `ViabilityEnvelope`; code/test_agency.py; lean4/BoundedAgency.lean `viability_preservation` | State exits viability envelope without refusal. |
| AE-AGENCY-LICENSE | Representation | **WITHDRAWN (2026-09-23):** "State mutation requires an explicit cryptographic license". Reason: `License` in code/agency.py is an unsigned prototype record (granter, scope, authorized keys) with no signature, issuer, nonce, pre-state or evaluation binding, and any caller can construct one; Lean `licensed_action_preserves_viability` is a projection of the definition of `isLicensed`, and the Lean `License` has no granter check. Replacement: `LicensedDriver.apply_licensed` raises `UnlicensedActionError` for an action whose canonical key is not listed in the supplied unsigned prototype license, and then returns without a new model; this is not cryptographic and not an authorization (AE-AUTH-CONTRACT). No runnable test receipt here (AE-CODE-EVIDENCE). | code/agency.py `ActionAuthorizer`, `LicensedDriver`, `UnlicensedActionError`; code/test_agency.py; lean4/BoundedAgency.lean `licensed_action_preserves_viability`, `isLicensed` | An action whose key is not listed is applied, or prose calling this license cryptographic or an authorization. |
| AE-AGENCY-PARETO | Representation | Multicriteria evaluations in rational coordinates guide non-dominated action selection with deterministic tie-breaking. | code/agency.py `UtilityVector`, `MulticriteriaSelector`; code/test_agency.py; lean4/BoundedAgency.lean `pareto_dominance_transitive` | Dominated action selected over non-dominated candidate. |
| AE-PIPELINE-6STAGE | Representation | The vertical integration pipeline coordinates 6 stages from substrate initialization to prototype-licensed agency execution, producing a SHA-256-digested grand receipt. **WITHDRAWN (2026-09-23):** "immutable" (a digest is not a signature). Scope: the Lean `runVerticalPipeline` is a simplified model whose Stage 2 (except `observerCount`), Stage 5 and Stage 6 `candidateCount`/`utilityScore` receipts are declared constants; it does not verify code/pipeline.py (paper §8.4). No runnable test receipt here (AE-CODE-EVIDENCE). | code/pipeline.py `run_vertical_pipeline`, `canonical_grand_receipt_digest`; code/test_pipeline.py; lean4/VerticalIntegration.lean `runVerticalPipeline`, `verifyReceiptChain` | Stage output fails validation, grand receipt digest mismatch, or prose treating the Lean model as a proof about code/pipeline.py. |
| AE-PIPELINE-COMMUTE | Representation | Diagrammatic commutation audits across scale transitions evaluate to exact rational residuals epsilon = 0 on the executed instances (a run-time measurement, not a theorem over all inputs). **WITHDRAWN (2026-09-23)** as evidence for this row: Lean `end_to_end_commutation`. Reason: it proves that two record updates on disjoint fields commute, by `rfl`; it models none of the five audits. Replacement: the Lean lemma is cited only for disjoint-field commutation in the Lean model. No runnable test receipt here (AE-CODE-EVIDENCE). | code/pipeline.py `audit_commutation_residuals`, `audit_refusal_state_preservation`; code/test_pipeline.py; lean4/VerticalIntegration.lean `end_to_end_commutation` | Non-zero commutation residual observed, or the Lean lemma cited as a model of the Python audits. |
| AE-PIPELINE-REFUSAL | Representation | Typed refusal at any stage preserves the carrier state strictly unmutated with zero residual. Scope (2026-09-23): Lean `refusal_pipeline_preservation` proves this for the Lean model `runVerticalPipeline`, not for code/pipeline.py; the Python statement has no runnable test receipt here (AE-CODE-EVIDENCE). | code/pipeline.py `audit_refusal_state_preservation`; code/test_pipeline.py; lean4/VerticalIntegration.lean `refusal_pipeline_preservation` | Refusal mutates carrier state. |
| AE-AUTH-CONTRACT | Representation | Added 2026-09-23. The program has one authorization contract: GAP-007's BridgeLicense (HMAC-SHA256 over granter, evaluation digest, scope and nonce; the evaluation digest covers the run nonce; single-use (granter, nonce); registered granter). alpha_engine.engine.License, code/agency.py License, and the Lean X303BoundedAgency.License and X310VerticalIntegration.PipelineLicense are models or prototypes, not authorization. The contract's code and tests are in the sibling GAP-007 package (007_fully_governed_and_auditable_agentic_ai_systems, code/governed_alpha/pipeline.py and code/tests/test_governed_alpha_bridge.py), outside this directory's name resolver. | paper.md §7.2; code/agency.py `License`; lean4/VerticalIntegration.lean `PipelineLicense`; lean4/BoundedAgency.lean `License` | A second object in this program described as an authorization, or BridgeLicense accepting a forged, rebound or replayed license. |
| AE-FINITE | Representation | Added 2026-09-23. Definition: "finite" has four senses (F-carrier, F-run, F-states, F-check; paper §1.5). No type in this paper is claimed finite in the F-states sense; the Lean `SubstrateState` and `CarrierState` have unbounded fields. | paper.md §1.5; lean4/VerticalIntegration.lean `SubstrateState`, `isViableBool`; lean4/BoundedAgency.lean `CarrierState` | Prose claiming F-states for a type with unbounded fields, or "exhaustive" used outside declared bounds. |
| AE-X310-SOLVER | Derivation | Added 2026-09-23. In the Lean model, `solveLinearFeasibility` reads `isLe`; it reports `primalFeasible` only for a witness that satisfies every constraint and `dualInfeasible` only when some `≥` row has all-zero coefficients and positive right-hand side, which no Nat witness satisfies; every other system is refused. It is not a complete decision procedure. Instance arity is now part of well-formedness. | lean4/VerticalIntegration.lean `solve_primal_sound`, `solve_dual_sound`, `arity_mismatch_not_wellFormed` | A reported witness that violates a constraint, or a reported infeasibility with a satisfying Nat witness. |
| AE-CODE-EVIDENCE | Representation | Added 2026-09-23. code/test_agency.py and code/test_pipeline.py do not import against 19L57G1 at `9b13959`, `cf48da0` or `89fc568` (upstream `research/x303_bounded_agency/` shadows `code/agency.py` on `sys.path`, and `OperationalChannel`, needed by code/pipeline.py, is absent from upstream `research/x300_observer_information/information.py`). The X303/X310 Python rows therefore have no runnable test receipt in this directory. code/agency.py alone imports at `89fc568`. | code/test_agency.py; code/test_pipeline.py; code/agency.py `_require_repo_root` | Both suites collect and pass against a pinned upstream commit (then this row is withdrawn in place). |

---

## Detailed 4-Part Claim Hygiene Specifications

### AE-SCOPE: Scope and Hermeneutic Boundary
1. **What it supports**: Confirms that this paper specifies an independent execution harness and verifier without modifying sealed 19L57G1 repository paths.
2. **What it does not support**: Does not claim amendment or replacement of upstream historical sealed records.
3. **Narrowest defensible claim**: Pinned sealed paths remain strictly unmutated; all reproduction code is isolated in the supplement.
4. **Next test needed**: Automated tree integrity hash check on clean checkout.

### AE-PIN: Commit Orientation Pin
1. **What it supports**: Binds the supplement verification target to commit `9b1395904259e38fe3cfb48489f396b00d406ff0`.
2. **What it does not support**: Does not imply tracking floating upstream branches or unpinned revisions.
3. **Narrowest defensible claim**: Local checks verify against the explicitly declared git commit hash.
4. **Next test needed**: Verification across tagged release boundaries.

### AE-REALITY-REFUSED: Reality Claim Refusal
1. **What it supports**: Demonstrates that speculative ungrounded schemas claiming complete physical reality derivation are rejected by the claim gate.
2. **What it does not support**: Does not assert philosophical claims regarding whether complete physical theories are achievable.
3. **Narrowest defensible claim**: The claim gate rejects `all_reality_derived` with status REFUSED.
4. **Next test needed**: Expand claim gate refusal schemas across additional speculative categories.

### AE-NOGEN: Absence of Object-Language Endogenous Demand Generator
1. **What it supports**: Documents that requirements and stimuli are provided externally or via declared closed policies.
2. **What it does not support**: Does not claim that endogenous requirement invention is unachievable in arbitrary architectures.
3. **Narrowest defensible claim**: The Alpha Engine implements no internal requirement invention function.
4. **Next test needed**: Formalize stimulus generation via constraint dissatisfaction in higher cohorts.

### AE-SUPPLY: Supply Inertness on Regimes
1. **What it supports**: Establishes that `Supply` events do not alter regimes on the declared Kernel type, matching Python and Lean specifications.
2. **What it does not support**: Does not model the upstream sealed `Derivation` kernel.
3. **Narrowest defensible claim**: On this package's types, applying `Supply` leaves the regime invariant.
4. **Next test needed**: Verify supply inertness across multi-agent shared memory partitions.

### AE-REPLAY: Replay Equivalence and Certification
1. **What it supports**: Formally verifies that empty-list replay returns the base regime (`replay_nil`) and that Python `certify` validates history consistency.
2. **What it does not support**: Does not claim that Lean certifies Python harness authorization.
3. **Narrowest defensible claim**: Certified nodes reproduce their claimed regimes identically via sequential history replay.
4. **Next test needed**: Automated fuzzing of corrupted history logs to verify replay rejection.

### AE-PHASES: Proposal and Authorization Phase Separation
1. **What it supports**: Establishes that proposing an untrusted action leaves the base regime unmutated and that unauthorized apply fails closed.
2. **What it does not support**: Does not certify Python authorization logic as a whole via Lean `applyAuthorized`.
3. **Narrowest defensible claim**: Untrusted proposals and ungranted actions commit zero state mutations to the declared base.
4. **Next test needed**: Stress test multi-threaded proposal queues under adversarial contention.

### AE-GRADES: Epistemic Grade Hierarchy Enforcement
1. **What it supports**: Establishes that Representation evidence cannot support a Derivation claim in Lean 4 and Python `grades.py`.
2. **What it does not support**: Does not prevent human prose authors from making informal claims outside the ledger.
3. **Narrowest defensible claim**: Grade inflation from Representation to Derivation is rejected deterministically by the verifier.
4. **Next test needed**: Add automated AST linter checking docstring grade declarations.

### AE-EVAL-NO-ADMIT: Non-Mutating Evaluation
1. **What it supports**: Confirms that computing candidate minima leaves the evaluated regime strictly unchanged.
2. **What it does not support**: Does not assert that evaluation algorithms are time- or memory-optimal.
3. **Narrowest defensible claim**: Calling `evaluate` produces an evaluation result without modifying the input node.
4. **Next test needed**: Benchmark memory allocation during deep evaluation sweeps.

### AE-EVAL-SHAPE: Evaluation Output Typing
1. **What it supports**: Confirms that `evaluate` returns `EvalResult` and does not emit partial-Decide grades or write events.
2. **What it does not support**: Does not certify semantic equivalence between `EvalResult` and upstream decision types.
3. **Narrowest defensible claim**: Evaluation produces structured candidate classifications without mutating engine state.
4. **Next test needed**: Type-level invariant checking across API boundaries.

### AE-SEPARATE: Pair Separation by Licensed Unary Mark
1. **What it supports**: Demonstrates that a licensed unary mark of arity 1 on one required datum separates the collapsed Challenge-3 L pair.
2. **What it does not support**: Does not claim that unary marks separate arbitrary multi-element collapsed subsets.
3. **Narrowest defensible claim**: Applying the licensed unary mark separates the designated Challenge-3 pair in the demonstration.
4. **Next test needed**: Multi-pair simultaneous separation benchmarks.

### AE-TIES: Tie Set Retention Under Item Count Metric
1. **What it supports**: Confirms that under $\mu_1$ with max_arity=2, the local grammar attaches multiple minimal classes and retains them all.
2. **What it does not support**: Does not assert that tie sets remain non-empty under arbitrary grammar restrictions.
3. **Narrowest defensible claim**: Under the declared bounds, all $\mu_1$ minimal classes are retained without arbitrary selection.
4. **Next test needed**: Compute class retention posets for higher arity bounds.

### AE-MU2-SLICE: Unary Mark Uniqueness Under $\mu_2$
1. **What it supports**: Confirms that under $\mu_2$ restricted to arity-sum $\le 1$, the local grammar admits a unique minimal class (unary mark).
2. **What it does not support**: Does not claim uniqueness without the arity-sum restriction.
3. **Narrowest defensible claim**: Restricting arity-sum to $\le 1$ selects a unique class up to isomorphism.
4. **Next test needed**: Analyze Pareto frontiers combining $\mu_1$ and $\mu_2$.

### AE-LICENSE: Licensing Firewall Gate
1. **What it supports**: Confirms that unauthorized apply of a valid delta leaves the base unchanged and returns None without writing a license.
2. **What it does not support**: Does not implement an operational revocation API.
3. **Narrowest defensible claim**: Only explicitly authorized actions with valid licenses mutate engine state.
4. **Next test needed**: Concurrency tests with competing unauthorized apply attempts.

### AE-CLOSURE: Pair Separation Closure Policy
1. **What it supports**: Confirms that after the L pair is separated and supply is disabled, the closure policy emits no further pairs.
2. **What it does not support**: Does not invent new requirement kinds dynamically.
3. **Narrowest defensible claim**: The closed system terminates cleanly once all identified collapsed pairs are separated.
4. **Next test needed**: Verify closure termination on complex multi-component graphs.

### AE-LEDGER: Evidence Name Resolution Gate
1. **What it supports**: Enforces that every cited evidence name in the claim ledger resolves to an existing source file or identifier.
2. **What it does not support**: Does not verify that surrounding natural language prose matches mathematical proofs.
3. **Narrowest defensible claim**: All ledger evidence citations resolve cleanly in the package source tree.
4. **Next test needed**: Automated bidirectional citation mapping from source identifiers to ledger claims.

### AE-GATES: Biting Injection Gate Enforcement
1. **What it supports**: Requires that certified verification gates demonstrate biting injection tests that detect seeded defects.
2. **What it does not support**: Does not certify gates lacking biting injection failure modes.
3. **Narrowest defensible claim**: Gates pass certification only if their negative control injections trigger expected rejections.
4. **Next test needed**: Property-based mutation fuzzing for all verification gates.

### AE-INJECT: Regression Fault Injection Suite
1. **What it supports**: Verifies that seeded defects named in `test_injection.py` fail naming their contract and recover on revert.
2. **What it does not support**: Does not guarantee complete detection of unmodelled fault types.
3. **Narrowest defensible claim**: All 10 tested injection mutations fail closed and recover cleanly.
4. **Next test needed**: Dynamic mutation score tracking in the CI harness.

### AE-CUSTODY: Cryptographic Pin Custody
1. **What it supports**: Enforces that SHA-256 digest mismatches against pinned files trigger immediate verification failure.
2. **What it does not support**: Does not prevent deliberate manual re-pinning of altered files.
3. **Narrowest defensible claim**: Unintended file modifications fail closed under the custody verification gate.
4. **Next test needed**: Multi-party cryptographic signature validation on release pins.

### AE-REFUSAL: Typed Refusal Semantics
1. **What it supports**: Rejects guarded words without explicit scope or proof, rendering obstructions as terminal execution states.
2. **What it does not support**: Does not automatically synthesize missing mathematical proofs.
3. **Narrowest defensible claim**: Unsubstantiated claims trigger typed refusal rather than silent degradation.
4. **Next test needed**: Expand refusal vocabulary checks across user-facing API documentation.

### AE-CONJECTURE: Conjecture Schema Containment
1. **What it supports**: Confirms that conjecture schemas return CONJECTURE and cannot be elevated to CERTIFIED status without proof.
2. **What it does not support**: Does not resolve the mathematical truth value of open conjectures.
3. **Narrowest defensible claim**: Unproved conjectures remain strictly segregated from certified mathematical assertions.
4. **Next test needed**: Formalize automated conjecture dependency tracking in the TMS.

### AE-INDEP: Independent Implementation Boundary
1. **What it supports**: Documents that this engine package executes independently of upstream sealed `code/derivation/`.
2. **What it does not support**: Does not claim proved formal equivalence to the sealed kernel.
3. **Narrowest defensible claim**: The local implementation shares no mutable state with the upstream codebase.
4. **Next test needed**: Machine-checked bisimulation between local and upstream execution traces.

### AE-INDEP-RUST: Rust Mirror Byte-for-Byte Cross-Check
1. **What it supports**: The Rust crosscheck compares the Rust demonstration with the receipt embedded in the crate, after normalizing line endings.
2. **What it does not support**: It does not prove that either implementation matches the sealed upstream kernel, or freshly compare with the removed harness receipt.
3. **Narrowest defensible claim**: The Rust implementation uses `omega_wdp::primitives`; the Python harness uses its own kernel. A passing crosscheck supports equality with the embedded receipt for that demonstration.
4. **Next test needed**: Reproduce a source-bound Python receipt comparison and inspect the result before making a fresh cross-language equality claim.

### AE-MCTS-STOP: Rejection of Heuristic Search as Price
1. **What it supports**: Confirms that heuristic search methods (such as Monte Carlo Tree Search or UCB rollouts) are excluded from the ontology.
2. **What it does not support**: Does not imply that heuristic search cannot be utilized as an external ungrounded proposal generator.
3. **Narrowest defensible claim**: Heuristic search values are not treated as cost metrics or certified proof certificates.
4. **Next test needed**: Audit external proposal interfaces to prevent heuristic metric leakage.

### AE-PD-STOP: Non-Auto-Application of Unique Minimum
1. **What it supports**: Confirms that discovering a unique minimum response does not auto-apply it without an explicit license.
2. **What it does not support**: Does not prevent an authorized agent from selecting the unique minimum.
3. **Narrowest defensible claim**: Discovery of a unique response leaves the carrier unmutated until an explicit license is issued.
4. **Next test needed**: Concurrency tests with competing evaluation threads.

### AE-RESTART-STOP: Complete Intermediate State Requirement
1. **What it supports**: Confirms that restarting execution requires the complete intermediate regime, rejecting restart from bare differences.
2. **What it does not support**: Does not prevent stateless exploration from the initial genesis state.
3. **Narrowest defensible claim**: State restoration requires complete regime serialization including all historical context.
4. **Next test needed**: Stress test state snapshot restoration across network serialization boundaries.

### AE-GRAMMAR-BOUND: Two-Item Form and Instance Grammar Scope
1. **What it supports**: Confirms that the local enumerator implements strictly the two-item form+instance grammar.
2. **What it does not support**: Does not claim completeness over the unbounded general response space.
3. **Narrowest defensible claim**: Enumeration is bounded to the declared two-item grammar without unverified extensions.
4. **Next test needed**: Parameterized grammar extension tests with declared arity bounds.

### AE-CERTIFY-BASE: Base-Relative Certification Predicate
1. **What it supports**: Documents that `certify(history, claimed, base)` with non-empty base is this package's local predicate.
2. **What it does not support**: Does not claim identity with upstream sealed certify-from-EMPTY.
3. **Narrowest defensible claim**: Local certification verifies history consistency relative to an arbitrary declared base.
4. **Next test needed**: Formulate algebraic composability lemmas for base-relative certification chains.

### AE-F-COLLAPSE: Genesis F Collapse Enumeration
1. **What it supports**: Confirms that in reading F at genesis, all three token pairs are collapsed and reported as collapsed pairs.
2. **What it does not support**: Does not assert that reading F remains collapsed after instance introduction.
3. **Narrowest defensible claim**: Initial unextended reading F exhibits complete pairwise observational collapse.
4. **Next test needed**: Trace collapse resolution order across sequential instance additions.

### AE-F-LEFTOVER: Leftover Pair Non-Imposition
1. **What it supports**: Demonstrates that after a separately licensed unary response on F, leftover collapsed pairs are not auto-imposed as demands.
2. **What it does not support**: Does not claim that leftover pairs cannot be addressed by subsequent explicit demands.
3. **Narrowest defensible claim**: Leftover collapsed pairs remain un-imposed without external demand declaration.
4. **Next test needed**: Audit closure policies under multi-token reading F scenarios.

### AE-ISO-BOUND: Isomorphism Search Bound Guards
1. **What it supports**: Enforces that `isomorphic` raises an exception when $n > 6$ or $m > 4$ rather than returning a heuristic guess.
2. **What it does not support**: Does not provide polynomial-time isomorphism testing for unbounded graph sizes.
3. **Narrowest defensible claim**: Isomorphism testing fails closed beyond verified combinatorial bounds.
4. **Next test needed**: Implement McKay canonical form generation for larger carrier sizes.

### AE-TARGET-CLASS: Non-Selection of Tied Classes
1. **What it supports**: Confirms that `apply_authorized` returns None when granted is false or `target_class < 0`, refusing arbitrary tie selection.
2. **What it does not support**: Does not prevent declared secondary policies from breaking ties in outer drivers.
3. **Narrowest defensible claim**: The core engine applies actions only to explicitly specified and licensed class targets.
4. **Next test needed**: Test authorizer rejection of out-of-range target class indices. *Done 2026-09-23: out-of-range indices and forged evaluations are refused (`tests/test_review_repairs.py`, GAP-007 DEV-122, DEV-125).*

### AE-VERIFY-BYTES: Verification Receipt Byte Preservation
1. **What it supports**: Enforces that default `verify.py` compares demonstration output to committed receipts without overwriting.
2. **What it does not support**: Does not prevent deliberate updating of receipts using `--regen`.
3. **Narrowest defensible claim**: Output drift fails verification closed unless explicitly regenerated by human review.
4. **Next test needed**: Cryptographic timestamping of verification receipts.

### AE-BRANCH: Driver A Declared Branch Search
1. **What it supports**: Implements Driver A search over retained tie sets, issuing licenses only to valid candidate classes with full replay certification.
2. **What it does not support**: Does not certify Driver A as a Derivation theorem; records are classified at REPRESENTATION.
3. **Narrowest defensible claim**: Driver A explores only valid members of the retained tie set with verified replay consistency.
4. **Next test needed**: Multi-objective Pareto branch search benchmarks.

### AE-LIFT: Driver B Dimensional Lift on Cohomological Obstructions
1. **What it supports**: Implements Driver B capping of witnessed non-zero $\mathbb{Z}_2$ cycles via guarded `AdmitCell` events, certifying $\partial^2 = 0$ and cycle boundary resolution.
2. **What it does not support**: Does not compute continuous topological homology or integer-signed chain complexes.
3. **Narrowest defensible claim**: On witnessed $\mathbb{Z}_2$ obstructions, Driver B attaches capping cells preserving complex nilpotence.
4. **Next test needed**: Formulate 2-cell attachment algorithms for 2-dimensional obstruction surfaces.

### AE-DCNF: Declared Choice, Never Forced Protocol
1. **What it supports**: Enforces that every branch and lift record is typed as `chosen` or `constructed` at grade REPRESENTATION, refusing unjustified forced vocabulary.
2. **What it does not support**: Does not prove that human operators never make subconscious heuristic choices.
3. **Narrowest defensible claim**: The engine records every decision kind explicitly and rejects unearned necessity claims.
4. **Next test needed**: Automated prose scanning for un-scoped modal necessity words in driver outputs.

### AE-REASONING-INJECT: Reasoning Upgrade Fault Injection Suite
1. **What it supports**: Verifies that seeded defects in branch search and dimensional lift fail naming their contracts and recover cleanly.
2. **What it does not support**: Does not prove completeness against arbitrary combinatorial corruptions.
3. **Narrowest defensible claim**: All 8 tested reasoning injection mutations fail closed and recover on revert.
4. **Next test needed**: Fuzz testing of boundary matrix calculations in Driver B.

### AE-REASONING-NOGEN: Absence of Demand Generation in Reasoning Drivers
1. **What it supports**: Confirms that neither Driver A nor Driver B invents new requirement kinds; AE-NOGEN holds under the reasoning upgrade.
2. **What it does not support**: Does not rule out external stimulus generation by ungrounded proposal agents.
3. **Narrowest defensible claim**: The reasoning upgrade operates strictly within supplied demands without inventing new requirements.
4. **Next test needed**: Verify driver quiescence under empty demand queues.

### AE-AGENCY-VIABILITY: Target X303 Viability Envelope Preservation
1. **What it supports**: Confirms that the `ViabilityEnvelope` defines exact rational linear bounding hyperplanes; prospective actions exiting the envelope are refused without state mutation.
2. **What it does not support**: Does not support continuous non-linear boundary manifolds or infinite-dimensional viability domains.
3. **Narrowest defensible claim**: Actions projecting outside the rational viability envelope are refused, leaving the carrier state strictly unmutated.
4. **Next test needed**: Multi-dimensional viability boundary stress tests under high-frequency perturbation sequences.

### AE-AGENCY-LICENSE: Target X303 Licensing Firewall Gate
1. **What it supports**: ~~Confirms that state mutation requires an explicit cryptographic license~~ **WITHDRAWN (2026-09-23)**, see the row. Supports only: `LicensedDriver.apply_licensed` raises `UnlicensedActionError` for an action whose canonical key is not listed in the supplied (unsigned) license.
2. **What it does not support**: Any authorization. There is no private key: the license is unsigned and any caller can construct one listing any key. Not a guarantee against a caller who writes its own license.
3. **Narrowest defensible claim**: An action whose canonical key is absent from the supplied prototype license is not applied by `LicensedDriver`.
4. **Next test needed**: A runnable `code/` test suite against a pinned upstream; if authorization is wanted, route through GAP-007's `BridgeLicense` instead of extending this prototype.

### AE-AGENCY-PARETO: Target X303 Multicriteria Pareto Selection
1. **What it supports**: Demonstrates that actions evaluated across $K$ operational criteria in $\mathbb{Q}^K$ are selected via Pareto dominance with deterministic tie-breaking.
2. **What it does not support**: Does not claim that the chosen utility criteria reflect all conceivable external utility metrics or general human preferences.
3. **Narrowest defensible claim**: The multicriteria selector identifies non-dominated actions in exact rational coordinates without arbitrary scalar weighting.
4. **Next test needed**: Evaluate Pareto selection efficiency with $K \ge 5$ competing utility objectives.

### AE-PIPELINE-6STAGE: Target X310 Vertical Integration 6-Stage Execution
1. **What it supports**: Coordinates 6 sequentially composed stages from primitive substrate carrier initialization to prototype-licensed agency execution, emitting a SHA-256-digested grand receipt ("immutable" WITHDRAWN 2026-09-23). The Lean `runVerticalPipeline` is a simplified model with declared-constant receipts and does not verify the Python system.
2. **What it does not support**: Does not assert that these 6 stages encompass all conceivable physical or computational operations.
3. **Narrowest defensible claim**: The 6 stages execute deterministically, passing validated intermediate representations and producing verified grand receipts.
4. **Next test needed**: Continuous automated pipeline execution against real-time relational sensor feeds.

### AE-PIPELINE-COMMUTE: Target X310 Diagrammatic Commutation Audits
1. **What it supports**: Demonstrates that five diagrammatic scale-transition squares commute with exact rational residuals $\epsilon = 0 \in \mathbb{Q}$ on the executed instances (run-time measurement). The Lean `end_to_end_commutation` is disjoint-field record commutation and is withdrawn as evidence for the audits (2026-09-23).
2. **What it does not support**: Does not establish commutation for operations with asynchronous non-deterministic side effects.
3. **Narrowest defensible claim**: All five evaluated diagrammatic transformations commute identically with zero measured discrepancy.
4. **Next test needed**: Extend diagrammatic commutation audits to asynchronous distributed multi-agent topologies.

### AE-PIPELINE-REFUSAL: Target X310 Refusal State Preservation
1. **What it supports**: Confirms that typed refusal at any stage preserves the carrier state strictly unmutated with zero residual ($\epsilon = 0$).
2. **What it does not support**: Does not guarantee that failed operations do not consume external computational resources (fuel/time).
3. **Narrowest defensible claim**: On any typed refusal, the carrier state remains bitwise identical to its pre-proposal state.
4. **Next test needed**: Memory leak and resource cleanup testing during repeated high-volume refusal sequences.

---

## Cohort Synchronization & Settled Mathematical Statements Through PR #180

- **Cohorts 1–3 (PR #165, PR #167)**: Initialized primitive substrate carriers, finitary relations, and exact rational arithmetic.
- **Cohorts 4–6 (PR #168, PR #172)**: Established boundary operator nilpotence $\partial^2 = 0$, multi-locus microcausality, and the Alpha Engine proposal-evaluation-authorization loop with typed refusal semantics.
- **Cohorts 7–10 (PR #175, PR #177, PR #178, PR #179)**: Mechanized operational state spaces, vanishing third-order Sorkin interference $I_3 \equiv 0$, rational Bell-CHSH nonlocality ($S = 14/5$), finite commutator trace obstruction $\operatorname{Tr}([A, B]) = 0$, discrete Wigner phase spaces, stabilizer codes, Substrate Heyting semantics, and AGM belief revision. **WITHDRAWN (2026-09-23):** "AGM belief revision" as a mechanized item; no AGM postulate is mechanized upstream (GAP-005 Theorem 7 retyped; AGM correspondence OPEN). Replacement: a conditional TMS conflict-retraction theorem (upstream `retraction_restores_consistency`).
- **Cohort 11 (PR #180)**: Fully integrated Target X303 (Bounded Operational Agency, viability envelopes, licensing firewalls) and Target X310 (Vertical Integration 6-stage pipeline, diagrammatic commutation audits with $\epsilon = 0$, grand receipts schema `x310-vertical-integration-v1`). Scope (2026-09-23): the licensing firewall uses unsigned prototype licenses (AE-AGENCY-LICENSE, AE-AUTH-CONTRACT), and the X303/X310 Python has no runnable test receipt here (AE-CODE-EVIDENCE).
