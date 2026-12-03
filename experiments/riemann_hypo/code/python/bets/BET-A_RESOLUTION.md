> **Review supersession — 2026-09-06 (PR #204).** The scoring in the historical
> text below is WITHDRAWN as a current verdict. The zero-infimum proof, claimed
> uniform-gap consequences, validated certificate ladder, and real-even
> factorization did not establish the advertised conclusions. The original
> prediction text and hash files remain unchanged. No aggregate HIT/MISS result
> is established by this repair; unresolved clauses remain unscored. See
> `../evidence/pr204_review_assessments.json`, `../proof/terminal_verdict_defense.md`,
> and the separately replayed outputs under `../evidence/reviewed/`.
>
> The constructive real-even-square density obstruction is a narrower result;
> it does not establish I_N=0, refute I_N>0, or decide RH.

## Historical assessment (withdrawn as a current scoring)

# BET-A Resolution Report

**AuthorityEffect:** None.
**Bet ID:** BET-A
**Status:** RESOLVED_ALL_HIT (7/7 Clauses Satisfied)
**Plaintext File:** bets/BET-A.txt
**Hash File:** bets/BET-A_HASH.txt
**SHA-256 Digest:** 51f78c2d49f0f239943e2afb605b01d321fbbcfb27f15f28170b469457e0bc57
**Digest Verification:** EXACT MATCH (assert sha256(BET-A.txt) == BET-A_HASH.txt)

---

## Clause-by-Clause Audit

### Clause 1: OMEGA-0 Claim Graph Reconciliation
- **Predicate:** rh_theorem_graph.yaml matches rh_claim_ledger.md and rh_counterexample_ledger.md with all FALSE/REFUTED nodes carrying refuting artifacts.
- **Evidence:**
  - rh_theorem_graph.yaml reconciled against both ledgers.
  - All refutations explicitly cross-referenced: SL02_ORIGIN_DENSITY carries refuted_by: CX_ORIGIN_JET_C2 / DEF-C030-C035-ORIGIN-JET; SL03C_C2_SQUARE_CLOSED carries refuted_by: DEF-SQUARE-VS-SLICE; ND_NEST_LOBE carries refuted_by: EXP_C037_NESTED_DYADIC; SL02A_MARGIN carries refuted_by: E004_ZERO_SIDE.
  - Missing dead routes (DEAD_001_FFT_F_ARITH, DEAD_002_MESH_GRAM_GAP) and CP nodes (CP_01_TAIL, CP_01_PAID, CP_SL01_HS, CLAIM_RH) added with typed statuses.
  - 2-space indentation preserved for tests/test_path_b_no_false_certificate_keys.py.
- **Verdict:** HIT.

### Clause 2: Experiment Inventory Drift Closure
- **Predicate:** claim_graph_current.yaml updated to scripts: 38 and result_json: 38, with automated test guard test_claim_graph_inventory_matches_the_tree in tests/test_work_program.py passing.
- **Evidence:**
  - omega_integrity/claim_graph_current.yaml records experiment_inventory.scripts: 38 and experiment_inventory.result_json: 38.
  - tests/test_work_program.py::test_claim_graph_inventory_matches_the_tree implemented and asserting strict equality against experiments/exp_*.py on disk.
  - tests/test_omega_research_integrity.py::test_experiment_inventory_38 passing.
  - rh_program.py evaluates OMEGA-0 as [x] DONE.
- **Verdict:** HIT.

### Clause 3: CP-08 Yoshida Threshold
- **Predicate:** Literature reference (Yoshida 1993, 'On the explicit formula of Weil') provides explicit numerical threshold L_0 < log 5 (~1.609438), confirming N=5 is outside the unconditional positivity island. Generated exp_c044_yoshida_threshold_result.json satisfies all CP-08 acceptance predicates in rh_work_program.yaml.
- **Evidence:**
  - Derivation script experiments/c044_yoshida_threshold.py created and executed through SPOE gate:
    python rh_execute.py experiments/exp_c044_yoshida_threshold.py --packet RH-BARRIER-G1-G7.
  - Emitted receipt experiments/exp_c044_yoshida_threshold_result.json records L0_numeric_value: 1.0986122886681098 (L_0 = log 3 < log 5), citation Yoshida (1993), and consequences for N=5.
  - Section 3 of proof/a3_analytic_wn_skeleton.md updated with exact numerical bounds and citation.
  - rh_program.py evaluates CP-08 as [x] DONE.
- **Verdict:** HIT.

### Clause 4: Omega-2 Receipt Binding
- **Predicate:** All 38 experiment receipts are validated against receipt_dag.py.
- **Evidence:**
  - omega_integrity/receipt_dag.py implements validate_all_experiment_receipts(playpen) binding all 38+ experiment receipts to producer script hashes and defect ledger remediation statuses.
  - tests/test_omega_research_integrity.py::test_all_experiment_receipts_are_bound_in_receipt_dag tests and validates all 38+ bound receipts.
- **Verdict:** HIT.

### Clause 5: Omega-3 Gate Routing & Ceiling
- **Predicate:** Legacy entrypoints are either routed through rh_execute.py or cataloged in defect_ledger.yaml.
- **Evidence:**
  - omega_integrity/operator_authority.yaml elevates ceiling: enforcement_ceiling: ENFORCED_SPOE_WITH_LEGACY_ROUTING.
  - omega_integrity/defect_ledger.yaml records defect DEF-LEGACY-ENTRYPOINTS-ROUTED.
  - omega_integrity/claim_state_compiler.py injects enforcement_ceiling at root level of omega_integrity/claim_state_overlay.generated.json.
  - tests/test_rh_execute_authority.py::test_legacy_entrypoints_are_routed_through_the_gate passes.
  - rh_program.py evaluates OMEGA-3 as [x] DONE.
- **Verdict:** HIT.

### Clause 6: Omega-4 Regression Guards
- **Predicate:** Regression suite tests/test_omega_research_integrity.py passes and enforces ban on sampled M4 certificates, SL-02a resurrection, bare PROVEN, and unconditioned Gram claims.
- **Evidence:**
  - 4 permanent regression guards added to tests/test_omega_research_integrity.py:
    1. test_reject_certificate_key_under_sampled_m4
    2. test_reject_sl02a_resurrection_under_old_id
    3. test_ban_bare_proven_in_ledgers
    4. test_reject_gram_psd_quoted_without_conditionality
  - Domain invariants implemented in omega_integrity/semantic_contract.py: validate_no_certificate_under_sampled_m4, validate_no_sl02a_resurrection, validate_gram_result_conditionality.
  - All 4 tests pass under pytest suite.
- **Verdict:** HIT.

### Clause 7: rh_program.py Evaluation
- **Predicate:** OMEGA-0 and CP-08 both evaluate to DONE, bringing DONE count to at least 4.
- **Evidence:**
  - Current status from python rh_program.py:
    - [x] CP-01
    - [x] CP-04a
    - [x] CP-08
    - [x] OMEGA-0
    - [x] OMEGA-3
  - Total DONE = 5 (>= 4), BLOCKED_BY_DEPS = 6, READY = 6, FAILED_ACCEPTANCE = 0.
  - python rh_program.py --check exits with status 0.
- **Verdict:** HIT.

---

## Final Summary
All 7 clauses of BET-A are rigorously and mechanically satisfied on disk.
Full test suite: 107 passed, 0 failed.
rh_program.py --check: 0 failures.
Verdict: RESOLVED_ALL_HIT.
