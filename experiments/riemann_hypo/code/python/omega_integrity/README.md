# OMEGA-RESEARCH-INTEGRITY-1

Generic research-integrity kernel with **RHYPO as the first hostile acceptance suite**.

**Home (2026-08-08):**  
`omega_engine/research/ooutwire_docs/omega_engine_frontier_research/riemann_hypothesis/omega_integrity/`  
(relocated from playpen; package-root parameter still named `playpen_root` in APIs).

| Module | Role |
|--------|------|
| `defect_ledger.yaml` | Complete accepted-defect overlay (Ω0) |
| `claim_graph_current.yaml` | Live claim / retraction / block graph (Ω0) |
| `operator_authority.yaml` | **Disk-only** packet allowlists (callers cannot mint) |
| `semantic_contract.py` | Typed carrier/support/topology/operator contract (Ω1) |
| `receipt_dag.py` | Deep-frozen RawReceipt + Assessment (Ω2) |
| `authority_gate.py` | Fail-closed GTLA-style terminals (Ω3); Path-only ctor |
| `claim_state_compiler.py` | Ω4 stub — fail-closed YAML load |
| `../rh_execute.py` | **SPOE** experiment runner (enforced under STOP) |

**Evidence class:** `CANDIDATE_INTERNAL_DIAGNOSTIC` — gate + allowlist co-land
with this package as fixture diagnostics for OMEGA-RESEARCH-INTEGRITY-1, not as
independent external authorization of RH math.

**Authority seal:** `AuthorityGate(playpen_root, …)` loads disk only.
`OperatorAuthoritySnapshot` is not caller-constructible; the gate never accepts
a snapshot argument.

**Command-line enforcement:** every inventoried `experiments/exp_*.py`
entrypoint routes through `rh_execute.py` before numerical imports or its body.
The runner checks STOP, Active, the explicit packet, and the resolved script
locus against disk state. The regression census executes the actual scripts
under both STOP and Active=no, with a safety trace forbidding any body line.
This is cooperative in-process routing, not a security boundary against
arbitrary Python execution or source modification. The operator YAML's ceiling
label is reported metadata, not independent evidence that enforcement works.

**Authority remains operator-owned:** only the disk allowlist and current
halt/Active state authorize execution. This library, its tests, and its
documentation cannot issue a packet, choose mathematical direction, or grant
claim authority.

**Promotion path:** when Ω5 lands, move these modules under
`omega_engine/omega_engine_operations/research_integrity/` and bind a non-RH workflow.

Tests: `../tests/test_omega_research_integrity.py`, `../tests/test_rh_execute_authority.py`
