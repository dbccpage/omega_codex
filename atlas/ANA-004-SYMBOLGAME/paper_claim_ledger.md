# ANA-053-SYMBOLGAME Claim Ledger

**AuthorityEffect:** None.
**Scope:** Claims of `paper.md` v0.1.0. Machine-readable form: `code/correspondence.json`.

| Claim ID | Statement | Status | Evidence / Witness | Unresolved Obligation |
| --- | --- | --- | --- | --- |
| `SG-01` | A weight-bounded circulation with zero gap shows the current defect is the minimum. | `PROVED_LEAN`; Rust `TESTED_IMPLEMENTATION` | `Graph.host_check_optimal`; 160 Lean-generated cases | No formal Lean-to-Rust proof |
| `SG-02` | Defect zero exactly when every claim is matched. | `PROVED_LEAN` | `Graph.phi_zero_iff_exact` | None beyond SG-01's |
| `SG-03` | An accepted cut does not increase the defect. | `TESTED_IMPLEMENTATION` | property test | Lean transition relation |
| `SG-04` | A refused proposal changes nothing. | `TESTED_IMPLEMENTATION` | unit and e2e tests | Not formalized |
| `SG-05` | Replay of a session reproduces state and events. | `TESTED_IMPLEMENTATION` | property and e2e tests | Not formalized |
| `SG-06` | Every minimum has a certificate. | `OPEN` here (classical LP duality, not mechanized) | 40 small cases by search | `Graph.RationalLPObligation` |
| `SG-07` | A `closed` rewrite reachability result is complete. | `TESTED_IMPLEMENTATION` | unit tests | Not proved |
| `SG-T1..T12` | The rewriting catalogue of §3. | `PROVED_LEAN` where a theorem is listed | `lean/Rewriting.lean` compiles, 180 theorem constants, none on `sorryAx` | Not connected to the engine |
| `ANA051-C01` | Placeholder row from the scaffold. | `SUBSUMED` | replaced by the rows above | None |
