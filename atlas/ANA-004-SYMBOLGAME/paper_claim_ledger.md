# ANA-053-SYMBOLGAME Claim Ledger

**AuthorityEffect:** None.
**Scope:** Claims of `paper.md` v0.2.0. Evidence for each Lean-to-Rust link: `code/correspondence.json`. What each theorem rests on: `code/axiom_ledger.json`.

| Claim ID | Statement | Status | Evidence / Witness | Unresolved Obligation |
| --- | --- | --- | --- | --- |
| `SG-01` | A weight-bounded circulation with zero gap shows the current defect is the minimum. | `PROVED_LEAN`; Rust `TESTED_IMPLEMENTATION` | `Graph.host_check_optimal`; 275 cases answered by the Lean model | No formal Lean-to-Rust proof |
| `SG-02` | Defect zero exactly when every claim is matched. | `PROVED_LEAN` | `Graph.phi_zero_iff_exact` | None beyond SG-01's |
| `SG-03` | An accepted cut does not increase the defect. | `PROVED_LEAN` for the model; Rust `TESTED_IMPLEMENTATION` | `Host.cut_not_worse`; shared cases, property test | No refinement proof |
| `SG-04` | A refused proposal changes no part of the state. | `PROVED_LEAN` for the model; Rust `TESTED_IMPLEMENTATION` | `Host.refused_move_is_inert`; shared cases, unit and e2e tests | No refinement proof |
| `SG-05` | Replay of a session reproduces state, events and log digest. A digest detects a change only against a separately held copy. | `TESTED_IMPLEMENTATION` | property and e2e tests, including reworded and dropped proposals | The model has replay (`Host.run_append`) but no digests |
| `SG-06` | Every problem has a minimum with a certificate, reached by at most two accepted moves. | `PROVED_LEAN` (existence) | `Graph.certificate_exists`, `Host.two_moves_decide` | Literal bound argued, not mechanized |
| `SG-07` | A `closed` rewrite reachability result is complete. | `TESTED_IMPLEMENTATION` | unit tests | Not proved |
| `SG-08` | After any moves, a recorded minimum is the true minimum. | `PROVED_LEAN` for the model; Rust `TESTED_IMPLEMENTATION` | `Host.run_sound`, `Host.status_sound`; shared cases | No refinement proof |
| `SG-09` | The engine's search returns a certificate the host accepts, or says that it ran out of steps. | `TESTED_IMPLEMENTATION` | `code/src/domain/finder.rs`; property tests | Termination argued on paper; no step bound |
| `SG-T1..T12` | The rewriting catalogue of §3, with the limits in §3.2. | `PROVED_LEAN` where a theorem is listed; T3 and T8 are definitions only | `lean/Rewriting.lean` compiles, 33 theorems, no `sorry` | Not connected to the engine |
| `ANA051-C01` | Placeholder row from the scaffold. | `SUBSUMED` | replaced by the rows above | None |
