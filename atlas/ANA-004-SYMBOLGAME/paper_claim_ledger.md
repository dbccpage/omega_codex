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

## Walk IV registrations (2027-01-01)

Candidates from the Two Ships Walk IV consolidation (canonical
statements: ANA-200-SR-GR §TS-IV, claims `TS-IV-01`–`TS-IV-10`;
checker ANA-200 `code/python/frame_transport_check.py`, 49/49 exact).
Registered here as local candidates **for Aleph IR retrieval and
Omega Engine execution**; they are candidates only — **not** promoted
to the `FOP`/`FAB` registers of ANA-000-ALEPH (promotion is a separate
dedup pass, per that register's own rule) and **not** executable yet
(no execution framework is created by this registration).
`SG-W4-03` (AB-HIDDEN-COMPENSATOR) carries **priority for promotion**.

| Claim ID | Statement | Status | Evidence / Witness | Unresolved Obligation |
| --- | --- | --- | --- | --- |
| `SG-W4-OP-01` | OP-FRAME-DEFECT (candidate operad): compute the residual `O_a = R_a - J_a` of a position-dependent frame transformation. | `CHECKED` (exact SymPy) | ANA-200 checker, all frame cases | Promotion/dedup vs `FOP` register |
| `SG-W4-OP-02` | OP-EXACT-INTERTWINING (candidate): express operator covariance failure as the multiplication residual `(s/2) O_a psi` (ordinary lift) resp. `(s/2)[O_a + t~'_a - Lambda t] psi` (prescribed compensator). | `PROVED` + `CHECKED` | ANA-200 §TS-IV.3 | Promotion/dedup |
| `SG-W4-OP-03` | OP-AFFINE-REPAIR (candidate): adjoin the compensating law `T_Lambda(t) = Lambda t - O(Lambda; v)`; here the law is induced by the structure-trace definition, not freely adjoined (ANA-200 `TS-IV-01`). | `PROVED` + `CHECKED` | ANA-200 §TS-IV.2 | Promotion/dedup |
| `SG-W4-OP-04` | OP-DEFECT-COMPOSE (candidate): compose obstruction receipts, `O(M Lambda; v) = O(M; Lambda v) + M O(Lambda; v)`; repairs compose, `T_M o T_Lambda = T_{M Lambda}`. | `PROVED` + `CHECKED`; Lean core drafted, build owed | ANA-200 §TS-IV.4; `FrameTransport.lean` (not compiled) | Lean build; promotion/dedup |
| `SG-W4-OP-05` | OP-INTEGRABILITY-CHECK (candidate): distinguish frame changes from coordinate Jacobians by the mixed-partial test before importing coordinate geometry. | `PROVED` + `CHECKED` | ANA-200 §TS-IV.5 | Promotion/dedup |
| `SG-W4-01` | AB-DET-ONE-COVARIANCE (candidate antibody): rejecting the inference "unit determinant implies covariance" — shear `[[1,y],[0,1]]` has `det = 1`, `O_1 = 1`. | `CHECKED` | ANA-200 `TS-IV-04` | Promotion/dedup vs `FAB` register |
| `SG-W4-02` | AB-FRAME-AS-JACOBIAN (candidate): rejecting "every smooth invertible matrix field is a coordinate Jacobian" — `diag(1, 1+xy)` mixed-partial counterexample. | `PROVED` + `CHECKED` | ANA-200 `TS-IV-07` | Promotion/dedup |
| `SG-W4-03` | AB-HIDDEN-COMPENSATOR (candidate): rejecting both directions of the compensator error — (a) defining a compensating term does not prove it was already present; (b) declaring a term "hidden additional structure" without checking the definition: in Walk IV the compensator WAS in the definition (`t :=` structure trace), and the rounds that called it hidden had replaced the defined `t'` by `0`. Generalized form (priority for promotion as a general mathematical demand-preservation antibody): "Before accepting a counterexample, verify that its instantiated definitions, hypotheses and operators are identical to those of the proposition being attacked." | `PROVED` (definition audit) | ANA-200 `TS-IV-01` | **PRIORITY for promotion**/dedup; cf. `FAB-11` (demand substitution) |
| `SG-W4-04` | AB-SIGNED-DENSITY (candidate): rejecting replacement of `|det Lambda|` by signed `det Lambda` in the half-density factor without justification; fails for `det Lambda < 0` (Mutation 1). | `CHECKED` | ANA-200 `TS-IV-08` | Promotion/dedup |
| `SG-W4-05` | AB-DROPPED-FRAME-DERIVATIVE (candidate): rejecting proofs/checks that ignore derivatives of position-dependent transformation coefficients (Mutation 2). | `CHECKED` | ANA-200 `TS-IV-08` | Promotion/dedup |
| `SG-W4-06` | AB-OPERATOR-CONVENTION (candidate): rejecting mid-proof changes of the operator definition — Walk IV rounds used three incompatible readings of `D_a` (ordinary lift; `v_a + t_a`; the defined `v_a + (1/2)(div v_a + t_a)`). | `CHECKED` (round audit) | ANA-200 §TS-IV.7 (TR-006) | Promotion/dedup |
