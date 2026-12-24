# Simplex Cosmos: Consolidated Architecture Ideas

**Status:** Consolidated Design Ideas — Non-Authoritative  
**Scope:** Architectural, systems, OS, virtualization, networking, security, and repository-landing design notes consolidated from legacy `smplx_000_simplex_cosmos` drafts.  
**Prior Audit Reference:** [`old_ideas_autop_and_simplex_cosmos.md`](../../../../../dag/derivations/integration/rust_source_review_2026-11-12/old_ideas_autop_and_simplex_cosmos.md) (read-only review dated 2026-11-12).

## Source Provenance and Numbering Notes

This document consolidates the architecture and systems notes previously located under `atlas/papers/001_simplex_cosmos/002_simplex_cosmos/smplx_000_simplex_cosmos/`:

- `000_simplex_cosmos.md` — 10-component tuple, `smplos`, `smplvx`, `smplsip`, and `SC-0` cross-layer authority composite.
- `000_smplos.md` — SmplOS v1.0 design note (authority layer over a Linux-compatible kernel, `ObstructionABI`, `smpld`, refusal monad, threat-model boundaries).
- `simplex_systems_v000.md` — Proof-carrying state movement, PTIR commutation gate, industrial naming discipline, 9-op certificate-returning VM, and 7-step product ladder.
- `simplex_topological_architecture_v1.md` — Early manifesto and minimal `SimplexSec` access-kernel build target.
- `000_smplrepo.md` alongside the retired non-authoritative Python toy fixture (`smplrepo.py`, `test_smplrepo.py`, `conftest.py`), summarized below before deletion of the Python files.
- Five empty (0-byte) placeholder files from the original layout: `000_smpl_sip.md`, `000_smplfunc.md`, `000_smplnet.md`, `000_smploop.md`, and `000_smplvx.md`.

*(Companion data-model, CDC-repair, DBA-diagnostics, shape-native storage, and ATPU hardware ideas from `nf_q01_draft_v0002.md` and `sql_server_vs_smpl_cache.md` are consolidated in [`simplex_cosmos_data_and_hardware_ideas.md`](simplex_cosmos_data_and_hardware_ideas.md).)*

**Numbering collisions in the legacy drafts:** Two different documents in the source set used `SMPLX-001` (`000_smplos.md` and "Boundary-Oriented Programming"), while `000_smplrepo.md` carried `SMPLX-005` internally despite its `000_` filename prefix.

---

## 1. Simplex Cosmos Overview and Core Thesis

### 1.1 The Ten-Component Tuple

The legacy `000_simplex_cosmos.md` draft sketches the system family as a ten-part tuple:

$$
\mathsf{SimplexCosmos} = (\mathsf{smplos}, \mathsf{smplvx}, \mathsf{smplsip}, \mathsf{smplnet}, \mathsf{smpldb}, \mathsf{smplvm}, \mathsf{smploop}, \mathsf{smplfunc}, \mathsf{AutoP}, \mathsf{ATPU})
$$

Coverage across the consolidated source set is uneven:

| Component | Role in Sketch | Source Coverage |
| --- | --- | --- |
| `smplos` | Simplex Operating System authority layer | Detailed design in `000_smplos.md` and `000_simplex_cosmos.md` |
| `smplvx` | Quotient/lift virtualization over OS complexes | Sketched in `000_simplex_cosmos.md` (`000_smplvx.md` was empty) |
| `smplsip` | Typed-morphism internet protocol | Sketched in `000_simplex_cosmos.md` (`000_smpl_sip.md` was empty) |
| `smplnet` | Simplex Networks (`SimplexNet` transport/switches) | Brief note in `simplex_topological_architecture_v1.md` (`000_smplnet.md` was empty) |
| `smpldb` | Boundary-native state/query engine (`SimplexDB`, `SmplCache`) | Detailed in `nf_q01_draft_v0002.md` & `sql_server_vs_smpl_cache.md` |
| `smplvm` | Executor for certified boundary programs (`simplex-vm`) | Sketched in `simplex_systems_v000.md` & `nf_q01_draft_v0002.md` |
| `smploop` | Simplex Object-Oriented Programming | Unauthored (`000_smploop.md` was empty) |
| `smplfunc` | Simplex Functional Programming | Unauthored (`000_smplfunc.md` was empty) |
| `AutoP` | Declaration / contract specification language | Archived separately under `001_simplex_autop/` |
| `ATPU` | Algebraic / AutoP Topological Processing Unit | Sketched in `nf_q01_draft_v0002.md` & `simplex_systems_v000.md` |

### 1.2 Core Thesis and Primitives

The unifying architectural thesis across the drafts is **proof-carrying state movement**:

- **Every operation** is modeled as a typed transformation of a finite complex carrying a declared boundary, observer context, certificate, and terminal classification.
- **Permission vs. authority:** Conventional permission is a boolean bit; Simplex authority is a dependent record carrying replayable descent evidence.
- **Five systems primitives** (mapped from the canonical obstruction spine):

| Primitive | Cochain Form | Systems Realization |
| --- | --- | --- |
| **Difference** | $C^1$ | Syscall argument delta, IPC payload, VFS write delta, scheduler state transition |
| **Repair** | $C^0 \xrightarrow{d_0} C^1$ | Rollback buffer, journal entry, undo log, transaction savepoint |
| **Quotient** | $Q^1 = C^1 / \operatorname{im}(d_0)$ | Irreducible boundary residual remaining after admissible local repair |
| **Closure** | $C^1 \xrightarrow{d_1} C^2$ | Consistency check across composed boundaries (commutation/conflict witnesses) |
| **Authority** | $\Pi^\sharp$ | Terminalized finite descent through a five-stage verification pipeline |

### 1.3 Classical Mechanisms vs. Simplex Replacements

| Traditional Mechanism | Proposed Simplex Replacement | Scope Note |
| --- | --- | --- |
| Lock / mutex | Noncommutation certificate / fallback terminal | Removing locks removes lock-wait deadlocks by definition; cyclic refusal or `LiftRequired` dependencies still require a liveness analysis. |
| Cache invalidation | Nonzero quotient obstruction $[h(e)] \neq 0$ | Local repair applies only when $[h(e)] = 0$. |
| Write-ahead log (WAL) | Durable boundary certificate stream | Replay re-checks edge boundaries and hashes. |
| Queue of mutations | Ordered boundary ledger | State changes emit explicit $\partial e = S_j - S_i$. |
| Schema migration | Licensed lift contract | Tracks erased or transformed fields in a loss ledger. |

### 1.4 Industrial Naming Discipline

`simplex_systems_v000.md` recommends keeping external engineering interfaces in plain systems vocabulary—`Boundary`, `Repair`, `Obstruction`, `Commutation`, `Certificate`, `Snapshot`, `Mask`—while confining topological or physics-borrowed labels to internal research notes.

---

## 2. SmplOS: Authority Layer Over a Linux-Compatible Kernel

`000_smplos.md` revises earlier rhetoric about replacing Linux from scratch: SmplOS is specified as a **Simplex authority layer** over a Linux-compatible kernel. The host kernel continues to schedule threads, manage virtual memory, handle interrupts, and run device drivers, while SmplOS adds an Obstruction ABI, packet-carrying syscalls, a composition checker, and append-only residual ledgers.

### 2.1 Five-Stage Kleisli Syscall Gate and Refusal Monad

Every privileged syscall traverses a five-stage pipeline:

$$
\Pi_{\mathrm{sys}}^\sharp := \tau^\sharp \circ_K V^\sharp \circ_K D^\sharp \circ_K \eta^\sharp \circ_K \rho^\sharp
$$

| Stage | OS Role | Failure Terminal |
| --- | --- | --- |
| **Routing** $\rho^\sharp$ | Classify syscall (`file`, `network`, `process`, `memory`, `device`, `ipc`) | `UnknownSyscallClass` |
| **Realization** $\eta^\sharp$ | Bind call to a declared carrier (filesystem, IPC channel, scheduler queue) | `CarrierNotDeclared` |
| **Descent** $D^\sharp$ | Attach descent packet (authorizing evaluator and supporting evidence) | `NoDescentPacket` |
| **Verification** $V^\sharp$ | Evaluate quotient class and closure consistency | `NonzeroResidual`, `ClosureViolation` |
| **Terminalization** $\tau^\sharp$ | Classify into an authority terminal or typed refusal | `Refused`, `LiftRequired`, `EscalateToHuman` |

Instead of returning `0` or `-errno`, a native SmplOS syscall returns a typed sum over a refusal monad $M(X) = X + \mathbb{F}$:

```text
SmplSyscallResult =
  Authorized(terminal, descent_witness, replay_hash)
  | ScopedNegative(terminal, evidence)
  | Refused(refusal_type, residual_packet)

SmplRefusal =
  NoDescentPacket
  | CarrierNotDeclared
  | ObstructionNonzero(Phi1_value, Gamma2_value)
  | TransportCertificateMissing
  | EvaluatorCaptureDetected
  | SelfIssuedTerminal
  | LiftRequired(lift_kind)
  | BudgetExhausted
  | EscalateToHuman(reason)
  | ReplayHashMismatch
  | ClosureDefectNonzero(Gamma2_value)
```

In `000_simplex_cosmos.md`, the OS terminal set $\mathbb{T}_{\mathrm{os}}$ separates authority terminals $\{\mathsf{Committed}, \mathsf{Merged}, \mathsf{Observed}\}$ from non-authority terminals $\{\mathsf{Denied}, \mathsf{Refused}, \mathsf{Budget}, \mathsf{H^1Tear}, \mathsf{LiftRequired}, \mathsf{TransportViolation}, \mathsf{ReplayFailure}\}$.

### 2.2 Kernel Subsystem Designs

1. **Process Model (`SmplProcess` & `ObstructionABI`):** Each process carries a legacy POSIX identity alongside `authority_packet`, `descent_witness`, `evidence_ceiling`, `residual_ledger`, `evaluator_id`, `obstruction_abi`, `transport_certs`, and `replay_hash`. The `ObstructionABI` declares `carrier_kind`, `observable_boundary_fields`, `admissible_repairs`, `preserved_invariants`, `required_evidence`, `quotient_signature`, `closure_checks`, `lift_rules`, `refusal_terminals`, and `replay_contract`.
2. **Packet-Carrying Syscalls (`smpl_write`):** Callers pass `(fd, buf, count, descent, evidence, &residual_out)`. The kernel checks that `descent` is not self-issued, replays `evidence` against the declared carrier, and verifies either `[omega_delta] = 0` or a licensed lift before executing the write.
3. **VFS & Boundary-Aware Journaling:** Each `SmplInode` tracks `carrier_id`, `boundary_fields`, `invariant_set`, `last_authority_hash`, `residual_status` (`Exact | Survivor | Open | LiftRequired`), and an append-only `loss_ledger`. Reads return both payload and `residual_status` without requiring write authority. Recovery replays `JournalEntry` records (`operation`, `boundary_defect`, `repair_applied`, `quotient_class`, `Phi1`, `Gamma2`, `terminal_class`, `descent_witness`, `replay_hash`). *(Design note: hash chains detect tampering under collision-resistance assumptions; they do not prevent physical storage mutation.)*
4. **IPC (`SmplMessage`):** Cross-process messaging is treated as representation transport $F: \mathcal{D}_A \to \mathcal{D}_B$ between distinct `ObstructionABI`s. Messages carry `transport_cert` ($\chi_F$), `loss_ledger` accounting for projected or erased fields, `descent_witness`, and `residual_status`. Missing certificates yield `TransportCertificateMissing`.
5. **Authority-Aware Scheduler:** Context switches compose authority contexts and are subject to local-green/global-red checks ($E_A = 1 \wedge E_B = 1 \not\Rightarrow E_G = 1$). Processes carry residual budgets; exhausted budgets suspend execution, `Open`-residual processes are restricted to sandboxes, and processes whose evaluator is revoked are suspended immediately.
6. **Obstruction-Aware Memory Pages (`SmplPage`):** Pages track `carrier_id`, `authority_level`, `residual_tag`, and `write_descent`. Invariant-violating writes trigger a typed `SmplPageFault(ObstructionNonzero(...), residual_packet)` rather than an opaque `SIGSEGV`. *(Implementation note: whereas `000_smplos.md` uses illustrative floats such as `0.3` and `0.1`, Codex exact-solver standards require exact rational or integer checks, or explicit rounding tolerances if floats are ever used.)*
7. **Network Header (`SmplNetHeader`):** Extension options carry `descent_witness_hash`, `transport_cert_hash`, `residual_status`, `evaluator_id`, and `evidence_ceiling`. Packets from non-SmplOS hosts default to `residual_status = Unknown` and `evidence_ceiling = ShapeOnly`, acting only as unverified proposals until locally descended.

### 2.3 Evaluator Sovereignty, Evidence Ceilings, and Composition Checking

- **No self-issued terminalization:** No process may set `evaluator_id` to itself. A separate evaluator daemon (`smpld`), anchored to a hardware trust root (e.g., TPM), verifies descent packets, computes $\Phi_1$ and $\Gamma_2$, issues replay-bound tokens, and maintains an append-only log. As noted in `000_smplos.md`, the irreducible trust root is located at `smpld` + hardware anchor rather than eliminated.
- **Monotonic Evidence Ceiling Lattice:**

$$
\mathsf{ShapeOnly} < \mathsf{LocalReplay} < \mathsf{BoundaryChecked} < \mathsf{ExternalOracleRequired}
$$

A process cannot raise its own ceiling ($e_{\mathrm{out}} \le e_{\mathrm{in}}$) without an external oracle certificate.
- **Composition Checker & Syscall Transactions:** A kernel composition checker evaluates the gluing defect $\Delta_E = E_{\mathrm{global}} - E_i \cdot E_{i+1}$ across syscall pairs (`smpl_transaction_begin` / `smpl_transaction_commit` / `smpl_transaction_abort`), refusing or demanding a lift certificate when composition breaks global invariants.

### 2.4 Compatibility, Residual Doctrine, and Threat Model Honesty

- **POSIX Shim & Gradual Adoption:** Legacy Linux binaries run through a compatibility wrapper supplying a system `DEFAULT_DESCENT` and `ShapeOnly` evidence ceiling (sandboxed, budget-capped, logged as `residual_status = Unknown`). Native adoption proceeds across four backward-compatible levels: Level 0 (legacy Linux binaries), Level 1 (`LocalReplay` descent packets on critical syscalls), Level 2 (`BoundaryChecked` VFS writes), and Level 3 (full per-process `ObstructionABI` with `ExternalOracleRequired`).
- **Residual Doctrine:** *"Nonzero residual is not failure. Silent promotion of nonzero residual is failure."* Every process, inode, and IPC channel keeps an append-only `ResidualLedger`.
- **Security Delta vs. Linux & Threat Model Boundaries:** SmplOS augments DAC, MAC, Capabilities, Seccomp, and Namespaces with authority packets, obstruction ABIs, evidence ceilings, composition checks, and cross-namespace transport certificates, targeting five attack classes (counterfeit packets, fake replay / hash laundering, silent terminal mutation, evaluator capture, and benchmark laundering). `000_smplos.md` explicitly states that SmplOS does **not** defend against:
  1. Hardware attacks below the trust anchor.
  2. Side-channel attacks bypassing the authority pipeline.
  3. Bugs inside the trusted kernel base itself.
  4. Social engineering compromising the human evaluator.
  5. Denial-of-service attacks exhausting residual budgets.

---

## 3. Virtualization (`smplvx`), Networking (`smplsip`), and `SC-0`

### 3.1 `smplvx` (Virtualization as Bounded Subcomplex)

Rather than duplicating hardware abstractions, `smplvx` models a virtual environment as a bounded authority subcomplex or quotient/lift:

$$
\mathsf{VEnv} = (K_v, \iota_v, \pi_v, \mathcal{O}_v, \Lambda_v)
$$

with embedding $\iota_v: K_v \to K_{\mathrm{os}}$, observable projection $\pi_v: K_{\mathrm{os}} \to K_v$, allowed observer set $\mathcal{O}_v$, and refusal/transport rules $\Lambda_v$. An attempted morphism $F: p \to y$ with $p \in K_v$ and $y \notin K_v$ lacks authority unless a transport certificate $\chi_F$ is defined, terminalizing as `TransportViolation` or `Denied`. Snapshots take the structured form $\mathsf{Snap}_v = (K_v^0, E_v^1, W_v^2, \mathcal{K}_v)$ (state cells, transition edges since checkpoint, conflict/merge witnesses, replay certificates), with recovery replaying $K_v(t_0) + \sum \partial e \Rightarrow K_v(t_1)$ upon certificate verification.

### 3.2 `smplsip` (Certified Morphism Packets)

`smplsip` replaces opaque byte packets with certified operation proposals:

$$
\mathsf{SPacket} = (\mathrm{src}, \mathrm{dst}, \sigma, \partial\sigma, \mathcal{O}, \mathsf{policy}, \kappa, \tau?)
$$

Nodes run a five-step pipeline ($\mathcal{R}_{\mathrm{net}} \to \rho_{\mathrm{net}} \to D_{\mathrm{net}} \to V_{\mathrm{net}} \to \tau_{\mathrm{net}}$), routing by `(dst, shape, policy, boundary)` so read-only observer traffic, masked CDC, mutations, and replay certificates can occupy distinct authority classes. If observed boundary effects differ from declared $\partial\sigma$, the packet terminalizes as `BoundaryMismatch` (alongside `Delivered`, `Observed`, `Forwarded`, `Refused`, `ReplayAttack`, `PolicyViolation`, `ExpiredCertificate`, `NoRoute`, and `TransportViolation`).

### 3.3 `SC-0`: Cross-Layer Authority Composite

The first proposed composite module combines networking, virtualization, and OS boundaries:

$$
\mathsf{SC}_0 = (\mathsf{smplsip}, \chi_{\mathrm{sip}\to\mathrm{vx}}, \mathsf{smplvx}, \chi_{\mathrm{vx}\to\mathrm{os}}, \mathsf{smplos})
$$

Each layer $L$ returns a transportable authority object $\mathsf{AuthObj}_L = (t_L, y_L, \kappa_L)$ (terminal, effect, replay certificate) in $\mathsf{AuthObj}_L + \mathbb{F}_L$, composed via Kleisli arrows $\Xi_{\mathrm{sip}\to\mathrm{vx}}^\sharp$ and $\Xi_{\mathrm{vx}\to\mathrm{os}}^\sharp$. Composite authority requires all three layer authority predicates and both transport certificates:

$$
\mathsf{Auth}_{\mathsf{SC}_0}(x_{\mathrm{sip}}) \iff
\mathsf{Auth}_{\mathrm{sip}}(x_{\mathrm{sip}}) \wedge
\chi_{\mathrm{sip}\to\mathrm{vx}}(x_{\mathrm{sip}})\downarrow \wedge
\mathsf{Auth}_{\mathrm{vx}}(x_{\mathrm{vx}}) \wedge
\chi_{\mathrm{vx}\to\mathrm{os}}(x_{\mathrm{vx}})\downarrow \wedge
\mathsf{Auth}_{\mathrm{os}}(x_{\mathrm{os}})
$$

Six design rules (labeled `SC0-A1` through `SC0-A6` in `000_simplex_cosmos.md`) govern the composite:
1. **Layer Soundness:** Each layer independently satisfies representation, routing, descent, verification, terminalization, non-promotion, and no-shadow-veto.
2. **Cross-Layer Transport Necessity:** No authority moves across layers without a defined $\chi$ certificate.
3. **Boundary Preservation:** Transport maps declared boundaries $\partial\sigma$ with preservation/refinement proof ($\partial\sigma_{\mathrm{next}} \simeq_\chi \partial\sigma_{\mathrm{prev}}$).
4. **Observer Monotonicity:** Downstream observers may narrow ($\mathcal{O}_{\mathrm{os}} \preceq \mathcal{O}_{\mathrm{vx}} \preceq \mathcal{O}_{\mathrm{sip}}$) but not silently widen without an explicit lift certificate.
5. **Composite Refusal Dominance:** Any layer returning a non-authority terminal forces composite non-authority.
6. **No Cross-Layer Shadow Authority:** No downstream layer may promote an upstream refusal.

Draft type signatures ($\Sigma_{\mathrm{smplsip}}$, $\Sigma_{\mathrm{smplvx}}$, $\Sigma_{\mathrm{smplos}}$) are sketched in `000_simplex_cosmos.md` §9.

**Scoping note from the 2026-11-12 review:** In `000_simplex_cosmos.md`, the `SC-0` "Main Theorem" unfolds its own conjunctive definition of composite authority, and the "Deletion Lemma" ($N_{\mathsf{SC}_0} = 5$) counts the five listed path components rather than establishing a formal lower bound (no task, comparison class, or cost measure is specified).

---

## 4. PTIR, Commutation Gate, Storage & Access Kernel Prototypes

### 4.1 PTIR and Certified Commutation Gate (`simplex_systems_v000.md`)

`simplex_systems_v000.md` sketches a proof-carrying topological IR (`PTIR`) where `PTIRNode` variants bind program nodes, certificates, deterministic fingerprints, diagram Merkle roots, and independence relations. Two design checks are emphasized:

- **Quotient Repair Characterization:** For a component $L$ with $d_{0,L}: C_L^0 \to C_L^1$ and $Q_L^1 = C_L^1 / \operatorname{im}(d_{0,L})$, a write event $e$ with boundary $h_L(e) \in C_L^1$ is locally repairable iff $[h_L(e)] = 0$. *(Note: as written in the draft, $\operatorname{im}(d_{0,L})$ is defined as the space of locally repairable changes, making this a quotient definition/characterization rather than a derived theorem.)*
- **Certified Commutation Gate:** If a PTIR diagram marks two operations $(a, b)$ as independent, construction must reject the diagram with an $H^2$-style tear unless a commutation proof is attached.

### 4.2 Early Access-Kernel Target & Stack Ladder

`simplex_topological_architecture_v1.md` sketches `SimplexStor` (storage as a limit of finite shadows; quotient-based cache invalidation), `SimplexNet` (switches verifying diagram commutativity), and a minimal Rust build target—the **SimplexSec Access Kernel**—mapping a request tuple `(u, o, op, c)` to `AcceptCertified` or `{Refused, NoRule, TransportViolation, Budget}`.

`simplex_systems_v000.md` outlines a 7-layer stack (`AutoP`, `PTIR`, `SimplexVM`, `SmplCache`, `SimplexDB`, `SimplexOS`, `TPU`), a 9-instruction certificate-returning VM (`AttachState`, `AttachEdge`, `ComputeBoundary`, `RouteBoundary`, `ApplyMask`, `UpdateAggregate`, `CheckCommutation`, `EmitCdc`, `Snapshot`), a 5-phase SmplOS implementation order (Foundation → MVA Core/`smpld` → VFS/IPC → Scheduler/Memory → Red-team hardening), and a 7-step product ladder beginning with `SmplCache` proving certified repair vs. obstruction on query shapes and CDC events.

---

## 5. Simplex Repo (`SMPLX-005`) Notes and Real Lander Requirements

The retired Python files (`smplrepo.py`, `test_smplrepo.py`, `conftest.py`) and `000_smplrepo.md` constituted a **non-authoritative teaching fixture** (`AuthorityEffect: None`) for UI mock scenarios:

- **Toy Fixture Summary (`SimplexRepoDecisionToy`):** Evaluated four boolean defect flags (`path_conflicts`, `policy_mismatch`, `approval_invalid`, `unauthenticated_operator_action`) to return either `VerdictKind.FIXTURE_ZERO_FLAGS` or `VerdictKind.TYPED_REFUSAL` (`POLICY_VERSION_MISMATCH`, `UNAUTHORIZED_LANDING`, `APPROVAL_DISMISSED`). As noted in the 2026-11-12 review, `path_conflicts` was hardcoded to `[]`, the `lease` argument was unread, and `RefusalTerminal.LANDING_FENCED` was never returned.
- **Real Lander Architectural Requirements (PR #1915 / Epic 008):** `000_smplrepo.md` records that production branch landing resides in Rust (`crates/anomalon_core` / `omega_contracts`) and requires:
  1. **Double-Collected Cut:** Multi-source initial/final observations with anti-ABA revision enforcement.
  2. **Bound Signatures:** Cryptographic signatures over `sealed_sha || base_sha || tree_delta_digest || policy_digest`.
  3. **Persistent Lease Fences:** File-backed lease registry enforcing epoch monotonicity and pathspec write-set isolation.
  4. **Remote Reconciliation:** Fetching remote `main` on `PUSH_OUTCOME_UNKNOWN` to distinguish landed vs. unlanded states.
  5. **Fault-Injection Conformance:** Verification against a 53-case fault-injection corpus on disposable Git repositories.

---

## 6. Retracted or Scoped-Down Claims from Earlier Drafts

The following claims from the legacy files are explicitly excluded or narrowed here based on `000_smplos.md` and the 2026-11-12 review:

| Legacy Claim | Source | Correction / Narrowing |
| --- | --- | --- |
| "deadlock is impossible" / "Deadlocks are mathematically impossible" | `000_simplex_cosmos.md`, `simplex_topological_architecture_v1.md` | Removing locks removes lock-wait deadlock by definition; cyclic refusal or `LiftRequired` dependency graphs remain possible until a liveness property is proved. |
| "making buffer overflows structurally impossible" & side channels forced to `Refused` | `simplex_topological_architecture_v1.md` | Retracted by `000_smplos.md` §7.3: hardware attacks, side channels, kernel bugs, social engineering, and DoS are outside defense scope. |
| "RAM is dead" / "operates outside of arbitrary time" | `simplex_topological_architecture_v1.md` | Figurative rhetoric; physical memory and clocks remain required (`000_smplos.md`, `nf_q01_draft_v0002.md`). |
| "Silent mutation during recovery is structurally impossible" | `000_smplos.md` | Hash chains detect unauthorized changes under collision-resistance assumptions; they do not prevent physical mutation. |
| Float obstruction literals (`Phi1=0.3, Gamma2=0.1`) | `000_smplos.md` | Production Codex kernels require exact rational/integer arithmetic or explicit rounding bounds. |
| `SC-0` Main Theorem & "Boundary-Certified Execution Theorem" | `000_simplex_cosmos.md`, `simplex_systems_v000.md` | Restate their own definitions; treated here as design specifications, not proved theorems. |

---

## Artifact Summary

- **What it supports:** A coherent architectural design vocabulary for wrapping Linux/system boundaries (`smplos`, `smplvx`, `smplsip`, `SC-0`, `PTIR`, and `SimplexSec`) in typed descent packets, non-self-issued evaluator services, monotonic evidence ceilings, explicit loss ledgers, and typed refusals, alongside the documented requirements for the Rust repo lander.
- **What it does not support:** Claims that any SmplOS kernel module, `smpld` daemon, `smplvx` hypervisor, `smplsip` fabric, or `SimplexSec` access kernel exists or has been verified in code here, or claims of unconditional immunity to deadlocks, buffer overflows, or side channels.
- **Narrowest defensible claim:** These consolidated notes organize an unimplemented multi-layer authority-kernel design specification in which syscalls, IPC, virtualization crossings, and network packets are modeled as boundary-carrying proposals subject to external evaluation and typed refusal.
- **Next test needed:** Implement the minimal `SimplexSec` access kernel or `smpl_abi` packet/refusal verifier in compiled Rust with unit tests covering self-issued terminal rejection, evidence-ceiling non-escalation, and missing transport-certificate refusal.
