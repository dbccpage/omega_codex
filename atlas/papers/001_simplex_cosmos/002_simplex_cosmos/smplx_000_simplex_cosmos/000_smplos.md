# SmplOS: A Simplex Operating System

**Author:** Jeremy H. Carroll
**Date:** June 2026
**Version:** v1.0 Design Specification
**Status:** SMPLX-001 -- Architecture Specification / OS Design Note
**Companion:** canonical_omega_math_spine.md (GTLA), SMPLX-001 Boundary-Oriented Programming, SMPLX-003 Certified CDC Cache Repair

---

1. Core Thesis

---

Linux manages resources. SmplOS manages authority over resources.

$$
\boxed{\text{Every kernel crossing is a boundary. Every boundary carries a packet. Every packet terminalizes or refuses.}}
$$

A conventional operating system asks:

```text
Does the caller have permission?

```text

SmplOS asks:

```text
Does the caller carry a terminalized finite descent packet
whose obstruction residual is declared, whose transport is certified,
and whose authority was not self-issued?

```text

Permission is a boolean. Authority is a dependent record.

### 0.1 What SmplOS Is Not

SmplOS is not a clean-room rewrite of Linux. It is a **Simplex authority layer** over a Linux-compatible kernel. The kernel still schedules, manages memory, handles interrupts, and runs device drivers. SmplOS adds:

1. An **Obstruction ABI** at every kernel boundary.
2. A **packet-carrying syscall interface** replacing flat capability bits.
3. A **certified composition checker** in the scheduler, IPC, and VFS paths.
4. A **residual ledger** attached to every process, file, and network socket.

The narrowest defensible claim:

> SmplOS enforces declared finite authority discipline at OS-level boundaries. It does not claim to prevent all attacks, eliminate all bugs, or replace all existing security models. It adds a layer that conventional OSes lack: the distinction between proposal and authority at the syscall boundary.

---

1. Architectural Doctrine

---

### 1.1 The Five Primitives at OS Level

The canonical spine compresses to five primitive shapes. SmplOS maps each to an OS construct:

| Primitive | Spine form | OS realization |
|:---|:---|:---|
| **Difference** | $C^1$ | Syscall argument delta, IPC message payload, VFS write delta, scheduler state change |
| **Repair** | $C^0 \xrightarrow{d_0} C^1$ | Rollback buffer, journal entry, undo log, transaction savepoint |
| **Quotient** | $Q^1 = C^1 / B^1$ | Net effect after admissible repair; the irreducible kernel-crossing residual |
| **Closure** | $C^1 \xrightarrow{d_1} C^2$ | Consistency check: does this delta violate a declared invariant across composed boundaries? |
| **Authority** | $\Pi^\sharp$ | Terminalized finite descent through the SmplOS authority pipeline |

### 1.2 The Authority Pipeline as Syscall Gate

Every syscall in SmplOS passes through the five-stage Kleisli pipeline (Theorem I.5):

$$
\Pi_{\text{sys}}^\sharp := \tau^\sharp \circ_K V^\sharp \circ_K D^\sharp \circ_K \eta^\sharp \circ_K \rho^\sharp
$$

| Stage | OS meaning | Failure terminal |
|:---|:---|:---|
| **Routing** $\rho^\sharp$ | Classify the syscall: file, network, process, memory, device, IPC | `UnknownSyscallClass` |
| **Realization** $\eta^\sharp$ | Bind the syscall to a declared carrier: which filesystem, which IPC channel, which scheduler queue | `CarrierNotDeclared` |
| **Descent** $D^\sharp$ | Attach finite descent packet: who authorized this, through what evaluator, with what evidence | `NoDescentPacket` |
| **Verification** $V^\sharp$ / CODA-FOC | Compute obstruction: does the proposed state change have zero quotient class, or does it carry residual? | `NonzeroResidual`, `ClosureViolation` |
| **Terminalization** $\tau^\sharp$ | Classify into authority terminal or typed refusal | `Refused`, `LiftRequired`, `EscalateToHuman` |

A conventional syscall returns `0` or `-errno`. A SmplOS syscall returns:

```text
SmplSyscallResult =
  Authorized(terminal, descent_witness, replay_hash)
  | ScopedNegative(terminal, evidence)
  | Refused(refusal_type, residual_packet)

```text

### 1.3 The Refusal Monad as Error Model

Linux uses `errno`. SmplOS uses the refusal monad $M(X) = X + \mathbb{F}$ where $\mathbb{F}$ is a finite set of typed refusal values:

```text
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

```text

Refusals propagate through Kleisli composition. If any stage refuses, the syscall refuses. This is not `errno` with extra steps. It is typed, compositional, and carries the residual packet for diagnosis.

---

2. Kernel Subsystem Design

---

### 2.1 Process Model: Authority-Bearing Processes

A conventional process has a PID, UID, GID, capabilities, and an address space. A SmplOS process additionally carries:

```text
SmplProcess =
  pid               : ProcessId
  uid/gid           : legacy POSIX identity (compatibility)

## address_space     : conventional virtual memory

  authority_packet  : CertifiedObstructionPacket
  descent_witness   : DescentWitness
  evidence_ceiling  : EvidenceCeiling  (ShapeOnly < LocalReplay < BoundaryChecked < ExternalOracleRequired)
  residual_ledger   : ResidualLedger
  evaluator_id      : EvaluatorId      (who may terminalize this process's authority claims)
  obstruction_abi   : ObstructionABI   (what boundaries this process declares)
  transport_certs   : Vec<TransportCertificate>
  replay_hash       : ReplayHash

```text

The critical addition is the **ObstructionABI** (from SMPLX-001):

```text
ObstructionABI =
  carrier_kind            : which finite carrier family this process operates on
  observable_boundary_fields : which state changes cross a declared boundary
  admissible_repairs      : what rollback/undo/journal operations are available
  preserved_invariants    : what invariants must hold across every syscall
  required_evidence       : what evidence must accompany each boundary crossing
  quotient_signature      : the declared quotient structure Q¹
  closure_checks          : what d₁ checks are enforced
  lift_rules              : what nonzero residuals are handled by licensed lifts
  refusal_terminals       : what conditions cause typed refusal
  replay_contract         : how authority claims are replayed and verified

```text

Every process publishes one. The kernel enforces it.

### 2.2 Syscall Interface: Packet-Carrying Calls

A conventional syscall:

```c
int write(int fd, const void *buf, size_t count);

```text

A SmplOS syscall:

```c
SmplResult smpl_write(
    int fd,
    const void *buf,
    size_t count,
    const SmplDescentPacket *descent,
    const SmplObstructionEvidence *evidence,
    SmplResidualPacket *residual_out
);

```text

The caller must supply:

1. **Descent packet**: who authorized this write, through what evaluator.
2. **Obstruction evidence**: the computed $\Phi_1$ and $\Gamma_2$ for the proposed state change.
3. **Residual output**: if the write carries nonzero residual, the kernel writes the residual packet here.

The kernel verifies:

1. The descent packet is not self-issued (the process cannot terminalize its own authority).
2. The obstruction evidence replays correctly against the declared carrier.
3. The quotient class is zero (exact repair) or the residual is handled by a declared lift.

If verification fails, the syscall returns `Refused` with the residual packet. The write does not execute.

### 2.3 Filesystem: VFS with Obstruction Boundaries

The VFS layer in SmplOS adds a **boundary map** to every inode:

```text
SmplInode =

## conventional inode fields (size, permissions, timestamps, block pointers)

  carrier_id          : which finite carrier this file belongs to
  boundary_fields     : which metadata fields are observable boundaries
  invariant_set       : what consistency invariants are declared
  last_authority_hash : replay hash of the last authorized write
  residual_status     : Exact | Survivor | Open | LiftRequired
  loss_ledger         : append-only ledger of lossy operations on this file

```text

### Write path

```text

1. Process calls smpl_write(fd, buf, count, descent, evidence, &residual)
2. VFS computes the boundary defect ω_Δ ∈ C¹ induced by the write
3. VFS computes the quotient class [ω_Δ] ∈ Q¹
4. If [ω_Δ] = 0: write is exact, proceed
5. If [ω_Δ] ≠ 0 and LicensedLift(ω_Δ): apply the lift, log in loss_ledger, proceed
6. If [ω_Δ] ≠ 0 and no lift: refuse the write, return residual packet
7. Update last_authority_hash with the replay hash of the descent witness

```text

### Read path

Reads do not require authority packets. They return the file data plus the residual status of the inode. A reader can see whether the file is in `Exact`, `Survivor`, or `Open` state.

### Journaling

SmplOS uses a **boundary-aware journal**. Each journal entry records:

```text
JournalEntry =
  operation         : the proposed state change
  boundary_defect   : ω_Δ
  repair_applied    : α ∈ C⁰ (if any)
  quotient_class    : [ω_Δ] ∈ Q¹
  obstruction_mass  : Φ₁([ω_Δ])
  closure_defect    : Γ₂([ω_Δ])
  terminal_class    : ExactRepair | StabilizedSurvivor | OpenObstruction | Refused
  descent_witness   : the authority chain
  replay_hash       : deterministic hash of the above

```text

Recovery replays the journal and verifies each entry's replay hash. Silent mutation during recovery is structurally impossible because the hash binds the terminal class to the descent witness.

### 2.4 IPC: Authority-Preserving Message Passing

Inter-process communication in SmplOS is boundary transport. A message crosses a process boundary, which means it crosses an Obstruction ABI boundary.

### The IPC problem in GTLA terms

Two processes $A$ and $B$ have distinct ObstructionABIs. A message from $A$ to $B$ is a representation transport:

$$
F: \mathcal{D}_A \to \mathcal{D}_B
$$

This transport requires a $\chi_F$ certificate (CODA-MUR). Without it, the message may silently mutate authority.

### SmplOS IPC protocol

```text
SmplMessage =
  payload           : bytes
  source_abi        : ObstructionABI of sender
  target_abi        : ObstructionABI of receiver
  transport_cert    : χ_F certificate (how the message maps between ABIs)
  loss_ledger       : what was lost, projected, or approximated in transport
  descent_witness   : who authorized sending this message
  residual_status   : Exact | Survivor | Open

```text

The kernel IPC subsystem verifies:

1. The transport certificate is valid for the declared source and target ABIs.
2. The loss ledger accounts for every projected, approximated, or erased field.
3. The descent witness is not self-issued.
4. The residual status is consistent with the computed obstruction.

If the transport certificate is missing, the kernel returns `TransportCertificateMissing`. The message is not delivered.

### 2.5 Scheduler: Authority-Aware Scheduling

The scheduler in SmplOS makes scheduling decisions that are themselves boundary crossings. A context switch changes the active authority context.

### Scheduling as boundary composition

When the scheduler switches from process $A$ to process $B$, it composes two authority contexts. The Boundary Sufficiency Lemma (Claim 6 / Theorem III.2.1 equivalent) applies:

$$
E_A(\gamma_A) = 1 \text{ and } E_B(\gamma_B) = 1 \text{ does not imply } E_G(\gamma_B \star \gamma_A) = 1.
$$

Local pass does not guarantee global pass. The scheduler must check the composition boundary.

### SmplOS scheduling invariants

```text
SchedulerInvariant =

  1. No process may execute a syscall whose descent witness has expired.
  2. No process may accumulate residual above its declared budget.
  3. Context switch must preserve the composed authority context's invariants.
  4. A process in Open residual state is scheduled only in a sandbox.
  5. A process whose evaluator has been revoked is immediately suspended.

```text

The scheduler maintains a **residual budget** for each process. When a process accumulates nonzero residual through its syscalls, the budget decreases. When the budget reaches zero, the process is suspended and the residual is escalated.

### 2.6 Memory Management: Obstruction-Aware Pages

Memory pages in SmplOS carry metadata:

```text
SmplPage =

## conventional page fields (physical frame, flags, protection bits)

  carrier_id        : which carrier this page belongs to
  authority_level   : what evidence ceiling applies to this page
  residual_tag      : Exact | Survivor | Open
  write_descent     : replay hash of the last authorized write to this page

```text

### Memory protection as obstruction checking

A page fault triggers not just address translation but obstruction checking. If a write to a page would violate the page's declared invariants, the page fault handler returns a typed refusal rather than a segmentation fault.

```text
conventional: SIGSEGV (opaque crash)
SmplOS:       SmplPageFault(ObstructionNonzero(Φ₁=0.3, Γ₂=0.1), residual_packet)

```text

The process can inspect the residual packet and decide whether to apply a repair, request a lift, or refuse.

### 2.7 Network: Packet Authority

Network packets in SmplOS carry authority metadata in an extension header:

```text
SmplNetHeader =

## conventional IP/TCP/UDP headers

  smpl_authority_option:
    descent_witness_hash : H(descent_witness)
    transport_cert_hash  : H(χ_F)
    residual_status      : Exact | Survivor | Open | Unknown
    evaluator_id         : who terminalized this packet's authority
    evidence_ceiling     : ShapeOnly | LocalReplay | BoundaryChecked

```text

Incoming packets from non-SmplOS hosts arrive with `residual_status = Unknown` and `evidence_ceiling = ShapeOnly`. They are treated as proposals, not authority. The receiving process must supply its own descent witness before acting on the payload.

---

3. The Evaluator Sovereignty Boundary

---

### 3.1 No Self-Issued Terminalization

The kernel enforces:

$$
\boxed{\text{No process may terminalize its own authority claim.}}
$$

This is the OS realization of Evaluator Sovereignty (Theorem II.5 / Claim 8 from the 029 Research Ledger). Implementation:

1. Every process has an `evaluator_id` field.
2. The `evaluator_id` must reference a distinct process or kernel service.
3. A process cannot set its own `evaluator_id` to itself.
4. The kernel checks this invariant at process creation, `exec`, and authority escalation.

### 3.2 The Evaluator Service

SmplOS includes a privileged evaluator service (`smpld`) that:

1. Receives terminalization requests from processes.
2. Verifies descent packets against declared carriers.
3. Computes $\Phi_1$ and $\Gamma_2$ for proposed state changes.
4. Issues terminalized authority tokens with replay hashes.
5. Maintains an append-only audit log of all terminalization decisions.

The evaluator service itself is evaluated by a hardware-rooted trust anchor (TPM or equivalent). This is the C4 verifier-soundness boundary (§II.4.1): the irreducible trust root is located, not eliminated.

### 3.3 The Evidence Ceiling

No process can raise its own evidence ceiling. The ceiling lattice (§II.7):

$$
\mathsf{ShapeOnly} < \mathsf{LocalReplay} < \mathsf{BoundaryChecked} < \mathsf{ExternalOracleRequired}
$$

A process born at `LocalReplay` cannot promote itself to `BoundaryChecked` without an external oracle certificate. The kernel enforces monotonicity: $e_{\text{out}} \le e_{\text{in}}$ unless an external certificate is attached.

---

4. Composition and the Local-Green/Global-Red Problem

---

### 4.1 The Composition Checker

SmplOS includes a kernel-resident composition checker that verifies whether composed syscall sequences maintain global authority. This directly addresses the Boundary Sufficiency Lemma:

```text
CompositionCheck(syscall_sequence) =
  for each pair (syscall_i, syscall_i+1):
    compute evaluator gluing defect Δ_E = E_global - E_i · E_{i+1}
    if Δ_E ≠ 0:
      log composition failure
      refuse the sequence or require explicit composition certificate

```text

### 4.2 Transaction Boundaries

SmplOS supports explicit transaction boundaries at the syscall level:

```text
smpl_transaction_begin(descent_packet)
  ... sequence of syscalls ...
smpl_transaction_commit(composition_evidence)
  or
smpl_transaction_abort(residual_packet)

```text

The `composition_evidence` must demonstrate that the composed sequence has zero evaluator gluing defect, or that the nonzero defect is handled by a declared lift.

---

5. Compatibility Layer

---

### 5.1 POSIX Compatibility

SmplOS runs conventional Linux binaries through a compatibility shim:

```text
Legacy process:
  write(fd, buf, count)
    → smpl_write(fd, buf, count, DEFAULT_DESCENT, SHAPE_ONLY_EVIDENCE, &residual)

Where:
  DEFAULT_DESCENT = system-issued minimal descent packet
  SHAPE_ONLY_EVIDENCE = no obstruction evidence; evidence_ceiling = ShapeOnly

```text

Legacy processes run at `ShapeOnly` evidence ceiling. They can read and write, but:

1. Their authority claims are treated as proposals, not terminalized authority.
2. They cannot escalate to higher evidence ceilings.
3. They are sandboxed: their residual budget is capped.
4. Their syscalls are logged with `residual_status = Unknown`.

This means SmplOS is backward-compatible with all Linux software, but legacy software runs in a degraded authority mode. Native SmplOS software carries full authority packets.

### 5.2 Gradual Adoption

The adoption path is:

```text
Level 0: Run Linux binaries unchanged (ShapeOnly ceiling, sandboxed)
Level 1: Add descent packets to critical syscalls (LocalReplay ceiling)
Level 2: Add obstruction evidence to filesystem writes (BoundaryChecked ceiling)
Level 3: Full ObstructionABI declaration per process (ExternalOracleRequired available)

```text

Each level is backward-compatible with the previous one.

---

6. The Residual Doctrine at OS Level

---

### 6.1 Nonzero Residual Is Not Failure

The OS enforces:

> Nonzero residual is not failure.
> Silent promotion of nonzero residual is failure.

A process with nonzero residual can continue running. It cannot:

1. Claim its output is `Exact` when its residual is nonzero.
2. Pass its output to another process without declaring the residual.
3. Terminalize its own authority while carrying unresolved residual.

### 6.2 The Residual Ledger

Every process, file, and IPC channel has an append-only residual ledger:

```text
ResidualLedger =
  entries: Vec<ResidualEntry>

ResidualEntry =
  timestamp         : monotonic clock
  operation         : what was attempted
  residual_class    : ExactRepair | StabilizedSurvivor | OpenObstruction | Refused
  Phi1_value        : obstruction mass (if computed)
  Gamma2_value      : closure defect (if computed)
  action_taken      : Absorbed | Lifted | Logged | Escalated | Refused
  replay_hash       : deterministic hash

```text

The ledger is append-only. Entries cannot be deleted or modified. The kernel guarantees this by storing ledger pages in write-once memory regions (or by using cryptographic hash chains if hardware write-once memory is unavailable).

---

7. Security Model

---

### 7.1 What SmplOS Adds Beyond Linux Security

| Linux | SmplOS |
|:---|:---|
| DAC: permission bits | DAC + authority packets |
| MAC: SELinux/AppArmor labels | MAC + obstruction ABI + boundary checks |
| Capabilities: fine-grained permission bits | Capabilities + descent witnesses + evidence ceilings |
| Seccomp: syscall filtering | Seccomp + obstruction verification + composition checking |
| Namespaces: isolation | Namespaces + transport certificates for cross-namespace communication |

### 7.2 Attack Classes Addressed

| Attack class (from 029 Appendix B) | SmplOS defense |
|:---|:---|
| **Counterfeit packets** | No self-issued terminalization; descent witness required |
| **Fake replay / hash laundering** | Replay hash binds terminal to descent; kernel verifies |
| **Silent terminal mutation** | Loss ledger is append-only; mutation requires transport certificate |
| **Evaluator capture** | Evaluator is a separate service; kernel enforces separation |
| **Benchmark laundering** | Evidence ceiling prevents promotion without external oracle |

### 7.3 Threat Model Honesty

SmplOS does not defend against:

1. **Hardware attacks** below the trust anchor.
2. **Side-channel attacks** that bypass the authority pipeline.
3. **Bugs in the kernel** itself (the kernel is trusted computing base).
4. **Social engineering** that compromises the human evaluator.
5. **Denial of service** that exhausts the residual budget system.

The trust root is located at the evaluator service and its hardware anchor. This is the C4 boundary: irreducible, but shrinkable to a small audited kernel.

---

8. Implementation Roadmap

---

### 8.1 Component Status

| Component | Status | Implementation target |
|:---|:---|:---|
| Obstruction ABI definition | **Specified** (SMPLX-001) | Rust `smpl_abi` crate |
| Syscall packet interface | **Design** (this document) | Linux kernel module + `libsmpl` userspace library |
| VFS boundary layer | **Design** (this document) | FUSE-based prototype → kernel VFS patch |
| IPC transport certificates | **Design** (this document) | D-Bus extension or custom IPC |
| Scheduler authority checks | **Design** (this document) | CFS scheduler patch |
| Evaluator service (`smpld`) | **Design** (this document) | Rust daemon with TPM binding |
| POSIX compatibility shim | **Design** (this document) | `LD_PRELOAD` shim → kernel shim |
| Residual ledger | **Design** (this document) | `/proc/smpl/` interface |
| Composition checker | **Design** (this document) | eBPF-based prototype → kernel module |

### 8.2 Build Order

The build order follows the tower recommendation from 029 Appendix C:

```text
Phase 1 (Foundation):
  Packet schema, terminal taxonomy, GTLA index, replay harness
  → smpl_abi crate, libsmpl, packet serialization

Phase 2 (Minimum Viable Assurance Core):
  FOC verifier, FDA gate, MUR transport, sandbox broker
  → smpld evaluator, syscall gate, POSIX shim

Phase 3 (Filesystem and IPC):
  VFS boundary layer, IPC transport, composition checker
  → FUSE prototype, D-Bus extension, eBPF composition checker

Phase 4 (Scheduler and Memory):
  Authority-aware scheduler, obstruction-aware pages
  → CFS patch, page fault handler extension

Phase 5 (Hardening):
  Red-team harness, adversarial packet tests, performance optimization
  → counterfeit packet test suite (Woland Review Action 2)

```text

---

9. Relationship to the Simplex Stack

---

```text
GTLA / Omega Tower:
  Authority discipline -- the theory

029 Authority Gap:
  AI control surface -- why this matters for AI

SMPLX-000 AutoP/STPU:
  Proof-certificate-refusal runtime -- the execution substrate

SMPLX-001 Boundary-Oriented Programming:
  Compiler/ABI theory -- how programs declare boundaries

SMPLX-001 SmplOS:                        ← this document
  Operating system -- where authority is enforced at the hardware boundary

SMPLX-003 SmplCache:
  Certified CDC cache repair -- the database/cache layer

```text

SmplOS sits between the compiler (which emits Obstruction ABI declarations) and the hardware (which provides the trust anchor). It is the enforcement layer.

---

10. Final Kernel

---

Linux asks: *May this process do this?*

SmplOS asks: *Has this process's claim been terminalized through declared finite descent, with replayable evidence, certified transport, and nonzero residual either handled or declared?*

$$
\boxed{
\text{Permission is a bit. Authority is a packet.}
}
$$

The operating system is the last boundary before hardware. If authority is not enforced there, it is not enforced.

```text
Types say what can be called.
Obstruction ABI says what can be safely composed.
The kernel says what can be executed.
SmplOS says what has been authorized.

```text
