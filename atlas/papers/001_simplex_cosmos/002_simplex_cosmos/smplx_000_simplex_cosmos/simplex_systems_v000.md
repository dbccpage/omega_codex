# Simplex Systems — v0.0.0

> **Status:** Working architecture document. Claims are scoped.
> **Core thesis:** Simplex is proof-carrying state movement.
> **Boundary:** SmplCache is the wedge, not the destination.

---

## The thesis

$$
\boxed{
\textbf{Simplex is proof-carrying state movement.}
}
$$

Or longer:

$$
\boxed{
\text{Simplex replaces mutation, locking, invalidation, and replay heuristics with boundary-certified execution.}
}
$$

You are describing an operating model, not a cache.

The name **Simplex System** fits because the core idea is:

$$
\boxed{
\text{Every state transition is a boundary, and every subsystem either repairs it exactly or admits obstruction.}
}
$$

---

## What already exists

The PTIR code is not vapor. It already has the outline of a **proof-carrying topological IR**:

$$
\text{program node} + \text{certificate} + \text{hash binding} + \text{geometry} + \text{commutation proof}
$$

The `PTIRNode` variants carry proof certificates, parity, topology-aware structure, and deterministic fingerprints. The constructor canonicalizes nodes, rejects canonical ID collisions, computes a diagram Merkle root, detects independent operations, and rejects missing commutation proofs as an $H^2$-style race/tear.

$$
\boxed{
\text{No silent execution. Every operation carries geometry and proof state.}
}
$$

One law across the stack:

$$
\boxed{
\text{A state transition is valid only if its boundary, commutation, repair, or obstruction certificate is valid.}
}
$$

The execution model:

$$
\text{repair if exact;} \quad
\text{commute if certified;} \quad
\text{route if masked;} \quad
\text{lift if witnessed;} \quad
\text{refuse if exhausted.}
$$

---

## The architecture claim

Today's stack:

$$
\text{write} \to \text{lock} \to \text{log} \to \text{invalidate} \to \text{replicate} \to \text{recompute}.
$$

Simplex:

$$
\text{write} \to h(e)\in C^1 \to [h(e)]\in Q^1 \to
\begin{cases}
\text{exact repair} \\
\text{commuting route} \\
\text{targeted invalidation} \\
\text{lift/refuse}
\end{cases}
$$

The write path is not a queue of mutations. It is a certified boundary pipeline.

### Locks are fallback terminals, not primitives

$$
\boxed{
\text{No locks unless the boundary calculus proves noncommutation or missing evidence.}
}
$$

| Traditional mechanism | Simplex replacement |
| --- | --- |
| lock | noncommutation certificate |
| invalidation | nonzero quotient obstruction |
| deadlock | cyclic unresolved dependency/witness graph |
| queue | ordered boundary ledger |
| WAL | durable boundary certificate stream |
| cache update | exact repair in $\operatorname{im}(d_0)$ |
| recompute | refused/local repair failure |
| schema migration | lift contract |

---

## The core theorem

### Boundary-Certified Execution Theorem

Let a system component $L$ have:

$$
C^0_L\xrightarrow{d_{0,L}}C^1_L
$$

where:

* $C^1_L$ is the space of changes/distinctions visible to $L$;
* $\operatorname{im}(d_{0,L})$ is the space of changes $L$ can repair exactly;
* $Q^1_L=C^1_L/\operatorname{im}(d_{0,L})$ is the obstruction space.

For a write event $e$, let $h_L(e)\in C^1_L$ be its boundary at layer $L$.

Then:

$$
[h_L(e)]=0
\iff
\text{L can repair the write locally}.
$$

If $[h_L(e)]\neq0$, then $L$ may not pretend repair. It must invalidate, lift, route, serialize, or refuse. That is the operating-system principle.

---

### Certified Commutation Gate

Let $(a,b)$ be two operations in a PTIR diagram. If the diagram marks $(a,b)$ as independent, then the PTIR is valid only if it carries a commutation proof for $(a,b)$.

If no commutation proof exists, construction fails with an $H^2$-tear.

The existing code enforces:

$$
(a,b)\in\text{independence}
\quad\wedge\quad
(a,b)\notin\text{commutation\_proofs}
\Rightarrow
\text{reject}.
$$

That is the algebraic replacement for "hope the concurrent operations are safe."

---

## The stack

| Layer | Role |
| --- | --- |
| **AutoP** | IR for state movement |
| **PTIR** | proof-carrying topological IR |
| **SimplexVM** | executor for certified boundary programs |
| **SmplCache** | first workload-facing repair/invalidation engine |
| **SimplexDB** | storage/query engine where writes are boundary packets |
| **SimplexOS** | runtime for scheduling certified state transitions |
| **TPU** | hardware acceleration for boundary, commutation, and quotient checks |

### AutoP: the IR of state movement

AutoP represents:

$$
\text{state},\quad
\text{edge},\quad
\text{boundary},\quad
\text{mask},\quad
\text{route},\quad
\text{repair},\quad
\text{commutation},\quad
\text{snapshot},\quad
\text{emit}.
$$

The VM instruction set:

```rust
AttachState      // C^0 cell
AttachEdge       // C^1 transition
ComputeBoundary  // ∂: C^1 → C^0
RouteBoundary    // shape-intersection routing
ApplyMask        // observer/policy quotient
UpdateAggregate  // cochain fold
CheckCommutation // H^2 independence test
EmitCdc          // durable boundary event
Snapshot         // persistence checkpoint

```text

Each instruction should return a certificate, not just perform an action:

```text
ComputeBoundary(edge) → BoundaryCert
RouteBoundary(boundary) → RouteCert
UpdateAggregate(boundary, agg) → ExactRepair | Obstruction
CheckCommutation(op1, op2) → Commutes | Noncommutes(witness)
EmitCdc(masked_boundary) → DurableBoundaryEvent

```text

AutoP becomes a proof-carrying write IR.

---

## The box

The "box" is a **boundary appliance**. Inside:

$$
\text{write events become boundary packets}.
$$

Every packet carries:

$$
h,\quad
\operatorname{support}(h),\quad
\text{mask},\quad
\text{repair status},\quad
\text{commutation status},\quad
\text{durability status}.
$$

$$
\boxed{
\text{CPU boots the OS. Simplex moves certified state.}
}
$$

---

## Naming discipline

For the product layer, expose industrial vocabulary only:

$$
\text{Boundary}, \quad \text{Repair}, \quad \text{Obstruction}, \quad \text{Commutation}, \quad \text{Certificate}, \quad \text{Snapshot}, \quad \text{Mask}.
$$

Keep quantum/topological names (`FadeevPopovGhost`, `TopologicalBraid`, `MagicStateInjection`, `YangBaxter`) in the research layer. For systems people, these trigger "crackpot" alarms unless fenced.

---

## 2030 shape

```text
Linux distro
  ↓
SimplexOS runtime
  ↓
AutoP IR
  ↓
SimplexVM / Simplex Engine
  ↓
SimplexDB + SmplCache + SmplCDC
  ↓
Boundary ledger / WAL replacement
  ↓
Flash / disk / network fabric

```text

Linux handles drivers, boot, and hardware mess. Simplex owns the state path:

$$
\text{event}
\to
\text{boundary}
\to
\text{proof-carrying IR}
\to
\text{repair/commute/obstruct}
\to
\text{durable certificate stream}.
$$

Do not sell it as "a better database." Sell it as:

$$
\boxed{
\text{A new execution substrate for stateful systems.}
}
$$

---

## Product ladder

Build the wedge sequence:

1. **SmplCache** — Prove exact repair vs invalidation for cached aggregates and query shapes.
2. **SmplCDC** — Convert write events into typed boundaries with before/after evidence.
3. **AutoP** — Make the boundary IR explicit and replayable.
4. **SimplexVM** — Execute AutoP programs and emit certificates.
5. **SimplexDB prototype** — A small embedded store where writes are boundary packets.
6. **SimplexOS runtime** — Scheduler for commutative/noncommutative boundary streams.
7. **TPU simulator** — Accelerate linear algebra and commutation checks before silicon.

---

## The slogans

$$
\boxed{
\text{Simplex: a database where writes carry proofs.}
}
$$

$$
\boxed{
\text{From mutation logs to boundary certificates.}
}
$$

$$
\boxed{
\text{The database industry treats writes as mutations. Simplex treats writes as certified boundaries.}
}
$$

---

## The warning

Your anger is useful fuel, but the market will not buy anger. It will buy:

$$
\text{lower invalidation},
\quad
\text{fewer stalls},
\quad
\text{auditable repair},
\quad
\text{simpler operations},
\quad
\text{less recomputation},
\quad
\text{clear failure modes}.
$$

So make the repo prove one thing brutally well:

$$
\boxed{
\text{Given a query shape and CDC event, SmplCache can prove repair or prove obstruction.}
}
$$

Once that is real, the rest is not a fantasy. It is a roadmap.

The purity is the power. But aim it. The proof discipline is what makes the ambition credible.
