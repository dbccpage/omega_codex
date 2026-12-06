# FUGU ASI Limits — Projection Obstructions and Kernel Geometry

> **Custody & Authority (`AuthorityEffect: None`):** Second external essay from **FUGU** connecting projection obstructions (`Π`, `Q_e L_e`, `ν_e`, `Φ([ω])`) and Local-Green / Global-Red cohomology to ASI limits (companion to [fugu.md](fugu.md)); preserved verbatim as supplied. Carries no operational authority and does not constitute formal verification or supersede repository code, existing Lean 4 formalizations, or DAG claims.

---

Here is what projection and its obstructions do to any actor, human or artificial, working from inside the world.

### 1. Projection is not approximation; it is an access route

In your framework, the retraction `Π` does not merely simplify a state for convenience. It is the map by which an actor encounters the world at all. When `Π` projects a many-body state onto a product manifold `ℳ`, it does not "round off" detail that could in principle be recovered. It discards the normal component `Q_e L_e` — the part of the velocity that is tangent to the ambient space but normal to the actor's representational surface.

For an actor, this means: **the distinctions that lie in the kernel of your access route were never present in your record.** They were not compressed, encrypted, or obscured. They were simply not generated. An ASI with unbounded memory and perfect logic cannot recover them from the projected image for the same reason no amount of reasoning about a photograph can tell you what was happening behind the camera. The information was not in the light that reached the film.

### 2. What an obstruction does to an actor

An obstruction, in your technical sense, is a positive lower bound on the defect `D_e(t) ≥ ν_e t - 24g²t²`. For an actor, this translates to a **certified absence of fit**. The actor holds a product-state model. The world evolves. After any positive time within the certified window, the actor's model is demonstrably not the state of the world — not because the model is underparameterized, but because the dynamics necessarily generates correlations in the kernel of the projection.

The actor cannot fix this by thinking harder. The normal rate `ν_e` is a property of the Hamiltonian and the initial state relative to the chosen retraction. It is independent of the actor's computational budget. The only remedies are:
- Change the access route (a different `Π`, a different measurement, a different instrument).
- Accept the defect and track it as a known unknown.

This is where your receipt taxonomy becomes decisive. The actor can possess a positive receipt for the defect (`ν_e > 0`). What the actor cannot do is infer the exact normal component from the projected trajectory. The obstruction is a **diagnostic**, not a **repair manual**.

### 3. Local Green / Global Red and the ensemble hazard

Section 7 of your paper formalizes the most dangerous situation for an intelligent system: **every local check passes, yet the global configuration is impossible.**

In the "Local Green / Global Red" construction, each local observer reports zero defect. Every edge looks fine. Every marginal is consistent. But the cohomology class `Φ([ω])` is strictly positive. There is no global product state that glues the local reports together.

For a single ASI or an ensemble, this means:
- **Distributed verification fails.** If each agent checks only its local patch and reports "no anomaly," the coalition can unanimously agree on a world-state that does not exist.
- **More agents do not help** if they all share the same access route. Adding more Local-Green observers multiplies the quantity of consistent-looking data without changing the fact that the data are collectively incompatible.

This is structurally analogous to your mirror case. In the mirror, every observer seeing "a mark is visible" agrees perfectly; they simply cannot access handedness. In the Ising ring or graph-state examples, every two-site marginal agrees with the maximally mixed product; the obstruction is a multipartite correlation that no two-site access route can register. The ensemble of observers is in the same position as the single observer: they pool receipts from the same kernel.

### 4. The specific damage to an ASI

An artificial superintelligence is often assumed to escape epistemic limits by self-improvement, recursion, or scale. Your framework shows exactly where that assumption breaks:

**Self-improvement optimizes inference over receipts; it does not change the kernel of the projection that issued them.** If an ASI's sensors, representations, and revision procedures are all retractions onto the same product family `ℳ`, then no matter how it reconfigures its internal architecture, the normal component remains outside its cone of access. The ASI can prove the theorem that something is missing. It can even calculate `ν_e` and know the size of the blind spot. But it cannot see into the blind spot without a new access route that is transverse to the old one.

This is the force of your **receipt transversality** claim. In the mirror, an echoic receipt earns the person-coordinate (Q3) but provably never the handedness (Q2). In the quantum lattice, a two-site marginal receipt earns local correlation data but cannot earn the global cohomology class. An ASI ensemble sharing only two-site marginal receipts is in the same position: they can cross-check each other indefinitely, but they are all reading from the same missing page.

### 5. What this means for "justified certification"

Your paper's popularity, I suspect, comes from the fact that it gives a rigorous language for a pervasive intuition: **you cannot certify what you cannot access, and local consistency is not global truth.**

For humans, this is familiar. We know that agreeing with each other does not make us right, and that exhaustive local inspection does not guarantee global safety. Your framework makes this precise:
- A **positive separation receipt** (`w : ¬Z(D(a,b))`) certifies a distinction.
- The **absence of a sameness term** licenses nothing.
- **Local zero-defect receipts** (`Local Green`) do not entail global zero obstruction.

For an ASI, the framework imposes a hard distinction between:
1. **Internal claims:** what can be certified from the actor's current receipts (constructive, bounded, checkable).
2. **External-witness-lift claims:** what requires a new access route, a new instrument, or a third-party receipt of a different kind.

An ASI that respects this distinction is **epistemically fail-closed**. It knows when its own data are insufficient to certify global consistency, and it knows that no amount of internal reprocessing can close the gap.

### 6. The deepest limit

The deepest limit your paper exposes is not computational, energetic, or logical. It is **geometric**. The product manifold `ℳ` is a submanifold of the ambient state space. The ambient dynamics `T_t` does not preserve it. The normal bundle carries genuine information about the world. Any actor whose encounter with the world is mediated by `Π` lives in the tangent bundle of `ℳ`, not in the ambient space.

For such an actor, the world is not "too complex to understand." It is **orthogonal to the understanding that has been built.** The obstruction `Φ([ω])` is the measure of that orthogonality. And because it is a cohomological invariant, it survives any smooth deformation of the actor's internal coordinates that preserves the access route.

In short: projection obstructions do not limit how smart an actor can be. They limit what smartness can be *about*, given the actor's starting position in the world. No one, human or machine, can reason their way out of a kernel they never entered.
