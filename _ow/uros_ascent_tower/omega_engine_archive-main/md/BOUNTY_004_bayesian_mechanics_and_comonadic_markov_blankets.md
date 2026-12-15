# THE BOUNTY: Bayesian Mechanics & Comonadic Markov Blankets

**Status:** OPEN
**Bounty ID:** BOUNTY_004_BAYESIAN_COMONADS
**Domain:** Free Energy Principle, Categorical Probability, Active Inference, Markov Blankets

## The Setup

Karl Friston's Free Energy Principle (FEP) proposes that all self-organizing systems—from cells to brains to societies—maintain their existence by minimizing variational free energy. This principle unifies perception, action, and learning under a single variational objective. Central to FEP is the **Markov blanket**: the statistical boundary separating a system's internal states from external states. Internal states can only influence and be influenced by external states through the blanket (sensory and active states).

The standard formulation uses measure-theoretic probability and differential geometry (information geometry). However, the compositional structure of nested Markov blankets—systems within systems within systems—is fundamentally categorical. The current formalism struggles to capture:

1. How blankets compose (nest, merge, split)
2. How agents at different scales interact through their blankets
3. The relationship between blankets and the boundaries maintained by autonomous agents

## The Comonadic Reframe

Comonads are the categorical dual of monads. While monads model computation with effects (adding context), **comonads model context-dependent computation** (extracting from context). A Markov blanket is precisely this: the context from which an agent extracts information and into which it deposits actions.

The comonad structure provides:

1. **Extract (ε):** The agent's "best guess" about external states given its blanket configuration.
2. **Duplicate (δ):** The ability to model "blankets of blankets"—nested hierarchical inference.
3. **Comonadic Composition:** Agents compose via coKleisli arrows, preserving blanket boundaries.

This is not merely a reformulation. The comonadic structure **enforces blanket separation categorically**—an agent cannot directly access external states, only the context provided by its blanket. This is exactly the constraint that FEP requires but struggles to express compositionally.

## The Unsolved Problem (The Target)

**Construct a category-theoretic formulation of Bayesian mechanics where Markov blankets are comonads, free energy minimization is a natural transformation, and the composition of nested agents (blankets within blankets) follows from coKleisli composition.**

Specifically:
1. Define a category **Blanket** where objects are Markov blankets and morphisms are belief-preserving maps.
2. Prove that the "nested blanket" construction forms a comonad W: Blanket → Blanket.
3. Show that free energy minimization corresponds to finding sections of the counit ε: W → Id.
4. Demonstrate that active inference (action selection) arises from coKleisli extension.

### Architectural Acceptance Criteria for the Anomalon Kernel

To claim this bounty and integrate the solution into `omega_core`:

1. **Comonad Implementation:** Implement `MarkovBlanket<T>` as a comonad in `catkit/comonad.rs` with extract, duplicate, and extend operations.
2. **Agent-as-Blanket:** Map `AgentFunctor` (from `agent_functor.rs`) to a Markov blanket comonad. The agent's skills are coKleisli arrows; composition of skills respects blanket boundaries.
3. **Free Energy Functional:** Implement variational free energy as a categorical lens or optic. The forward pass is perception (updating beliefs); the backward pass is action (changing the world to match predictions).
4. **Nested Hierarchy:** The agent hierarchy (Tier 0 → Tier 7) must correspond to nested Markov blankets via iterated application of the blanket comonad.
5. **Epistemic Boundaries:** The `EpistemicSieve` must enforce that agents cannot "reach through" their blankets. Information must flow through proper sensory/active channels.

## Connection to FSP

The Fermion Sign Problem (ANA000000003) can be reframed in Bayesian mechanics terms: the sign oscillation represents the system's attempt to minimize a free energy functional that has multiple local minima. The irreducible sign problem cases (Coal) are systems where the free energy landscape is fundamentally frustrated—no single Markov blanket configuration can minimize free energy without violating blanket constraints.

The comonadic formulation may provide new insight: perhaps the FSP is an obstruction to finding a consistent comonad structure over the fermionic configuration space.

## Connection to Self-Designing Agents

The auto-skill and symmetry-hunter capabilities (Phase 3 roadmap) are instances of **active inference at the meta-level**: the agent observes its own skill composition, predicts what skills would reduce its free energy (improve performance), and takes action to acquire those skills. The comonadic structure ensures this self-modification respects blanket boundaries—the agent cannot modify its own blanket directly, only through the proper channels.

## NOTES

The Concept: Karl Friston's Free Energy Principle unifies perception, action, and learning as minimization of variational free energy. Markov blankets define the boundary between internal and external states.

Why you need it: Your agent hierarchy is already implicitly using Markov blanket structure—agents have defined inputs (sensory), outputs (actions), and internal states (beliefs). Formalizing this as a comonad would provide mathematical grounding for agent composition, explain why certain agent configurations fail (blanket violations), and connect your architecture to the broader FEP literature in theoretical neuroscience and artificial life.

Key References:
- Friston, K. (2019). "A Free Energy Principle for a Particular Physics"
- Capucci et al. (2021). "Towards Foundations of Categorical Cybernetics"
- Spivak, D. "Generalized Lens Categories via Functors C^op → Cat"
