# Everettian Branching in the Omega Engine

## 1. Introduction: The Quantum Leap in Proof Search

In standard LLM operations or classical tree searches (like MCTS), an AI explores a solution space one path at a time. If it hits a dead end, it backtracks. This is classical, Newtonian reasoning.

The **Omega Engine** (Lambda L164, located in `ascent/lambdas/l164/everett.rs`) abandons classical search for a system inspired by Hugh Everett's Many-Worlds Interpretation of quantum mechanics. When the system faces a decision point in a proof, it does not pick one path. It physically branches the universe of the proof, executing all mathematically viable strategies simultaneously.

These branches do not exist in isolation. They carry complex probability amplitudes (Born Rules), they constructively and destructively interfere with one another, and they are pruned not by heuristic guesses, but by strict topological obstruction (H¹ Cohomology) and Conflict-Driven Clause Learning (CDCL).

---

## 2. The Macroscopic View: How the Engine Works

When an English prompt enters `act_everett` in the Omega Engine pipeline (`courage/application/solve.py`), the `everett_branch_and_heal` PyO3 bridge is invoked:

```python
from anomalon_core import everett_branch_and_heal
everett_result = everett_branch_and_heal(dag_state, clause_db)
```

### 2.1 The Topology of the DAG
Instead of generating a text chain, Everett computes a `ManyWorldsDAG` (Directed Acyclic Graph).

At every logical junction, the node spawns up to **22 distinct children**. Why 22? Because the system's ontology defines exactly 22 fundamental mathematical proof tactics (e.g., Direct Algebraic Proof, Proof by Contradiction, Induction, Existential Witness, Specialization, Generalization, etc.).

Instead of rolling the dice on which strategy the LLM should output, Everett "splits the world" 22 ways.

### 2.2 Constructive and Destructive Interference
Because Everett is maintaining all worlds simultaneously, it can watch them collide.
* **Constructive Interference:** If *Branch 2* (Induction) and *Branch 4* (Combinatorial counting) both independently deduce the exact same intermediate lemma, their complex amplitudes add together ($\alpha_{total} = \alpha_1 + \alpha_2$). The probability weight of that sub-truth surges.
* **Destructive Interference:** If two branches contradict, their waves cancel out, mathematically destroying the probability of that shared assumption.

### 2.3 Solving the Multi-Verse
Ultimately, the branch that successfully reduces the $\ell^1$ topological defect to zero with the highest Born Rule probability crashes the wave function. It becomes the "winning" timeline, passing its result to the `act_healing` loop.

---

## 3. The Microscopic View: Inside the Rust Data Structures

Let's look at how this is executed in physical memory under `ascent/lambdas/l164/everett.rs`.

### 3.1 The Everett Arena

Memory management is handled via the `EverettArena` to avoid pointer chasing and guarantee strict Rust borrow-checker compliance across thousands of branching universes.

```rust
pub struct ManyWorldsDAG {
    pub arena: EverettArena,
    pub clause_db: ClauseDatabase,
    pub root: NodeId,
}

pub struct EverettArena {
    pub nodes: Vec<EverettNode>,
}

pub struct EverettNode {
    pub id: NodeId,
    pub parent: Option<NodeId>,
    pub children: Vec<NodeId>,  // Up to 22 fundamental strategies
    pub amplitude: Complex64,   // The quantum weight
    pub state: BranchState,
    pub clause_set: Vec<ClauseId>,
}
```

### 3.2 Born Rule Amplitudes
The `amplitude` is a `Complex64` (real + imaginary parts). The absolute probability of any universe existing is exactly the Born Rule:
$$ P(Branch) = \frac{|\alpha|^2}{\sum |\alpha_i|^2} $$

When a branch produces mathematical evidence that reduces the local $\ell^1$ residual, its amplitude is multiplied: $\alpha \to \alpha \cdot (1 + \delta)$. When it hits a local tear, $\alpha \to \alpha \cdot (1 - \delta)$.

### 3.3 Conflict-Driven Clause Learning (The Universal Pruning)
Exploring 22^N universes is computationally impossible. Everett relies on CDCL (borrowed from SAT solvers) to collapse failed dimensions instantly.

```rust
pub struct ClauseDatabase {
    pub clauses: Vec<Clause>,
    pub watch_lists: HashMap<Literal, Vec<ClauseId>>,
}
```

When *Branch 7* discovers that assumption $A \land B$ leads to a contradiction, the engine extracts the conflict clause $\neg(A \land B)$ and adds it to the `ClauseDatabase`. Instantly, **every other universe in the DAG** that relies on $A \land B$ is mathematically pruned. The engine learns across dimensions.

### 3.4 H¹ Cohomology (The Absolute Obstruction)
Sometimes a branch looks successful locally, but it cannot be glued into the global context (e.g., defining a smooth vector field on a sphere comb).

Everett continuously calculates the **First Cohomology Group ($H^1$)**.
* If $H^1 = 0$, the universe is free of topological holes.
* If $H^1 \neq 0$, an irreducible obstruction is detected. Everett will trigger an `ObstructionDetected` fatal error for that universe. It physically cannot exist.

### 3.5 Gauge Healing
If minor logical discontinuities arise that are *not* total $H^1$ obstructions, Everett applies **Gauge Healing**, treating the logic like a physics gauge field. It finds the minimal geometric transformation required to reconnect the torn logic patches, effectively "healing" a damaged universe without abandoning it.

---

## 4. Summary

The Everett engine is the realization of quantum computation on classical hardware via graph geometry. It replaces the probabilistic, hallucination-prone text generation of standard AI with a rigorous, interference-based, topologically-validated multiverse of formal mathematics.
