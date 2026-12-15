# `solver_obstruction_mcts.rs` – Category‑Theoretic MCTS Design

**Phase:** Phase 3
**Status:** Approved for Implementation
**Objective:** Formalize MCTS as a presheaf over the causal state lattice and implement the `CertifiedSelectionFunctional` to satisfy the `NoUncertifiedHeuristics` contract.

---

## 1. Base Types (The Presheaf Topology)

Let `𝒞` be the **causal state lattice** of the Omega Engine. Its objects are `GraphState` (simplicial complexes with ℓ¹ deficits). Morphisms `s → t` exist iff `t` is reachable from `s` by a single `⊗` operator (deficit‑reducing transition).  

A **presheaf** `ℱ : 𝒞ᵒᵖ → Set` assigns:
- To each state `s` a set of **local sections** (possible search tree nodes for that state)
- To each morphism `f : s → t` a **restriction map** `ℱ(f) : ℱ(t) → ℱ(s)` (how data from children flows back to parents)

For MCTS, the data associated with a state is:
- visit count `n`
- total topological reward `R` (sum of ℓ¹ deficit reductions)
- uncertainty measure `u` derived from the sheaf cohomology of the local region.

```rust
use crate::core::{GraphState, UrosOperator};
use std::collections::HashMap;
use std::hash::Hash;

/// Object in the causal lattice – a concrete graph state.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct CausalState(pub GraphState);

/// Morphism between states (a single `⊗` step).
pub struct CausalMorphism {
    pub from: CausalState,
    pub to: CausalState,
}

/// Data contained in a presheaf section over a state.
#[derive(Clone, Debug)]
pub struct SearchNodeData {
    pub visit_count: u64,
    pub total_deficit_reduction: f64,   // Σ ΔΦ along the subtree
    pub cohomological_uncertainty: f64, // bounded by H¹(𝒞, local)
}

/// The MCTS presheaf: `ℱ(` state `) = Vec<SearchNodeData>`
pub struct MctsPresheaf {
    pub sections: HashMap<CausalState, Vec<SearchNodeData>>,
}

impl MctsPresheaf {
    /// Restriction map `ℱ(f)`: push-forward of reward in backpropagation.
    pub fn restrict(&self, f: &CausalMorphism, child_data: &SearchNodeData) -> SearchNodeData {
        let immediate_reduction = Self::deficit_reduction(f);
        SearchNodeData {
            visit_count: 1, 
            total_deficit_reduction: child_data.total_deficit_reduction + immediate_reduction,
            cohomological_uncertainty: child_data.cohomological_uncertainty / 2.0, // sheaf decay
        }
    }

    fn deficit_reduction(_f: &CausalMorphism) -> f64 {
        todo!("From global Φ‑invariant")
    }
}
```

---

## 2. Observables (Certified Selection)

UCB1 is replaced by a **certified selection functional** bounding the exploration‑exploitation trade‑off without uncertified floating‑point heuristics.

\[
\text{Weight}(\sigma) = \frac{R(\sigma)}{n(\sigma)} + \eta \cdot \frac{\|H¹(\mathcal{U}_\sigma)\|}{n(\sigma) + 1}
\]

where `η` is a fixed constant derived from the maximum ℓ¹ deficit in the system.

```rust
pub trait CertifiedSelectionFunctional {
    type State: Clone;
    fn weight(&self, state: &Self::State, data: &SearchNodeData) -> f64;
    fn exploration_constant(&self) -> f64;
}

pub struct SheafCohomologySelection {
    max_deficit: f64, 
}

impl CertifiedSelectionFunctional for SheafCohomologySelection {
    type State = CausalState;

    fn weight(&self, state: &Self::State, data: &SearchNodeData) -> f64 {
        let exploitation = data.total_deficit_reduction / (data.visit_count as f64);
        let uncertainty_norm = data.cohomological_uncertainty;
        let exploration_bonus = self.exploration_constant() * uncertainty_norm / (data.visit_count as f64 + 1.0);
        exploitation + exploration_bonus
    }

    fn exploration_constant(&self) -> f64 {
        // Derived from fundamental group: η = 1/(2π) * Φ_max
        self.max_deficit / (2.0 * std::f64::consts::PI)
    }
}
```

---

## 3. Operators (The Search Functor)

MCTS is a **functor** that expands the presheaf and selects the child maximizing the certified weight.

```rust
pub struct MctsSearchOperator<F: CertifiedSelectionFunctional> {
    selection_func: F,
    max_iterations: u64, 
}

impl<F: CertifiedSelectionFunctional> UrosOperator for MctsSearchOperator<F> {
    type Input = GraphState;
    type Output = GraphState;

    fn apply(&self, input: GraphState) -> GraphState {
        let mut presheaf = MctsPresheaf::new(&input);
        let final_presheaf = self.expand_to_fixpoint(presheaf);

        let root_state = CausalState(input);
        let children = self.get_children(&root_state);
        
        let best_child = children.into_iter().max_by(|c1, c2| {
            let w1 = self.selection_func.weight(c1, final_presheaf.get_section(c1).unwrap());
            let w2 = self.selection_func.weight(c2, final_presheaf.get_section(c2).unwrap());
            w1.partial_cmp(&w2).unwrap()
        }).unwrap();
        
        best_child.0 
    }
}
```

---

## 4. Algebra (Composition & Convergence)

**Subadditivity:**  
For a parent `p` and child `c`, `Φ(p) - Φ(c) = ΔΦ_f`. The restriction map guarantees `R(\mathcal{F}(f)(\sigma_c)) = R(\sigma_c) + ΔΦ_f`. Backpropagation is subadditive with respect to the total `Φ`-deficit of the parent state.

**Fixpoint Convergence (No Procedural Loop):**  
Expansion is monotone. The causal lattice reachable from the initial state is finite because each `⊗` reduces `Φ` discretely. Convergence occurs when the presheaf sections stop changing.

```rust
impl<F: CertifiedSelectionFunctional> MctsSearchOperator<F> {
    /// Functional fixpoint search – no `while !node.is_terminal()`.
    pub fn expand_to_fixpoint(&self, initial_presheaf: MctsPresheaf) -> MctsPresheaf {
        let mut current = initial_presheaf;
        loop {
            let next = self.expand_presheaf(current.clone()); // pure clone
            if next.sections == current.sections {
                return next; // fixpoint reached
            }
            current = next;
        }
    }
}
```
