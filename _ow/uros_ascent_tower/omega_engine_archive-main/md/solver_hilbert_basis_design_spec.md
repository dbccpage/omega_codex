# `solver_hilbert_basis.rs` — Pure Combinatorial Rational Cone Expansion
**Phase:** Phase 3.5 (R/G/B Pipeline)
**Agent:** 🔵 Blue Team (Architect)
**Target:** `solver_hilbert_basis.rs`

## Axiomatic Preamble

The legacy `solver_hilbert_basis.rs` contains critical procedural and continuous hallucinations. It uses an unbounded `loop { if !changed { break; } }` and relies on `f64.atan2()` to sort discrete integer rays. 

In the Omega Engine, rational cones are discrete geometrical sublattices. Continuous floats like `atan2()` break discrete determinism. The Hilbert basis expansion must be an exact topological closure mapped via `FixpointConverge`.

---

### 1. Base Types (The Topological State)

We reject raw `f64` sorting. The state maps to the boundary complex of the discrete cone.

```rust
use crate::topology::GraphState;
use crate::solvers::fixpoint_converge::FixpointConverge;

/// Immutable snapshot of the Rational Cone Basis at step k.
#[derive(Clone)]
pub struct ConeState {
    pub graph: GraphState,
    pub generators: Vec<IntVec2>,     // The integer rays spanning the cone
    pub max_determinant: i64,         // The topological volume invariant
    pub depth: usize,
}

impl ConeState {
    pub fn try_new(graph: GraphState, initial_rays: Vec<IntVec2>) -> Self {
        todo!("Construct pure state enforcing primitive discrete vectors")
    }
}
```

---

### 2. Observables (The Witnesses)

Continuous `atan2()` angles are **BANNED**. Observables must rely purely on the 2D cross product (determinant) which is an exact integer topological volume.

```rust
pub trait ConeObservables {
    /// Exact integer 2D cross product. Replaces f64.atan2().
    fn exact_integer_orientation(a: IntVec2, b: IntVec2) -> i64;
    
    /// The maximum pairwise determinant volume. The cone is unimodular (a Hilbert basis) iff this is <= 1.
    fn maximal_subcone_volume(&self) -> i64;
}
```

---

### 3. Operators (The Functor)

The mutation loop is **BANNED**. The operator projects non-unimodular adjacent rays into their vector sum until the entire cone is a unimodular triangulation.

```rust
/// The pure transition operator for one step of the Hilbert expansion.
pub struct HilbertExpansionFunctor;

impl FixpointConverge for HilbertExpansionFunctor {
    type State = ConeState;

    /// Pure transition: S_k -> S_{k+1}
    fn step(&self, state: &Self::State) -> Result<Self::State, ConvergenceError> {
        // PROHIBITED: loop { if !changed break; }
        
        // 1. Functional pairwise scan
        let mut new_generators = Vec::new();
        for window in state.generators.windows(2) {
            new_generators.push(window[0]);
            // If the subcone is not unimodular, expand the basis
            if Self::exact_integer_orientation(window[0], window[1]).abs() > 1 {
                new_generators.push(IntVec2 {
                    x: window[0].x + window[1].x,
                    y: window[0].y + window[1].y,
                }.primitive());
            }
        }
        new_generators.push(*state.generators.last().unwrap());
        
        // 2. Exact Integer Sorting (NO ATAN2 ALLOWED)
        Self::sort_discrete_rays(&mut new_generators);
        new_generators.dedup();

        let max_det = Self::calculate_max_determinant(&new_generators);

        Ok(ConeState {
            graph: state.graph.clone(),
            generators: new_generators,
            max_determinant: max_det,
            depth: state.depth + 1,
        })
    }

    fn is_fixpoint(&self, _prev: &Self::State, next: &Self::State) -> bool {
        next.max_determinant <= 1
    }
}
```

---

### 4. Algebra (The Fixpoint Runner)

Because `HilbertExpansionFunctor` implements `FixpointConverge`, the iteration delegates to `fixpoint_bounded_recursion`. Gordon's Lemma guarantees that a Hilbert basis is finite, so this algebraic reduction explicitly respects the Banach limit.

---

### 5. Integration Test Spec

To guarantee the Green Team executes this accurately, they must write `tests/integration_solver_hilbert.rs` enforcing the following:

1. **Setup:** Construct a `ConeState` with non-unimodular boundary rays `(1, 0)` and `(1, 2)`.
2. **Execute:** Run the `fixpoint_bounded_recursion(HilbertExpansionFunctor)`.
3. **Assert:** The resulting `max_determinant` MUST be exactly 1 or 0.
4. **Assert:** The resulting generator set must explicitly include the intermediate ray `(1, 1)`.
5. **Assert:** No `f64` types may exist anywhere in the generator sorting or mathematical assertions.
