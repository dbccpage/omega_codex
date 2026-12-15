# `solver_groebner_basis.rs` — Functorial Buchberger Algorithm
**Phase:** Phase 3.5 (R/G/B Pipeline)
**Agent:** 🔵 Blue Team (Architect)
**Target:** `solver_groebner_basis.rs`

## Axiomatic Preamble

The legacy `solver_groebner_basis.rs` resolves multivariate polynomial ideals via an unbounded `while` loop inside `compute_basis`. It treats monomials as isolated integer vectors. 

In the Omega Engine, an algebraic ideal is a subcomplex of the causal graph. Generating a Groebner basis is equivalent to resolving topological syzygies (obstructions). The algorithm must be lifted into an exact functorial transition mapped via `FixpointConverge`.

---

### 1. Base Types (The Topological State)

We reject raw polynomial arrays and loops. The state is a rigid snapshot of the ideal.

```rust
use crate::topology::GraphState;
use crate::solvers::fixpoint_converge::FixpointConverge;

/// Immutable snapshot of the Polynomial Ideal at step k.
#[derive(Clone)]
pub struct GroebnerState {
    pub graph: GraphState,
    pub basis_polynomials: Vec<Polynomial>, // Maps to 0-simplices
    pub syzygy_pairs: Vec<(usize, usize)>,  // Maps to 1-simplices (edges)
    pub unresolved_deficit: usize,          // Count of non-zero S-polynomials
    pub depth: usize,
}

impl GroebnerState {
    pub fn try_new(graph: GraphState, initial_basis: Vec<Polynomial>) -> Self {
        todo!("Construct pure initial state generating all (i, j) pairs")
    }
}
```

---

### 2. Observables (The Witnesses)

The reduction of an S-polynomial is an elimination of an $\ell^1$-topological obstruction.

```rust
pub trait GroebnerObservables {
    /// The number of unresolved syzygy pairs remaining. The fixpoint is reached when this is 0.
    fn syzygy_deficit(&self) -> usize;
    
    /// Verify that the polynomials form a strict topological grading (Grevlex).
    fn verify_grading(&self) -> Result<(), TopologicalObstruction>;
}
```

---

### 3. Operators (The Functor)

The mutation loop `while i < basis.len() { ... }` is **BANNED**. The operator must take the highest-priority pair, resolve the S-polynomial, reduce it, and return a new immutable state.

```rust
/// The pure transition operator for one step of the Buchberger resolution.
pub struct BuchbergerStepFunctor;

impl FixpointConverge for BuchbergerStepFunctor {
    type State = GroebnerState;

    /// Pure transition: S_k -> S_{k+1}
    fn step(&self, state: &Self::State) -> Result<Self::State, ConvergenceError> {
        // PROHIBITED: while loops or mutable basis expansion.
        
        let (mut new_basis, mut new_pairs) = (state.basis_polynomials.clone(), state.syzygy_pairs.clone());
        
        // 1. Pop the highest priority syzygy edge
        let (i, j) = new_pairs.pop().ok_or(ConvergenceError::AlreadyConverged)?;
        
        // 2. Functional S-Polynomial generation
        let s_poly = generate_s_polynomial(&new_basis[i], &new_basis[j]);
        
        // 3. Functional Reduction
        let reduced = reduce_polynomial_functional(s_poly, &new_basis);
        
        // 4. Update state purely
        if !reduced.is_zero() {
            let new_idx = new_basis.len();
            new_basis.push(reduced.monic());
            for idx in 0..new_idx {
                new_pairs.push((idx, new_idx));
            }
        }
        
        Ok(GroebnerState {
            graph: state.graph.clone(),
            basis_polynomials: new_basis,
            syzygy_pairs: new_pairs.clone(),
            unresolved_deficit: new_pairs.len(),
            depth: state.depth + 1,
        })
    }

    fn is_fixpoint(&self, _prev: &Self::State, next: &Self::State) -> bool {
        next.unresolved_deficit == 0
    }
}
```

---

### 4. Algebra (The Fixpoint Runner)

Because `BuchbergerStepFunctor` implements `FixpointConverge`, the iteration delegates to `fixpoint_bounded_recursion`. Dickson's Lemma guarantees termination mathematically, so the Banach contraction limit applies explicitly.

---

### 5. Integration Test Spec

To guarantee the Green Team executes this accurately, they must write `tests/integration_solver_groebner.rs` enforcing the following:

1. **Setup:** Construct a `GroebnerState` with a known non-trivial ideal (e.g., $x^2 + y, xy + x$).
2. **Execute:** Run the `fixpoint_bounded_recursion(BuchbergerStepFunctor)`.
3. **Assert:** The resulting `unresolved_deficit` MUST be exactly 0.
4. **Assert:** The final basis must exactly match the reduced Groebner basis calculated analytically. No `while` loops may exist in the execution path.
