# `solver_langlands_automorphic_matcher.rs` — Langlands Automorphic Matcher
**Phase 3.5: The Solvers SAGA**
**Omega Engine Architecture Lead**
*Strict Topological Enforcement Active — Procedural Loops Rejected*

---

## 🔷 1. Base Types (The Topological State)

We reject the procedural `while` queue iteration used to calculate `SyntacticOrbit::from_generators`. The closure of a permutation group under composition must be modeled as a limit sequence of states, reaching a fixed point when the group stops growing.

```rust
/// Immutable state tracking the orbit closure generation (Schreier-Sims approximation).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OrbitClosureState {
    pub generators: Vec<Permutation>,
    pub current_group: std::collections::BTreeSet<Permutation>,
    pub active_frontier: std::collections::BTreeSet<Permutation>,
}

impl OrbitClosureState {
    pub fn try_new(generators: Vec<Permutation>) -> Result<Self, String> {
        if generators.is_empty() {
            return Ok(Self {
                generators: vec![],
                current_group: std::collections::BTreeSet::new(),
                active_frontier: std::collections::BTreeSet::new(),
            });
        }
        
        let dim = generators[0].len();
        let identity = Permutation::new((0..dim).collect()).unwrap();
        
        let mut initial_group = std::collections::BTreeSet::new();
        initial_group.insert(identity.clone());
        let mut initial_frontier = std::collections::BTreeSet::new();
        initial_frontier.insert(identity);

        Ok(Self {
            generators,
            current_group: initial_group,
            active_frontier: initial_frontier,
        })
    }
}
```

## 🔷 2. Observables (The Witnesses)

The final orbit group acts as the witness of symmetry, along with the automorphic spectrum extracted by Hecke-like operators.

```rust
/// The finite permutation closure.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SyntacticOrbit {
    pub permutations: Vec<Permutation>,
}

impl From<OrbitClosureState> for SyntacticOrbit {
    fn from(state: OrbitClosureState) -> Self {
        Self {
            permutations: state.current_group.into_iter().collect(),
        }
    }
}
```

## 🔷 3. Operators (The Functor)

We define the `OrbitExpansionFunctor` that implements `FixpointConverge`. It maps the current boundary of permutations against the generators to produce the next boundary.

```rust
pub struct OrbitExpansionFunctor;

impl crate::solvers::fixpoint_converge::FixpointConverge for OrbitExpansionFunctor {
    type State = OrbitClosureState;
    type Error = String;

    /// Expands the active frontier by composing with all generators.
    /// Returns the mutated state, halting when the frontier is empty.
    fn step(&self, state: &Self::State) -> Result<Self::State, Self::Error> {
        if state.active_frontier.is_empty() {
            return Ok(state.clone()); // Fixpoint reached
        }

        let mut next_frontier = std::collections::BTreeSet::new();
        let mut next_group = state.current_group.clone();

        for p in &state.active_frontier {
            for g in &state.generators {
                // Apply left composition
                if let Ok(cand) = g.compose(p) {
                    if next_group.insert(cand.clone()) {
                        next_frontier.insert(cand);
                    }
                }
                // Apply right composition
                if let Ok(cand) = p.compose(g) {
                    if next_group.insert(cand.clone()) {
                        next_frontier.insert(cand);
                    }
                }
            }
        }

        Ok(OrbitClosureState {
            generators: state.generators.clone(),
            current_group: next_group,
            active_frontier: next_frontier,
        })
    }

    fn has_converged(&self, prev: &Self::State, curr: &Self::State) -> bool {
        curr.active_frontier.is_empty()
    }
}
```

## 🔷 4. Algebra (The Fixpoint Runner)

To compute the orbit closure, we simply pass the initial state into `fixpoint_bounded_recursion`.

```rust
impl SyntacticOrbit {
    pub fn from_generators(generators: Vec<Permutation>) -> Result<Self, String> {
        let initial_state = OrbitClosureState::try_new(generators)?;
        let functor = OrbitExpansionFunctor;
        
        let final_state = crate::solvers::fixpoint_bounded_recursion::fixpoint_bounded_recursion(
            &functor,
            initial_state,
            1000 // bounded finite order
        )?;
        
        Ok(final_state.into())
    }
}
```

## 🔷 5. Integration Test Spec

The Integration Test must reside in `tests/integration_solver_langlands.rs` and verify:

1. **Orbit Closure Guarantee (Symmetry Generation):**
   - Provide generators `(0, 1)` and `(1, 2)` for a 3-element array.
   - Assert `SyntacticOrbit::from_generators` completes successfully.
   - Assert the `SyntacticOrbit` contains exactly $3! = 6$ permutations (the full symmetric group $S_3$).

2. **Automorphic Spectrum Evaluation:**
   - Execute the `langlands_automorphic_matcher` against a sparse feature vector and an orbit.
   - Assert that `fermionic_exclude_holes` correctly prunes symmetrized holes (no loops!).
   - Verify that the resulting spectral residual perfectly separates symmetric vs non-symmetric structural templates.
