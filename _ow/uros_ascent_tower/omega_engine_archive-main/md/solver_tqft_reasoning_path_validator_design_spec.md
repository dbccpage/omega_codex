# `solver_tqft_reasoning_path_validator.rs` — TQFT Reasoning Path Validator
**Phase 3.5: The Solvers SAGA**
**Omega Engine Architecture Lead**
*Strict Topological Enforcement Active — Procedural Loops Rejected*

---

## 🔷 1. Base Types (The Topological State)

We reject procedural iteration (`for (idx, step) in path.iter().enumerate()`). Instead, we represent the evaluation state as an immutable topological presheaf over the 1-dimensional cobordism category (a sequence of morphisms).

```rust
/// The immutable evaluation state of a TQFT reasoning path.
/// Contains the accumulated topological invariants up to the current section.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TqftPathState {
    pub current_boundary: BoundaryObject,
    pub holonomy: Option<usize>,
    pub nonorientable_steps: Vec<usize>,
    pub checked_steps: usize,
    pub gauge_group_order: Option<usize>,
}

impl TqftPathState {
    /// Safely instantiate the initial vacuum state given a starting boundary.
    pub fn try_new(
        initial_boundary: BoundaryObject,
        gauge_group_order: Option<usize>,
    ) -> Result<Self, String> {
        if matches!(gauge_group_order, Some(0)) {
            return Err("Gauge group order must be strictly positive.".to_string());
        }
        Ok(Self {
            current_boundary: initial_boundary,
            holonomy: gauge_group_order.map(|_| 0),
            nonorientable_steps: Vec::new(),
            checked_steps: 0,
            gauge_group_order,
        })
    }
}
```

## 🔷 2. Observables (The Witnesses)

The observable in this context is the exact sequence of topological invariants accumulated along the path.

```rust
/// The algebraic witness extracted after full reduction of the reasoning path.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TqftReasoningPathWitness {
    pub holonomy: Option<usize>,
    pub nonorientable_steps: Vec<usize>,
    pub checked_steps: usize,
}

impl From<TqftPathState> for TqftReasoningPathWitness {
    fn from(state: TqftPathState) -> Self {
        Self {
            holonomy: state.holonomy,
            nonorientable_steps: state.nonorientable_steps,
            checked_steps: state.checked_steps,
        }
    }
}
```

## 🔷 3. Operators (The Functor)

We define a pure functor that maps a single `BordismStep` against the current `TqftPathState` to produce the successor state. This eliminates the `for` loop entirely by encoding the evaluation as a morphism.

```rust
pub struct TqftStepFunctor;

impl TqftStepFunctor {
    /// Applies a single cobordism morphism to the path state.
    /// Returns the mutated state or an explicit topological obstruction (Error).
    pub fn apply(state: &TqftPathState, step: &BordismStep) -> Result<TqftPathState, String> {
        // Interface Check: The source boundary must exactly match the current boundary.
        if step.source != state.current_boundary {
            return Err(format!("Non-composable interface at step {}: expected {:?}, got {:?}", state.checked_steps, state.current_boundary, step.source));
        }

        // Validity Check: Target boundary must obey the cobordism constraints.
        let expected_components = Self::expected_target_components(step.source.components, step.kind)
            .ok_or_else(|| format!("Invalid source for step {}", state.checked_steps))?;
            
        if expected_components != step.target.components {
            return Err(format!(
                "Invalid target at step {}: expected {}, got {}",
                state.checked_steps, expected_components, step.target.components
            ));
        }

        // Compute new invariants purely.
        let mut next_nonorientable = state.nonorientable_steps.clone();
        if step.kind == CobordismKind::Twist {
            next_nonorientable.push(state.checked_steps);
        }

        let next_holonomy = match (state.holonomy, state.gauge_group_order, step.symmetry_label) {
            (Some(current), Some(order), Some(label)) => Some((current + label) % order),
            (Some(current), _, None) => Some(current),
            _ => None,
        };

        Ok(TqftPathState {
            current_boundary: step.target.clone(),
            holonomy: next_holonomy,
            nonorientable_steps: next_nonorientable,
            checked_steps: state.checked_steps + 1,
            gauge_group_order: state.gauge_group_order,
        })
    }
    
    // Pure combinatorics mapping
    fn expected_target_components(source: usize, kind: CobordismKind) -> Option<usize> {
        match kind {
            CobordismKind::Identity | CobordismKind::Twist => Some(source),
            CobordismKind::Split => source.checked_add(1),
            CobordismKind::Merge => source.checked_sub(1),
            CobordismKind::Unit => (source == 0).then_some(1),
            CobordismKind::Counit => (source == 1).then_some(0),
        }
    }
}
```

## 🔷 4. Algebra (The Fixpoint Runner)

To evaluate an entire sequence of `BordismStep`s without procedural iteration, we delegate execution to the standard Rust functional combinator `try_fold`. This ensures that the recursion is safely bounded by the finite length of the input slice, guaranteeing termination.

```rust
pub fn compute_tqft_reasoning_path_witness(
    path: &[BordismStep],
    gauge_group_order: Option<usize>,
) -> Result<TqftReasoningPathWitness, String> {
    if path.is_empty() {
        return Ok(TqftReasoningPathWitness {
            holonomy: gauge_group_order.map(|_| 0),
            nonorientable_steps: vec![],
            checked_steps: 0,
        });
    }

    let initial_state = TqftPathState::try_new(path[0].source.clone(), gauge_group_order)?;
    
    let final_state = path.iter().try_fold(initial_state, |acc, step| {
        TqftStepFunctor::apply(&acc, step)
    })?;

    Ok(final_state.into())
}
```

## 🔷 5. Integration Test Spec

The Integration Test must reside in `tests/integration_solver_tqft.rs` and verify the categorical composition:

1. **Holonomy Accumulation (Orientable Sequence):**
   - Provide a valid cobordism path (e.g., Split -> Twist -> Merge).
   - Assert `compute_tqft_reasoning_path_witness` completes successfully.
   - Assert `holonomy` is correctly computed modulo the `gauge_group_order`.
   - Assert `nonorientable_steps` contains exactly the index of the `Twist` operator.

2. **Topological Obstruction (Non-composable):**
   - Provide a path where the target of Step 1 (`components: 2`) does not match the source of Step 2 (`components: 1`).
   - Assert the `try_fold` aborts immediately and returns a `Result::Err`.
