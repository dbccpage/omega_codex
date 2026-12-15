# `solver_sheaf_contextuality_detector.rs` — Sheaf Contextuality Detector
**Phase 3.5: The Solvers SAGA**
**Omega Engine Architecture Lead**
*Strict Topological Enforcement Active — Procedural Loops Rejected*

---

## 🔷 1. Base Types (The Topological State)

We reject procedural loops over section pairs (`for i in 0..n { for j in i+1..n }`). Instead, the presheaf evaluation must be modeled as an immutable structure that incrementally accumulates Cech 1-cochains.

```rust
/// The immutable evaluation state representing the ongoing computation of Cech 1-cochains.
#[derive(Debug, Clone, PartialEq)]
pub struct SheafEvaluationState {
    pub propositions: Vec<String>,
    pub prop_index: std::collections::BTreeMap<String, usize>,
    pub sections: Vec<LocalSection>,
    pub overlap_rows: Vec<(usize, usize)>,
    pub cech_one_cochain_rows: Vec<Vec<f64>>,
    pub disagreements: Vec<SectionDisagreement>,
    pub processed_pairs: usize,
}

impl SheafEvaluationState {
    /// Initialize the vacuum state for a given set of presheaf sections.
    pub fn try_new(sections: Vec<LocalSection>) -> Result<Self, String> {
        // Validation logic ...
        Ok(Self { /* ... */ })
    }
}
```

## 🔷 2. Observables (The Witnesses)

The `SheafContextualityWitness` extracts the topological invariants (the global section, or the non-trivial 1-cochain signaling contextuality) from the finalized evaluation state.

```rust
/// Exact finite-context gluing witness for a constant proposition presheaf.
#[derive(Debug, Clone)]
pub struct SheafContextualityWitness {
    pub propositions: Vec<String>,
    pub overlap_rows: Vec<(usize, usize)>,
    pub cech_one_cochain: DMatrix<f64>,
    pub disagreements: Vec<SectionDisagreement>,
    pub global_section: Option<BTreeMap<String, i8>>,
}

impl From<SheafEvaluationState> for SheafContextualityWitness {
    fn from(state: SheafEvaluationState) -> Self {
        // Construct DMatrix from `cech_one_cochain_rows`
        // Construct `global_section` if `disagreements` is empty
        // ...
    }
}
```

## 🔷 3. Operators (The Functor)

We define an operator that evaluates a *single* pair of overlapping sections, generating a differential morphism (a row in the Cech cochain).

```rust
pub struct CechBoundaryFunctor;

impl CechBoundaryFunctor {
    /// Applies the boundary operator $d^0$ to a pair of local sections.
    /// Evaluates the overlap and accumulates the difference.
    pub fn apply(state: &SheafEvaluationState, pair: (usize, usize)) -> SheafEvaluationState {
        let (i, j) = pair;
        let mut next_state = state.clone();
        
        let mut row = vec![0.0; state.propositions.len()];
        let mut has_overlap = false;

        for (prop, left_value) in &state.sections[i].assignments {
            if let Some(right_value) = state.sections[j].assignments.get(prop) {
                has_overlap = true;
                let col = state.prop_index[prop];
                row[col] = (*left_value as f64) - (*right_value as f64);
                
                if left_value != right_value {
                    next_state.disagreements.push(SectionDisagreement {
                        left_context: state.sections[i].context.clone(),
                        right_context: state.sections[j].context.clone(),
                        proposition: prop.clone(),
                        left_value: *left_value,
                        right_value: *right_value,
                    });
                }
            }
        }

        if has_overlap {
            next_state.overlap_rows.push((i, j));
            next_state.cech_one_cochain_rows.push(row);
        }

        next_state.processed_pairs += 1;
        next_state
    }
}
```

## 🔷 4. Algebra (The Fixpoint Runner)

To evaluate the combinatorial combinations of sections without raw `for` loops, we map the `CechBoundaryFunctor` over an explicit Cartesian sequence of pair indices via standard combinators (e.g., `.fold()`).

```rust
pub fn sheaf_contextuality_detector(
    sections: &[LocalSection],
) -> Result<SheafContextualityWitness, String> {
    let initial_state = SheafEvaluationState::try_new(sections.to_vec())?;
    
    // Generate the index pairs algebraically (1-simplices)
    let n = sections.len();
    let pairs = (0..n).flat_map(|i| ((i + 1)..n).map(move |j| (i, j)));
    
    // Fold the boundary functor over the 1-simplices
    let final_state = pairs.fold(initial_state, |acc, pair| {
        CechBoundaryFunctor::apply(&acc, pair)
    });

    Ok(final_state.into())
}
```

## 🔷 5. Integration Test Spec

The Integration Test must reside in `tests/integration_solver_sheaf_contextuality.rs` and verify the categorical composition:

1. **Contextual (Non-Gluing) System:**
   - Construct two local sections that overlap on proposition `p` but assign it contradictory values (e.g., `1` and `-1`).
   - Run the detector.
   - Assert `disagreements.len() == 1`.
   - Assert `global_section` is `None`.
   - Assert the 1-cochain evaluates to a non-zero differential (e.g., `2.0` or `-2.0`).

2. **Non-Contextual (Gluing) System:**
   - Construct two local sections that overlap on proposition `p` and assign it identical values.
   - Run the detector.
   - Assert `disagreements.is_empty()`.
   - Assert `global_section` is `Some` and contains the consistent assignments.
   - Assert the 1-cochain is strictly zero.
