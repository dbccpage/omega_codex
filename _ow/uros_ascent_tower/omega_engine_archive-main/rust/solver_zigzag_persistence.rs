use nalgebra::DMatrix;

use crate::obstruction_engine::solvers::solver_resolution_free_sheaf_cohomology::rank;

/// A cohomology-vector-space snapshot in a zigzag sequence.
#[derive(Debug, Clone)]
pub struct ZigzagStep {
    pub dimension: usize,
    pub map_to_next: Option<DMatrix<f64>>,
}

/// Persistence interval witness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PersistenceInterval {
    pub birth: usize,
    pub death: Option<usize>,
    pub generator_index: usize,
}

#[derive(Debug, Clone, PartialEq)]
pub struct ZigzagPersistenceResult {
    pub intervals: Vec<PersistenceInterval>,
    pub transition_ranks: Vec<usize>,
    pub tolerance_used: f64,
}

/// Computes persistence intervals for maps expressed in compatible bases.
///
/// The maps are treated as algebraic transition witnesses between adjacent
/// cohomology vector spaces. The function returns intervals only; it applies
/// no statistical significance filtering.
pub fn zigzag_persistence(
    steps: &[ZigzagStep],
    tolerance: f64,
) -> Result<ZigzagPersistenceResult, String> {
    if !tolerance.is_finite() || tolerance < 0.0 {
        return Err("zigzag persistence tolerance must be finite and non-negative".to_string());
    }
    if steps.is_empty() {
        return Ok(ZigzagPersistenceResult {
            intervals: Vec::new(),
            transition_ranks: Vec::new(),
            tolerance_used: tolerance,
        });
    }
    for i in 0..steps.len().saturating_sub(1) {
        let map = steps[i]
            .map_to_next
            .as_ref()
            .ok_or_else(|| format!("missing map from step {i} to {}", i + 1))?;
        if map.ncols() != steps[i].dimension || map.nrows() != steps[i + 1].dimension {
            return Err(format!(
                "zigzag map at step {i} has incompatible dimensions"
            ));
        }
    }

    let mut intervals = Vec::new();
    let mut transition_ranks = Vec::new();
    let mut active: Vec<PersistenceInterval> = (0..steps[0].dimension)
        .map(|generator_index| PersistenceInterval {
            birth: 0,
            death: None,
            generator_index,
        })
        .collect();

    for i in 0..steps.len().saturating_sub(1) {
        let map = steps[i].map_to_next.as_ref().unwrap();
        let surviving = rank(map, tolerance)
            .min(active.len())
            .min(steps[i + 1].dimension);
        transition_ranks.push(surviving);

        for interval in active.drain(surviving..) {
            intervals.push(PersistenceInterval {
                death: Some(i),
                ..interval
            });
        }

        let births = steps[i + 1].dimension.saturating_sub(surviving);
        let start_index = surviving;
        active.extend((0..births).map(|offset| PersistenceInterval {
            birth: i + 1,
            death: None,
            generator_index: start_index + offset,
        }));
    }

    intervals.extend(active);
    Ok(ZigzagPersistenceResult {
        intervals,
        transition_ranks,
        tolerance_used: tolerance,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn creates_birth_when_dimension_grows() {
        let steps = vec![
            ZigzagStep {
                dimension: 1,
                map_to_next: Some(DMatrix::from_row_slice(2, 1, &[1.0, 0.0])),
            },
            ZigzagStep {
                dimension: 2,
                map_to_next: None,
            },
        ];

        let result = zigzag_persistence(&steps, 1e-10).unwrap();

        assert_eq!(result.intervals.len(), 2);
        assert_eq!(result.transition_ranks, vec![1]);
        assert!(result.intervals.iter().any(|interval| interval.birth == 1));
    }
}
