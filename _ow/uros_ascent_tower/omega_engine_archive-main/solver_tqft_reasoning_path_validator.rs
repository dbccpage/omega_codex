/// Boundary object represented only by component count.
///
/// This module checks algebraic composability of a reasoning path modeled as
/// cobordism-like transitions. It returns structural witnesses only; it has no
/// scores, ranking, or acceptance policy.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryObject {
    pub components: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CobordismKind {
    Identity,
    Split,
    Merge,
    Unit,
    Counit,
    Twist,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BordismStep {
    pub source: BoundaryObject,
    pub target: BoundaryObject,
    pub kind: CobordismKind,
    pub symmetry_label: Option<usize>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TqftReasoningPathWitness {
    pub holonomy: Option<usize>,
    pub nonorientable_steps: Vec<usize>,
    pub checked_steps: usize,
}

pub fn compute_tqft_reasoning_path_witness(
    path: &[BordismStep],
    gauge_group_order: Option<usize>,
) -> Result<TqftReasoningPathWitness, String> {
    if matches!(gauge_group_order, Some(0)) {
        return Err("gauge group order must be positive".to_string());
    }

    for (idx, step) in path.iter().enumerate() {
        let expected = expected_target_components(step.source.components, step.kind)
            .ok_or_else(|| format!("invalid source for step {idx}"))?;
        if expected != step.target.components {
            return Err(format!(
                "invalid target at step {idx}: expected {expected}, got {}",
                step.target.components
            ));
        }

        if let Some(next) = path.get(idx + 1) {
            if step.target != next.source {
                return Err(format!("non-composable interface at step {idx}"));
            }
        }
    }

    let nonorientable_steps = path
        .iter()
        .enumerate()
        .filter_map(|(idx, step)| (step.kind == CobordismKind::Twist).then_some(idx))
        .collect();

    let holonomy = gauge_group_order.map(|order| {
        path.iter()
            .filter_map(|step| step.symmetry_label)
            .fold(0usize, |acc, label| (acc + label) % order)
    });

    Ok(TqftReasoningPathWitness {
        holonomy,
        nonorientable_steps,
        checked_steps: path.len(),
    })
}

pub fn validate_tqft_reasoning_path(
    path: &[BordismStep],
    gauge_group_order: Option<usize>,
) -> Result<TqftReasoningPathWitness, String> {
    compute_tqft_reasoning_path_witness(path, gauge_group_order)
}

fn expected_target_components(source: usize, kind: CobordismKind) -> Option<usize> {
    match kind {
        CobordismKind::Identity | CobordismKind::Twist => Some(source),
        CobordismKind::Split => source.checked_add(1),
        CobordismKind::Merge => source.checked_sub(1),
        CobordismKind::Unit => (source == 0).then_some(1),
        CobordismKind::Counit => (source == 1).then_some(0),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn computes_composable_path_holonomy() {
        let path = vec![
            BordismStep {
                source: BoundaryObject { components: 1 },
                target: BoundaryObject { components: 2 },
                kind: CobordismKind::Split,
                symmetry_label: Some(1),
            },
            BordismStep {
                source: BoundaryObject { components: 2 },
                target: BoundaryObject { components: 1 },
                kind: CobordismKind::Merge,
                symmetry_label: Some(2),
            },
        ];

        let witness = compute_tqft_reasoning_path_witness(&path, Some(5)).unwrap();

        assert_eq!(witness.holonomy, Some(3));
        assert!(witness.nonorientable_steps.is_empty());
        assert_eq!(witness.checked_steps, 2);
    }
}
