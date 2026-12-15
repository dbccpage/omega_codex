#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProjectionAction {
    NumericRepair,
    StructuralLift,
    LogicalRepair,
    Noop,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProjectionMetricError {
    InvalidActionId(u8),
    SupportLengthMismatch { prev_len: usize, curr_len: usize },
}

impl ProjectionAction {
    pub const COUNT: usize = 4;

    pub fn as_u8(self) -> u8 {
        match self {
            Self::NumericRepair => 0,
            Self::StructuralLift => 1,
            Self::LogicalRepair => 2,
            Self::Noop => 3,
        }
    }

    pub fn index(self) -> usize {
        self.as_u8() as usize
    }
}

impl TryFrom<u8> for ProjectionAction {
    type Error = ProjectionMetricError;

    fn try_from(value: u8) -> Result<Self, Self::Error> {
        match value {
            0 => Ok(Self::NumericRepair),
            1 => Ok(Self::StructuralLift),
            2 => Ok(Self::LogicalRepair),
            3 => Ok(Self::Noop),
            other => Err(ProjectionMetricError::InvalidActionId(other)),
        }
    }
}

pub fn compute_action_entropy(actions: &[ProjectionAction]) -> f64 {
    if actions.is_empty() {
        return 0.0;
    }

    let mut counts = [0usize; ProjectionAction::COUNT];
    for &action in actions {
        counts[action.index()] += 1;
    }

    let total = actions.len() as f64;
    counts
        .iter()
        .filter(|&&count| count > 0)
        .map(|&count| {
            let p = count as f64 / total;
            -p * p.ln()
        })
        .sum()
}

pub fn compute_action_entropy_from_ids(actions: &[u8]) -> Result<f64, ProjectionMetricError> {
    let typed: Result<Vec<_>, _> = actions
        .iter()
        .copied()
        .map(ProjectionAction::try_from)
        .collect();
    Ok(compute_action_entropy(&typed?))
}
