use crate::obstruction_engine::types::{LocalObs, Region};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OperadOperation {
    pub name: String,
    pub arity: usize,
}

impl OperadOperation {
    pub fn new(name: impl Into<String>, arity: usize) -> Self {
        Self {
            name: name.into(),
            arity,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PartialComposition {
    pub outer: OperadOperation,
    pub inner: OperadOperation,
    pub slot: usize,
    pub arity: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OperadCompositionError {
    SlotOutOfRange { slot: usize, outer_arity: usize },
}

pub fn compose_arity(
    outer_arity: usize,
    slot: usize,
    inner_arity: usize,
) -> Result<usize, OperadCompositionError> {
    if slot >= outer_arity {
        return Err(OperadCompositionError::SlotOutOfRange { slot, outer_arity });
    }

    Ok(outer_arity + inner_arity - 1)
}

pub fn partial_compose(
    outer: OperadOperation,
    slot: usize,
    inner: OperadOperation,
) -> Result<PartialComposition, OperadCompositionError> {
    let arity = compose_arity(outer.arity, slot, inner.arity)?;
    Ok(PartialComposition {
        outer,
        inner,
        slot,
        arity,
    })
}

pub fn identity(region: Region, value: f64) -> LocalObs {
    LocalObs { region, value }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn partial_composition_updates_arity() {
        let outer = OperadOperation::new("m3", 3);
        let inner = OperadOperation::new("m2", 2);
        let composed = partial_compose(outer, 1, inner).expect("slot is valid");
        assert_eq!(composed.arity, 4);
        assert_eq!(composed.slot, 1);
    }

    #[test]
    fn partial_composition_rejects_missing_slot() {
        let err = partial_compose(
            OperadOperation::new("m1", 1),
            1,
            OperadOperation::new("m2", 2),
        )
        .unwrap_err();
        assert_eq!(
            err,
            OperadCompositionError::SlotOutOfRange {
                slot: 1,
                outer_arity: 1,
            }
        );
    }
}
