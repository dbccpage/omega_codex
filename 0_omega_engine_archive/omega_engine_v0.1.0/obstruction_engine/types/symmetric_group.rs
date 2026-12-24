#[derive(Debug, Clone, PartialEq, Eq, Hash, thiserror::Error)]
pub enum SymmetricPermutationError {
    #[error("value {value} is out of bounds for degree {degree}")]
    OutOfBounds { value: usize, degree: usize },
    #[error("duplicate mapping value {0}")]
    DuplicateValue(usize),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct SymmetricPermutation {
    data: Vec<usize>,
}

