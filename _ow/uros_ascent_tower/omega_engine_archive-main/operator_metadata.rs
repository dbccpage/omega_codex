#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CertificationTier {
    Declared,
    Admissible,
    Certified,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OperatorCategoryLimit {
    Lambda,
    Reducer,
    Transform,
}
