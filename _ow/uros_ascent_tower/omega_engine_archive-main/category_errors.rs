#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum CategoricalConstructionError {
    #[error("invalid category construction input")]
    InvalidInput,
    #[error("invalid colimit result")]
    InvalidResult,
    #[error("colimit construction not implemented")]
    NotImplemented,
}
