use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConstructorError {
    ParseError(String),
    SchemaMismatch,
    MissingRequiredField(&'static str),
    InvalidInvariant(String),
    NonFiniteNumericInput,
    UnsupportedRepresentation,
}

/// A Constructor is a deterministic boundary unit that converts raw or heterogeneous input 
/// into a validated internal `BaseType`. It may parse, decode, type-check, and validate. 
/// It may not repair, solve, optimize, search, register with the engine, or mutate runtime state.
pub trait Constructor<Raw, T>
where
    T: BaseType,
{
    fn construct(raw: Raw) -> Result<T, ConstructorError>;
}
