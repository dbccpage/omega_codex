pub mod artifact;
pub mod decision;
pub mod registry;
pub mod testkit;
pub mod validator;
pub mod violation;

pub use artifact::{ValidationArtifact, ValidationResult, ValidationWitnessOrViolationSet};
pub use decision::ValidationDecision;
pub use registry::{ValidationRegistryError, ValidatorDescriptor, ValidatorId, ValidatorRegistry};
pub use validator::Validator;
pub use violation::{ValidationFailureMode, ValidationViolation};
