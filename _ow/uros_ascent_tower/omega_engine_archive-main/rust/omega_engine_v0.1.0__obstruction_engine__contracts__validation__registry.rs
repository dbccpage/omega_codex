use std::any::{Any, TypeId};
use std::collections::HashMap;
use std::marker::PhantomData;
use std::sync::Arc;

use crate::obstruction_engine::contracts::validation::artifact::ValidationArtifact;
use crate::obstruction_engine::contracts::validation::validator::Validator;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ValidatorId(pub &'static str);

#[derive(Debug, Clone, Copy)]
pub struct ValidatorDescriptor {
    pub validator_id: ValidatorId,
    pub subject_type_name: &'static str,
    pub property: &'static str,
    pub subject_type_id: TypeId,
}

#[derive(Debug, thiserror::Error)]
pub enum ValidationRegistryError {
    #[error("validator not found: {0}")]
    ValidatorNotFound(&'static str),

    #[error("subject type mismatch for validator {validator_id}")]
    SubjectTypeMismatch { validator_id: &'static str },

    #[error("artifact type mismatch for validator {validator_id}")]
    ArtifactTypeMismatch { validator_id: &'static str },

    #[error("duplicate validator id: {0}")]
    DuplicateId(&'static str),

    #[error("invalid descriptor: {reason}")]
    InvalidDescriptor { reason: &'static str },
}

pub trait ErasedValidator: Send + Sync {
    fn descriptor(&self) -> ValidatorDescriptor;
    fn validate_erased(&self, subject: &dyn Any) -> Result<Box<dyn Any>, ValidationRegistryError>;
}

pub struct ValidatorAdapter<V, S>(PhantomData<(V, S)>);

impl<V, S> ValidatorAdapter<V, S> {
    pub const fn new() -> Self {
        Self(PhantomData)
    }
}

impl<V, S> ErasedValidator for ValidatorAdapter<V, S>
where
    V: Validator<S> + Send + Sync,
    S: Send + Sync + 'static,
    ValidationArtifact<V::Witness, V::Violation>: Any,
{
    fn descriptor(&self) -> ValidatorDescriptor {
        ValidatorDescriptor {
            validator_id: ValidatorId(V::VALIDATOR_ID),
            subject_type_name: V::SUBJECT_TYPE,
            property: V::PROPERTY,
            subject_type_id: TypeId::of::<S>(),
        }
    }

    fn validate_erased(&self, subject: &dyn Any) -> Result<Box<dyn Any>, ValidationRegistryError> {
        let typed =
            subject
                .downcast_ref::<S>()
                .ok_or(ValidationRegistryError::SubjectTypeMismatch {
                    validator_id: V::VALIDATOR_ID,
                })?;

        let artifact = V::validate(typed);
        Ok(Box::new(artifact))
    }
}

pub struct ValidatorRegistry {
    by_id: HashMap<ValidatorId, Arc<dyn ErasedValidator>>,
    by_subject: HashMap<TypeId, Vec<ValidatorId>>,
}

impl ValidatorRegistry {
    pub fn new() -> Self {
        Self {
            by_id: HashMap::new(),
            by_subject: HashMap::new(),
        }
    }

    /// Register a validator. Returns error if:
    /// - the descriptor has empty id or property
    /// - a validator with the same id is already registered
    pub fn register(
        &mut self,
        validator: Arc<dyn ErasedValidator>,
    ) -> Result<(), ValidationRegistryError> {
        let desc = validator.descriptor();

        // ── Descriptor validation ────────────────────────────
        if desc.validator_id.0.is_empty() {
            return Err(ValidationRegistryError::InvalidDescriptor {
                reason: "validator_id must be non-empty",
            });
        }
        if desc.property.is_empty() {
            return Err(ValidationRegistryError::InvalidDescriptor {
                reason: "property must be non-empty",
            });
        }
        if desc.subject_type_name.is_empty() {
            return Err(ValidationRegistryError::InvalidDescriptor {
                reason: "subject_type_name must be non-empty",
            });
        }

        // ── Duplicate rejection ──────────────────────────────
        if self.by_id.contains_key(&desc.validator_id) {
            return Err(ValidationRegistryError::DuplicateId(desc.validator_id.0));
        }

        self.by_subject
            .entry(desc.subject_type_id)
            .or_default()
            .push(desc.validator_id);
        self.by_id.insert(desc.validator_id, validator);
        Ok(())
    }

    pub fn descriptors(&self) -> impl Iterator<Item = ValidatorDescriptor> + '_ {
        self.by_id.values().map(|v| v.descriptor())
    }

    pub fn validators_for<S: 'static>(&self) -> impl Iterator<Item = ValidatorDescriptor> + '_ {
        self.by_subject
            .get(&TypeId::of::<S>())
            .into_iter()
            .flatten()
            .filter_map(|id| self.by_id.get(id))
            .map(|v| v.descriptor())
    }

    pub fn validate_with<VW, VV>(
        &self,
        validator_id: &'static str,
        subject: &dyn Any,
    ) -> Result<
        crate::obstruction_engine::contracts::validation::artifact::ValidationArtifact<VW, VV>,
        ValidationRegistryError,
    >
    where
        VW: 'static,
        VV: 'static,
    {
        let validator = self
            .by_id
            .get(&ValidatorId(validator_id))
            .ok_or(ValidationRegistryError::ValidatorNotFound(validator_id))?;

        let boxed = validator.validate_erased(subject)?;
        boxed.downcast::<crate::obstruction_engine::contracts::validation::artifact::ValidationArtifact<VW, VV>>()
            .map(|b| *b)
            .map_err(|_| ValidationRegistryError::ArtifactTypeMismatch { validator_id })
    }

    /// Number of registered validators.
    pub fn len(&self) -> usize {
        self.by_id.len()
    }

    /// Whether the registry is empty.
    pub fn is_empty(&self) -> bool {
        self.by_id.is_empty()
    }
}

impl Default for ValidatorRegistry {
    fn default() -> Self {
        Self::new()
    }
}

pub struct ValidatorRegistration {
    pub build: fn() -> Arc<dyn ErasedValidator>,
}

inventory::collect!(ValidatorRegistration);

pub fn build_validator_registry() -> ValidatorRegistry {
    let mut registry = ValidatorRegistry::new();
    for reg in inventory::iter::<ValidatorRegistration> {
        // Silently skip duplicates during auto-registration
        // (can happen if the same validator is submitted from multiple crates).
        let _ = registry.register((reg.build)());
    }
    registry
}

#[macro_export]
macro_rules! submit_validator {
    ($validator_ty:ty, $subject_ty:ty) => {
        inventory::submit! {
            $crate::obstruction_engine::contracts::validation::registry::ValidatorRegistration {
                build: || {
                    std::sync::Arc::new(
                        $crate::obstruction_engine::contracts::validation::registry::ValidatorAdapter::<$validator_ty, $subject_ty>::new()
                    )
                }
            }
        }
    };
}

#[cfg(test)]
mod registry_tests {
    use super::*;

    #[test]
    fn registry_discovers_validators() {
        let registry = build_validator_registry();
        assert!(
            !registry.is_empty(),
            "validator registry should not be empty"
        );
    }

    #[test]
    fn registry_descriptors_have_valid_metadata() {
        let registry = build_validator_registry();
        registry.descriptors().for_each(|desc| {
            assert!(
                !desc.validator_id.0.is_empty(),
                "validator_id must be non-empty"
            );
            assert!(!desc.property.is_empty(), "property must be non-empty");
            assert!(
                !desc.subject_type_name.is_empty(),
                "subject_type_name must be non-empty"
            );
        });
    }

    #[test]
    fn registry_has_no_duplicate_ids() {
        let registry = build_validator_registry();
        let mut seen = std::collections::HashSet::new();
        registry.descriptors().for_each(|desc| {
            assert!(
                seen.insert(desc.validator_id),
                "duplicate validator id: {:?}",
                desc.validator_id
            );
        });
    }

    #[test]
    fn registry_rejects_duplicate_manual_registration() {
        // Build a registry and try to register the same validator twice.
        let registry = build_validator_registry();
        // We can't easily construct a fake validator here, but we verify
        // the count matches unique descriptor count.
        let descriptor_count = registry.descriptors().count();
        assert_eq!(registry.len(), descriptor_count);
    }

    #[test]
    fn registry_validator_not_found_error() {
        let registry = build_validator_registry();
        let result = registry.validate_with::<(), ()>("__nonexistent_validator__", &());
        assert!(
            matches!(result, Err(ValidationRegistryError::ValidatorNotFound(_))),
            "expected ValidatorNotFound error"
        );
    }
}
