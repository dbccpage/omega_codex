use crate::obstruction_engine::contracts::base_contracts::generated::get_contract_by_id;
use crate::obstruction_engine::contracts::base_contracts::schema::{
    ContractDescriptor, EffectLawDecl, Kind, PhiLawDecl, StructureLawDecl,
};

// ─── Declaration traits ──────────────────────────────────────

pub trait HasContract {
    const CONTRACT_ID: &'static str;
}

pub trait DeclaresKind {
    const KIND: Kind;
}

pub trait DeclaresLaws {
    const PHI_LAW: Option<PhiLawDecl>;
    const STRUCTURE_LAW: Option<StructureLawDecl>;
    const EFFECT_LAW: Option<EffectLawDecl>;
}

pub trait DeclaresTypes {
    const DOMAIN_TYPE: Option<&'static str>;
    const CODOMAIN_TYPE: Option<&'static str>;
    const SUBJECT_TYPE: Option<&'static str>;
    const RUNTIME_STATE_TYPE: Option<&'static str>;
}

/// Combined super-trait for call-sites that need the full declaration surface.
pub trait DeclaresContract: HasContract + DeclaresKind + DeclaresLaws + DeclaresTypes {}
impl<T: HasContract + DeclaresKind + DeclaresLaws + DeclaresTypes> DeclaresContract for T {}

// ─── Structured error ────────────────────────────────────────

#[derive(Debug)]
pub enum ContractBindingError {
    MissingDescriptor {
        contract_id: &'static str,
    },
    FieldMismatch {
        contract_id: &'static str,
        field: &'static str,
        rust: String,
        yaml: String,
    },
}

impl core::fmt::Display for ContractBindingError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::MissingDescriptor { contract_id } => {
                write!(f, "missing contract descriptor for id {}", contract_id)
            }
            Self::FieldMismatch {
                contract_id,
                field,
                rust,
                yaml,
            } => write!(
                f,
                "{} mismatch for {}: rust={}, yaml={}",
                field, contract_id, rust, yaml
            ),
        }
    }
}

// ─── Comparison helper (Red Team §3 fix) ─────────────────────

fn ensure_eq<T: core::fmt::Debug + PartialEq>(
    field: &'static str,
    contract_id: &'static str,
    rust_value: &T,
    yaml_value: &T,
) -> Result<(), ContractBindingError> {
    if rust_value != yaml_value {
        Err(ContractBindingError::FieldMismatch {
            contract_id,
            field,
            rust: format!("{:?}", rust_value),
            yaml: format!("{:?}", yaml_value),
        })
    } else {
        Ok(())
    }
}

// ─── Canonical validator (Red Team §1, §4 fix) ──────────────
//
// This is the SINGLE authoritative audit boundary.
// It always validates kind + laws + types.
// There is no "weaker" variant.

/// Full contract-binding audit.  
/// Validates kind, phi/structure/effect laws, and all four type declarations
/// against the generated YAML registry.
pub fn validate_contract_binding<T>() -> Result<&'static ContractDescriptor, ContractBindingError>
where
    T: DeclaresContract,
{
    let contract_id = T::CONTRACT_ID;

    let descriptor = get_contract_by_id(contract_id)
        .ok_or(ContractBindingError::MissingDescriptor { contract_id })?;

    // ── kind ──
    ensure_eq("kind", contract_id, &T::KIND, &descriptor.kind)?;

    // ── laws ──
    let yaml_laws = descriptor.laws.as_ref();
    let yaml_phi = yaml_laws.and_then(|l| l.phi.clone());
    let yaml_structure = yaml_laws.and_then(|l| l.structure.clone());
    let yaml_effect = yaml_laws.and_then(|l| l.effect.clone());

    ensure_eq("phi_law", contract_id, &T::PHI_LAW, &yaml_phi)?;
    ensure_eq(
        "structure_law",
        contract_id,
        &T::STRUCTURE_LAW,
        &yaml_structure,
    )?;
    ensure_eq("effect_law", contract_id, &T::EFFECT_LAW, &yaml_effect)?;

    // ── types ──
    ensure_eq(
        "domain_type",
        contract_id,
        &T::DOMAIN_TYPE,
        &descriptor.domain_type.as_deref(),
    )?;
    ensure_eq(
        "codomain_type",
        contract_id,
        &T::CODOMAIN_TYPE,
        &descriptor.codomain_type.as_deref(),
    )?;
    ensure_eq(
        "subject_type",
        contract_id,
        &T::SUBJECT_TYPE,
        &descriptor.subject_type.as_deref(),
    )?;
    ensure_eq(
        "runtime_state_type",
        contract_id,
        &T::RUNTIME_STATE_TYPE,
        &descriptor.runtime_state_type.as_deref(),
    )?;

    Ok(descriptor)
}

/// Deprecated alias — forwards to the full validator.
/// Exists only for backward compatibility with macros that were written
/// against the old two-function API.
#[deprecated(note = "use validate_contract_binding (now always validates types)")]
pub fn validate_contract_binding_with_types<T>(
) -> Result<&'static ContractDescriptor, ContractBindingError>
where
    T: DeclaresContract,
{
    validate_contract_binding::<T>()
}

// ─── Compile-time shape gates (Red Team §2 fix) ─────────────
//
// Renamed from `assert_*` to `require_*` to make it explicit
// that these are **compile-time trait-bound gates**, not runtime
// assertions.  The old names are kept as deprecated aliases.

/// Compile-time gate: `T` must be a valid Lambda mapping `S → U`.
pub fn require_lambda_shape<T, S, U>()
where
    T: crate::obstruction_engine::contracts::base_contracts::kinds::LambdaKind
        + DeclaresContract
        + crate::obstruction_engine::contracts::traits::operator::LambdaOp<S, U>,
    S: crate::obstruction_engine::contracts::base_contracts::kinds::BaseType,
    U: crate::obstruction_engine::contracts::base_contracts::kinds::BaseType,
{
}

/// Compile-time gate: `T` must be a valid Transform on `S → S`.
pub fn require_transform_shape<T, S>()
where
    T: crate::obstruction_engine::contracts::base_contracts::kinds::TransformKind
        + DeclaresContract
        + crate::obstruction_engine::contracts::traits::operator::TransformOp<S>,
    S: crate::obstruction_engine::contracts::base_contracts::kinds::BaseType,
{
}

/// Compile-time gate: `T` must be a valid Reducer on `S → S` (idempotent).
pub fn require_reducer_shape<T, S>()
where
    T: crate::obstruction_engine::contracts::base_contracts::kinds::ReducerKind
        + DeclaresContract
        + crate::obstruction_engine::contracts::traits::operator::ReducerOp<S>,
    S: crate::obstruction_engine::contracts::base_contracts::kinds::BaseType,
{
}

/// Compile-time gate: `T` must be a valid Meta observing `Subject`.
pub fn require_meta_shape<T, Subject, Output>()
where
    T: crate::obstruction_engine::contracts::base_contracts::kinds::MetaKind
        + DeclaresContract
        + crate::obstruction_engine::contracts::traits::analysis::MetaRule<Subject, Output = Output>,
{
}

// ─── Deprecated aliases ──────────────────────────────────────

#[deprecated(note = "renamed to require_lambda_shape")]
pub fn assert_lambda_shape<T, S, U>()
where
    T: crate::obstruction_engine::contracts::base_contracts::kinds::LambdaKind
        + DeclaresContract
        + crate::obstruction_engine::contracts::traits::operator::LambdaOp<S, U>,
    S: crate::obstruction_engine::contracts::base_contracts::kinds::BaseType,
    U: crate::obstruction_engine::contracts::base_contracts::kinds::BaseType,
{
    require_lambda_shape::<T, S, U>();
}

#[deprecated(note = "renamed to require_transform_shape")]
pub fn assert_transform_shape<T, S>()
where
    T: crate::obstruction_engine::contracts::base_contracts::kinds::TransformKind
        + DeclaresContract
        + crate::obstruction_engine::contracts::traits::operator::TransformOp<S>,
    S: crate::obstruction_engine::contracts::base_contracts::kinds::BaseType,
{
    require_transform_shape::<T, S>();
}

#[deprecated(note = "renamed to require_reducer_shape")]
pub fn assert_reducer_shape<T, S>()
where
    T: crate::obstruction_engine::contracts::base_contracts::kinds::ReducerKind
        + DeclaresContract
        + crate::obstruction_engine::contracts::traits::operator::ReducerOp<S>,
    S: crate::obstruction_engine::contracts::base_contracts::kinds::BaseType,
{
    require_reducer_shape::<T, S>();
}
