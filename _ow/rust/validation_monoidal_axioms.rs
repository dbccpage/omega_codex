// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__types__validation_monoidal_axioms.rs bytes=12420 sha256=905a72b86994cf9935da5d5962acbd3d386365870df70b032e2d606683f00f69
use serde::{Deserialize, Serialize};

use crate::obstruction_engine::contracts::base_contracts::witness::ValidationWitness;
use crate::obstruction_engine::contracts::types::contract_monoidal::{
    BraidedMonoidal, MonoidalCategory, SymmetricMonoidal,
};
use crate::obstruction_engine::contracts::validation::artifact::{
    ValidationArtifact, ValidationWitnessOrViolationSet,
};
use crate::obstruction_engine::contracts::validation::decision::ValidationDecision;
use crate::obstruction_engine::contracts::validation::validator::Validator;
use crate::obstruction_engine::contracts::validation::violation::ValidationViolation;

// ============================================================================
// ANALYSIS / PRECOMPUTATION
// ============================================================================

pub struct MonoidalLawEvaluation {
    pub compose_defined: bool,
    pub law_holds: bool,
}

pub fn evaluate_pentagon<M: MonoidalCategory>(
    category: &M,
    a: &M::Ob,
    b: &M::Ob,
    c: &M::Ob,
    d: &M::Ob,
) -> MonoidalLawEvaluation {
    let ab = category.tensor_ob(a, b);
    let cd = category.tensor_ob(c, d);
    let left = category.compose(
        &category.associator(&ab, c, d),
        &category.associator(a, b, &cd),
    );

    let bc = category.tensor_ob(b, c);
    let alpha_abc = category.associator(a, b, c);
    let id_d = category.identity(d);
    let first = category.tensor_mor(&alpha_abc, &id_d);
    let second = category.associator(a, &bc, d);
    let third = category.tensor_mor(&category.identity(a), &category.associator(b, c, d));
    let right = category
        .compose(&first, &second)
        .and_then(|mid| category.compose(&mid, &third));

    match (left, right) {
        (Some(l), Some(r)) => MonoidalLawEvaluation {
            compose_defined: true,
            law_holds: category.mor_eq(&l, &r),
        },
        _ => MonoidalLawEvaluation {
            compose_defined: false,
            law_holds: false,
        },
    }
}

pub fn evaluate_triangle<M: MonoidalCategory>(
    category: &M,
    a: &M::Ob,
    b: &M::Ob,
) -> MonoidalLawEvaluation {
    let left = category.compose(
        &category.associator(a, &category.unit(), b),
        &category.tensor_mor(&category.identity(a), &category.left_unitor(b)),
    );
    let right = category.tensor_mor(&category.right_unitor(a), &category.identity(b));

    match left {
        Some(value) => MonoidalLawEvaluation {
            compose_defined: true,
            law_holds: category.mor_eq(&value, &right),
        },
        None => MonoidalLawEvaluation {
            compose_defined: false,
            law_holds: false,
        },
    }
}

pub fn evaluate_hexagon_1<M: BraidedMonoidal>(
    category: &M,
    a: &M::Ob,
    b: &M::Ob,
    c: &M::Ob,
) -> MonoidalLawEvaluation {
    let left = category
        .compose(
            &category.associator(a, b, c),
            &category.braiding(a, &category.tensor_ob(b, c)),
        )
        .and_then(|mid| category.compose(&mid, &category.associator(b, c, a)));

    let right = category
        .compose(
            &category.tensor_mor(&category.braiding(a, b), &category.identity(c)),
            &category.associator(b, a, c),
        )
        .and_then(|mid| {
            category.compose(
                &mid,
                &category.tensor_mor(&category.identity(b), &category.braiding(a, c)),
            )
        });

    match (left, right) {
        (Some(l), Some(r)) => MonoidalLawEvaluation {
            compose_defined: true,
            law_holds: category.mor_eq(&l, &r),
        },
        _ => MonoidalLawEvaluation {
            compose_defined: false,
            law_holds: false,
        },
    }
}

pub fn evaluate_hexagon_2<M: BraidedMonoidal>(
    category: &M,
    a: &M::Ob,
    b: &M::Ob,
    c: &M::Ob,
) -> MonoidalLawEvaluation {
    let left = category.compose(
        &category.braiding(&category.tensor_ob(a, b), c),
        &category.associator(c, a, b),
    );

    let right = category
        .compose(
            &category.tensor_mor(&category.identity(a), &category.braiding(b, c)),
            &category.associator(a, c, b),
        )
        .and_then(|mid| {
            category.compose(
                &mid,
                &category.tensor_mor(&category.braiding(a, c), &category.identity(b)),
            )
        });

    match (left, right) {
        (Some(l), Some(r)) => MonoidalLawEvaluation {
            compose_defined: true,
            law_holds: category.mor_eq(&l, &r),
        },
        _ => MonoidalLawEvaluation {
            compose_defined: false,
            law_holds: false,
        },
    }
}

pub fn evaluate_symmetry<M: SymmetricMonoidal>(
    category: &M,
    a: &M::Ob,
    b: &M::Ob,
) -> MonoidalLawEvaluation {
    let composed = category.compose(&category.braiding(a, b), &category.braiding(b, a));
    let identity = category.identity(&category.tensor_ob(a, b));
    match composed {
        Some(value) => MonoidalLawEvaluation {
            compose_defined: true,
            law_holds: category.mor_eq(&value, &identity),
        },
        None => MonoidalLawEvaluation {
            compose_defined: false,
            law_holds: false,
        },
    }
}

// ============================================================================
// VALIDATION CONTRACTS
// ============================================================================

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MonoidalLawWitness {
    pub law_name: String,
    pub arity: usize,
}

impl ValidationWitness for MonoidalLawWitness {
    fn property(&self) -> &'static str {
        "monoidal_law_verification"
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum MonoidalLawViolation {
    CompositionUndefined,
    LawFailed,
}

impl ValidationViolation for MonoidalLawViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::CompositionUndefined => "COMPOSITION_UNDEFINED",
            Self::LawFailed => "LAW_FAILED",
        }
    }
}

pub struct MonoidalPentagonLawValidator;
pub struct MonoidalTriangleLawValidator;
pub struct BraidedHexagon1LawValidator;
pub struct BraidedHexagon2LawValidator;
pub struct SymmetricBraidingInvolutionValidator;

impl Validator<MonoidalLawEvaluation> for MonoidalPentagonLawValidator {
    type Witness = MonoidalLawWitness;
    type Violation = MonoidalLawViolation;
    const VALIDATOR_ID: &'static str = "V_MON_PENTAGON_001";
    const SUBJECT_TYPE: &'static str = "MonoidalLawEvaluation";
    const PROPERTY: &'static str = "monoidal_pentagon_law";

    fn validate(
        subject: &MonoidalLawEvaluation,
    ) -> ValidationArtifact<Self::Witness, Self::Violation> {
        validate_evaluation(
            subject,
            Self::VALIDATOR_ID,
            Self::SUBJECT_TYPE,
            Self::PROPERTY,
            4,
        )
    }
}

impl Validator<MonoidalLawEvaluation> for MonoidalTriangleLawValidator {
    type Witness = MonoidalLawWitness;
    type Violation = MonoidalLawViolation;
    const VALIDATOR_ID: &'static str = "V_MON_TRIANGLE_001";
    const SUBJECT_TYPE: &'static str = "MonoidalLawEvaluation";
    const PROPERTY: &'static str = "monoidal_triangle_law";

    fn validate(
        subject: &MonoidalLawEvaluation,
    ) -> ValidationArtifact<Self::Witness, Self::Violation> {
        validate_evaluation(
            subject,
            Self::VALIDATOR_ID,
            Self::SUBJECT_TYPE,
            Self::PROPERTY,
            2,
        )
    }
}

impl Validator<MonoidalLawEvaluation> for BraidedHexagon1LawValidator {
    type Witness = MonoidalLawWitness;
    type Violation = MonoidalLawViolation;
    const VALIDATOR_ID: &'static str = "V_MON_HEX1_001";
    const SUBJECT_TYPE: &'static str = "MonoidalLawEvaluation";
    const PROPERTY: &'static str = "braided_hexagon_1_law";

    fn validate(
        subject: &MonoidalLawEvaluation,
    ) -> ValidationArtifact<Self::Witness, Self::Violation> {
        validate_evaluation(
            subject,
            Self::VALIDATOR_ID,
            Self::SUBJECT_TYPE,
            Self::PROPERTY,
            3,
        )
    }
}

impl Validator<MonoidalLawEvaluation> for BraidedHexagon2LawValidator {
    type Witness = MonoidalLawWitness;
    type Violation = MonoidalLawViolation;
    const VALIDATOR_ID: &'static str = "V_MON_HEX2_001";
    const SUBJECT_TYPE: &'static str = "MonoidalLawEvaluation";
    const PROPERTY: &'static str = "braided_hexagon_2_law";

    fn validate(
        subject: &MonoidalLawEvaluation,
    ) -> ValidationArtifact<Self::Witness, Self::Violation> {
        validate_evaluation(
            subject,
            Self::VALIDATOR_ID,
            Self::SUBJECT_TYPE,
            Self::PROPERTY,
            3,
        )
    }
}

impl Validator<MonoidalLawEvaluation> for SymmetricBraidingInvolutionValidator {
    type Witness = MonoidalLawWitness;
    type Violation = MonoidalLawViolation;
    const VALIDATOR_ID: &'static str = "V_SYM_BRAID_001";
    const SUBJECT_TYPE: &'static str = "MonoidalLawEvaluation";
    const PROPERTY: &'static str = "symmetric_braiding_involution";

    fn validate(
        subject: &MonoidalLawEvaluation,
    ) -> ValidationArtifact<Self::Witness, Self::Violation> {
        validate_evaluation(
            subject,
            Self::VALIDATOR_ID,
            Self::SUBJECT_TYPE,
            Self::PROPERTY,
            2,
        )
    }
}

fn validate_evaluation(
    eval: &MonoidalLawEvaluation,
    validator_id: &'static str,
    subject_type: &'static str,
    property: &'static str,
    arity: usize,
) -> ValidationArtifact<MonoidalLawWitness, MonoidalLawViolation> {
    if !eval.compose_defined {
        return ValidationArtifact {
            validator_id,
            subject_type,
            property,
            decision: ValidationDecision::Invalid,
            payload: ValidationWitnessOrViolationSet::Violations(vec![
                MonoidalLawViolation::CompositionUndefined,
            ]),
        };
    }

    if !eval.law_holds {
        return ValidationArtifact {
            validator_id,
            subject_type,
            property,
            decision: ValidationDecision::Invalid,
            payload: ValidationWitnessOrViolationSet::Violations(vec![
                MonoidalLawViolation::LawFailed,
            ]),
        };
    }

    ValidationArtifact {
        validator_id,
        subject_type,
        property,
        decision: ValidationDecision::Valid,
        payload: ValidationWitnessOrViolationSet::Witness(MonoidalLawWitness {
            law_name: property.to_string(),
            arity,
        }),
    }
}

crate::submit_validator!(MonoidalPentagonLawValidator, MonoidalLawEvaluation);
crate::submit_validator!(MonoidalTriangleLawValidator, MonoidalLawEvaluation);
crate::submit_validator!(BraidedHexagon1LawValidator, MonoidalLawEvaluation);
crate::submit_validator!(BraidedHexagon2LawValidator, MonoidalLawEvaluation);
crate::submit_validator!(SymmetricBraidingInvolutionValidator, MonoidalLawEvaluation);

#[cfg(test)]
mod tests {
    use crate::obstruction_engine::contracts::validation::validator::Validator;

    fn assert_is_validator<V, S>()
    where
        V: Validator<S>,
    {
    }

    #[test]
    fn monoidal_axioms_validators_trait_checks() {
        use super::{
            BraidedHexagon1LawValidator, BraidedHexagon2LawValidator, MonoidalLawEvaluation,
            MonoidalPentagonLawValidator, MonoidalTriangleLawValidator,
            SymmetricBraidingInvolutionValidator,
        };

        assert_is_validator::<MonoidalPentagonLawValidator, MonoidalLawEvaluation>();
        assert_is_validator::<MonoidalTriangleLawValidator, MonoidalLawEvaluation>();
        assert_is_validator::<BraidedHexagon1LawValidator, MonoidalLawEvaluation>();
        assert_is_validator::<BraidedHexagon2LawValidator, MonoidalLawEvaluation>();
        assert_is_validator::<SymmetricBraidingInvolutionValidator, MonoidalLawEvaluation>();
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__types__validation_monoidal_axioms.rs
// --- begin source: omega_engine_v0.0.1__validation__types__validation_monoidal_axioms.rs bytes=12271 sha256=cd2a6a85d20c8a141d0d8b3204c3a5245fe7bf6b108d3a845a3f3529698a3b90
use serde::{Deserialize, Serialize};

use crate::contracts::base_contracts::witness::ValidationWitness;
use crate::contracts::types::contract_monoidal::{
    BraidedMonoidal, MonoidalCategory, SymmetricMonoidal,
};
use crate::contracts::validation::artifact::{ValidationArtifact, ValidationWitnessOrViolationSet};
use crate::contracts::validation::decision::ValidationDecision;
use crate::contracts::validation::validator::Validator;
use crate::contracts::validation::violation::ValidationViolation;

// ============================================================================
// ANALYSIS / PRECOMPUTATION
// ============================================================================

pub struct MonoidalLawEvaluation {
    pub compose_defined: bool,
    pub law_holds: bool,
}

pub fn evaluate_pentagon<M: MonoidalCategory>(
    category: &M,
    a: &M::Ob,
    b: &M::Ob,
    c: &M::Ob,
    d: &M::Ob,
) -> MonoidalLawEvaluation {
    let ab = category.tensor_ob(a, b);
    let cd = category.tensor_ob(c, d);
    let left = category.compose(
        &category.associator(&ab, c, d),
        &category.associator(a, b, &cd),
    );

    let bc = category.tensor_ob(b, c);
    let alpha_abc = category.associator(a, b, c);
    let id_d = category.identity(d);
    let first = category.tensor_mor(&alpha_abc, &id_d);
    let second = category.associator(a, &bc, d);
    let third = category.tensor_mor(&category.identity(a), &category.associator(b, c, d));
    let right = category
        .compose(&first, &second)
        .and_then(|mid| category.compose(&mid, &third));

    match (left, right) {
        (Some(l), Some(r)) => MonoidalLawEvaluation {
            compose_defined: true,
            law_holds: category.mor_eq(&l, &r),
        },
        _ => MonoidalLawEvaluation {
            compose_defined: false,
            law_holds: false,
        },
    }
}

pub fn evaluate_triangle<M: MonoidalCategory>(
    category: &M,
    a: &M::Ob,
    b: &M::Ob,
) -> MonoidalLawEvaluation {
    let left = category.compose(
        &category.associator(a, &category.unit(), b),
        &category.tensor_mor(&category.identity(a), &category.left_unitor(b)),
    );
    let right = category.tensor_mor(&category.right_unitor(a), &category.identity(b));

    match left {
        Some(value) => MonoidalLawEvaluation {
            compose_defined: true,
            law_holds: category.mor_eq(&value, &right),
        },
        None => MonoidalLawEvaluation {
            compose_defined: false,
            law_holds: false,
        },
    }
}

pub fn evaluate_hexagon_1<M: BraidedMonoidal>(
    category: &M,
    a: &M::Ob,
    b: &M::Ob,
    c: &M::Ob,
) -> MonoidalLawEvaluation {
    let left = category
        .compose(
            &category.associator(a, b, c),
            &category.braiding(a, &category.tensor_ob(b, c)),
        )
        .and_then(|mid| category.compose(&mid, &category.associator(b, c, a)));

    let right = category
        .compose(
            &category.tensor_mor(&category.braiding(a, b), &category.identity(c)),
            &category.associator(b, a, c),
        )
        .and_then(|mid| {
            category.compose(
                &mid,
                &category.tensor_mor(&category.identity(b), &category.braiding(a, c)),
            )
        });

    match (left, right) {
        (Some(l), Some(r)) => MonoidalLawEvaluation {
            compose_defined: true,
            law_holds: category.mor_eq(&l, &r),
        },
        _ => MonoidalLawEvaluation {
            compose_defined: false,
            law_holds: false,
        },
    }
}

pub fn evaluate_hexagon_2<M: BraidedMonoidal>(
    category: &M,
    a: &M::Ob,
    b: &M::Ob,
    c: &M::Ob,
) -> MonoidalLawEvaluation {
    let left = category.compose(
        &category.braiding(&category.tensor_ob(a, b), c),
        &category.associator(c, a, b),
    );

    let right = category
        .compose(
            &category.tensor_mor(&category.identity(a), &category.braiding(b, c)),
            &category.associator(a, c, b),
        )
        .and_then(|mid| {
            category.compose(
                &mid,
                &category.tensor_mor(&category.braiding(a, c), &category.identity(b)),
            )
        });

    match (left, right) {
        (Some(l), Some(r)) => MonoidalLawEvaluation {
            compose_defined: true,
            law_holds: category.mor_eq(&l, &r),
        },
        _ => MonoidalLawEvaluation {
            compose_defined: false,
            law_holds: false,
        },
    }
}

pub fn evaluate_symmetry<M: SymmetricMonoidal>(
    category: &M,
    a: &M::Ob,
    b: &M::Ob,
) -> MonoidalLawEvaluation {
    let composed = category.compose(&category.braiding(a, b), &category.braiding(b, a));
    let identity = category.identity(&category.tensor_ob(a, b));
    match composed {
        Some(value) => MonoidalLawEvaluation {
            compose_defined: true,
            law_holds: category.mor_eq(&value, &identity),
        },
        None => MonoidalLawEvaluation {
            compose_defined: false,
            law_holds: false,
        },
    }
}

// ============================================================================
// VALIDATION CONTRACTS
// ============================================================================

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MonoidalLawWitness {
    pub law_name: String,
    pub arity: usize,
}

impl ValidationWitness for MonoidalLawWitness {
    fn property(&self) -> &'static str {
        "monoidal_law_verification"
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum MonoidalLawViolation {
    CompositionUndefined,
    LawFailed,
}

impl ValidationViolation for MonoidalLawViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::CompositionUndefined => "COMPOSITION_UNDEFINED",
            Self::LawFailed => "LAW_FAILED",
        }
    }
}

pub struct MonoidalPentagonLawValidator;
pub struct MonoidalTriangleLawValidator;
pub struct BraidedHexagon1LawValidator;
pub struct BraidedHexagon2LawValidator;
pub struct SymmetricBraidingInvolutionValidator;

impl Validator<MonoidalLawEvaluation> for MonoidalPentagonLawValidator {
    type Witness = MonoidalLawWitness;
    type Violation = MonoidalLawViolation;
    const VALIDATOR_ID: &'static str = "V_MON_PENTAGON_001";
    const SUBJECT_TYPE: &'static str = "MonoidalLawEvaluation";
    const PROPERTY: &'static str = "monoidal_pentagon_law";

    fn validate(
        subject: &MonoidalLawEvaluation,
    ) -> ValidationArtifact<Self::Witness, Self::Violation> {
        validate_evaluation(
            subject,
            Self::VALIDATOR_ID,
            Self::SUBJECT_TYPE,
            Self::PROPERTY,
            4,
        )
    }
}

impl Validator<MonoidalLawEvaluation> for MonoidalTriangleLawValidator {
    type Witness = MonoidalLawWitness;
    type Violation = MonoidalLawViolation;
    const VALIDATOR_ID: &'static str = "V_MON_TRIANGLE_001";
    const SUBJECT_TYPE: &'static str = "MonoidalLawEvaluation";
    const PROPERTY: &'static str = "monoidal_triangle_law";

    fn validate(
        subject: &MonoidalLawEvaluation,
    ) -> ValidationArtifact<Self::Witness, Self::Violation> {
        validate_evaluation(
            subject,
            Self::VALIDATOR_ID,
            Self::SUBJECT_TYPE,
            Self::PROPERTY,
            2,
        )
    }
}

impl Validator<MonoidalLawEvaluation> for BraidedHexagon1LawValidator {
    type Witness = MonoidalLawWitness;
    type Violation = MonoidalLawViolation;
    const VALIDATOR_ID: &'static str = "V_MON_HEX1_001";
    const SUBJECT_TYPE: &'static str = "MonoidalLawEvaluation";
    const PROPERTY: &'static str = "braided_hexagon_1_law";

    fn validate(
        subject: &MonoidalLawEvaluation,
    ) -> ValidationArtifact<Self::Witness, Self::Violation> {
        validate_evaluation(
            subject,
            Self::VALIDATOR_ID,
            Self::SUBJECT_TYPE,
            Self::PROPERTY,
            3,
        )
    }
}

impl Validator<MonoidalLawEvaluation> for BraidedHexagon2LawValidator {
    type Witness = MonoidalLawWitness;
    type Violation = MonoidalLawViolation;
    const VALIDATOR_ID: &'static str = "V_MON_HEX2_001";
    const SUBJECT_TYPE: &'static str = "MonoidalLawEvaluation";
    const PROPERTY: &'static str = "braided_hexagon_2_law";

    fn validate(
        subject: &MonoidalLawEvaluation,
    ) -> ValidationArtifact<Self::Witness, Self::Violation> {
        validate_evaluation(
            subject,
            Self::VALIDATOR_ID,
            Self::SUBJECT_TYPE,
            Self::PROPERTY,
            3,
        )
    }
}

impl Validator<MonoidalLawEvaluation> for SymmetricBraidingInvolutionValidator {
    type Witness = MonoidalLawWitness;
    type Violation = MonoidalLawViolation;
    const VALIDATOR_ID: &'static str = "V_SYM_BRAID_001";
    const SUBJECT_TYPE: &'static str = "MonoidalLawEvaluation";
    const PROPERTY: &'static str = "symmetric_braiding_involution";

    fn validate(
        subject: &MonoidalLawEvaluation,
    ) -> ValidationArtifact<Self::Witness, Self::Violation> {
        validate_evaluation(
            subject,
            Self::VALIDATOR_ID,
            Self::SUBJECT_TYPE,
            Self::PROPERTY,
            2,
        )
    }
}

fn validate_evaluation(
    eval: &MonoidalLawEvaluation,
    validator_id: &'static str,
    subject_type: &'static str,
    property: &'static str,
    arity: usize,
) -> ValidationArtifact<MonoidalLawWitness, MonoidalLawViolation> {
    if !eval.compose_defined {
        return ValidationArtifact {
            validator_id,
            subject_type,
            property,
            decision: ValidationDecision::Invalid,
            payload: ValidationWitnessOrViolationSet::Violations(vec![
                MonoidalLawViolation::CompositionUndefined,
            ]),
        };
    }

    if !eval.law_holds {
        return ValidationArtifact {
            validator_id,
            subject_type,
            property,
            decision: ValidationDecision::Invalid,
            payload: ValidationWitnessOrViolationSet::Violations(vec![
                MonoidalLawViolation::LawFailed,
            ]),
        };
    }

    ValidationArtifact {
        validator_id,
        subject_type,
        property,
        decision: ValidationDecision::Valid,
        payload: ValidationWitnessOrViolationSet::Witness(MonoidalLawWitness {
            law_name: property.to_string(),
            arity,
        }),
    }
}

crate::submit_validator!(MonoidalPentagonLawValidator, MonoidalLawEvaluation);
crate::submit_validator!(MonoidalTriangleLawValidator, MonoidalLawEvaluation);
crate::submit_validator!(BraidedHexagon1LawValidator, MonoidalLawEvaluation);
crate::submit_validator!(BraidedHexagon2LawValidator, MonoidalLawEvaluation);
crate::submit_validator!(SymmetricBraidingInvolutionValidator, MonoidalLawEvaluation);

#[cfg(test)]
mod tests {
    use crate::contracts::validation::validator::Validator;

    fn assert_is_validator<V, S>()
    where
        V: Validator<S>,
    {
    }

    #[test]
    fn monoidal_axioms_validators_trait_checks() {
        use super::{
            BraidedHexagon1LawValidator, BraidedHexagon2LawValidator, MonoidalLawEvaluation,
            MonoidalPentagonLawValidator, MonoidalTriangleLawValidator,
            SymmetricBraidingInvolutionValidator,
        };

        assert_is_validator::<MonoidalPentagonLawValidator, MonoidalLawEvaluation>();
        assert_is_validator::<MonoidalTriangleLawValidator, MonoidalLawEvaluation>();
        assert_is_validator::<BraidedHexagon1LawValidator, MonoidalLawEvaluation>();
        assert_is_validator::<BraidedHexagon2LawValidator, MonoidalLawEvaluation>();
        assert_is_validator::<SymmetricBraidingInvolutionValidator, MonoidalLawEvaluation>();
    }
}
// --- end source: omega_engine_v0.0.1__validation__types__validation_monoidal_axioms.rs
