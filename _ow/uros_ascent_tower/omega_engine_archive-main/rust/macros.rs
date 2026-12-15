#[macro_export]
macro_rules! assert_contract_binding {
    ($ty:ty) => {{
        let result = $crate::obstruction_engine::contracts::base_contracts::binding::validate_contract_binding::<$ty>();
        if let Err(err) = result {
            panic!(
                "contract binding failed for {} (id={}): {}",
                stringify!($ty),
                <$ty as $crate::obstruction_engine::contracts::base_contracts::binding::HasContract>::CONTRACT_ID,
                err
            );
        }
    }};
}

/// Deprecated: identical to `assert_contract_binding!` now that the single
/// validator always checks types.
#[macro_export]
macro_rules! assert_contract_binding_with_types {
    ($ty:ty) => {{
        $crate::assert_contract_binding!($ty);
    }};
}

#[macro_export]
macro_rules! assert_lambda_witnesses {
    ($op:ty, $state:ty) => {{
        $crate::assert_contract_binding_with_types!($op);
        $crate::obstruction_engine::contracts::base_contracts::witness::assert_lambda_phi_non_increasing::<$op, $state>();
    }};
}

#[macro_export]
macro_rules! assert_reducer_witnesses {
    ($op:ty, $state:ty) => {{
        $crate::assert_contract_binding_with_types!($op);
        $crate::obstruction_engine::contracts::base_contracts::witness::assert_reducer_idempotent::<
            $op,
            $state,
        >();
    }};
}

#[macro_export]
macro_rules! define_lambda {
    (
        type = $ty:ident,
        contract_id = $id:expr,
        domain = $domain:ty,
        codomain = $codomain:ty,
        body = |$input:ident| $body:expr
    ) => {
        #[derive(Debug, Clone, Copy, Default)]
        pub struct $ty;

        impl $crate::obstruction_engine::contracts::base_contracts::sealed::Sealed for $ty {}
        impl $crate::obstruction_engine::contracts::base_contracts::kinds::LambdaKind for $ty {}

        impl $crate::obstruction_engine::contracts::base_contracts::binding::HasContract for $ty {
            const CONTRACT_ID: &'static str = $id;
        }

        impl $crate::obstruction_engine::contracts::base_contracts::binding::DeclaresKind for $ty {
            const KIND: $crate::obstruction_engine::contracts::base_contracts::schema::Kind =
                $crate::obstruction_engine::contracts::base_contracts::schema::Kind::Lambda;
        }

        impl $crate::obstruction_engine::contracts::base_contracts::binding::DeclaresLaws for $ty {
            const PHI_LAW: Option<
                $crate::obstruction_engine::contracts::base_contracts::schema::PhiLawDecl
            > = Some($crate::obstruction_engine::contracts::base_contracts::schema::PhiLawDecl::NonIncreasing);

            const STRUCTURE_LAW: Option<
                $crate::obstruction_engine::contracts::base_contracts::schema::StructureLawDecl
            > = Some($crate::obstruction_engine::contracts::base_contracts::schema::StructureLawDecl::Preserving);

            const EFFECT_LAW: Option<
                $crate::obstruction_engine::contracts::base_contracts::schema::EffectLawDecl
            > = Some($crate::obstruction_engine::contracts::base_contracts::schema::EffectLawDecl::Pure);
        }

        impl $crate::obstruction_engine::contracts::base_contracts::binding::DeclaresTypes for $ty {
            const DOMAIN_TYPE: Option<&'static str> = Some(stringify!($domain));
            const CODOMAIN_TYPE: Option<&'static str> = Some(stringify!($codomain));
            const SUBJECT_TYPE: Option<&'static str> = None;
            const RUNTIME_STATE_TYPE: Option<&'static str> = None;
        }

        impl $crate::obstruction_engine::contracts::traits::operator::OperatorIdentity for $ty {
            fn name(&self) -> &'static str {
                $id
            }
        }

        impl $crate::obstruction_engine::contracts::traits::operator::LambdaOp<$domain, $codomain> for $ty {
            fn apply(&self, $input: &$domain) -> Option<$codomain> {
                Some($body)
            }
        }

        #[cfg(test)]
        mod __contract_test {
            use super::*;

            #[test]
            fn contract_binding_is_valid() {
                $crate::assert_contract_binding_with_types!($ty);
            }

            // NOTE: Phi witness is restricted to endomorphic lambdas (S → S).
            // For heterogeneous lambdas (S → T), add a domain-specific witness.
            #[test]
            fn lambda_phi_witness_holds() {
                $crate::obstruction_engine::contracts::base_contracts::witness::assert_lambda_phi_non_increasing::<$ty, $domain>();
            }
        }
    };
}

#[macro_export]
macro_rules! define_reducer {
    (
        type = $ty:ident,
        contract_id = $id:expr,
        domain = $domain:ty,
        body = |$input:ident| $body:expr
    ) => {
        #[derive(Debug, Clone, Copy, Default)]
        pub struct $ty;

        impl $crate::obstruction_engine::contracts::base_contracts::sealed::Sealed for $ty {}
        impl $crate::obstruction_engine::contracts::base_contracts::kinds::ReducerKind for $ty {}

        impl $crate::obstruction_engine::contracts::base_contracts::binding::HasContract for $ty {
            const CONTRACT_ID: &'static str = $id;
        }

        impl $crate::obstruction_engine::contracts::base_contracts::binding::DeclaresKind for $ty {
            const KIND: $crate::obstruction_engine::contracts::base_contracts::schema::Kind =
                $crate::obstruction_engine::contracts::base_contracts::schema::Kind::Reducer;
        }

        impl $crate::obstruction_engine::contracts::base_contracts::binding::DeclaresLaws for $ty {
            const PHI_LAW: Option<
                $crate::obstruction_engine::contracts::base_contracts::schema::PhiLawDecl
            > = Some($crate::obstruction_engine::contracts::base_contracts::schema::PhiLawDecl::Reducing);

            const STRUCTURE_LAW: Option<
                $crate::obstruction_engine::contracts::base_contracts::schema::StructureLawDecl
            > = Some($crate::obstruction_engine::contracts::base_contracts::schema::StructureLawDecl::Reductive);

            const EFFECT_LAW: Option<
                $crate::obstruction_engine::contracts::base_contracts::schema::EffectLawDecl
            > = Some($crate::obstruction_engine::contracts::base_contracts::schema::EffectLawDecl::Pure);
        }

        // Reducer is S → S: codomain is always the domain.
        impl $crate::obstruction_engine::contracts::base_contracts::binding::DeclaresTypes for $ty {
            const DOMAIN_TYPE: Option<&'static str> = Some(stringify!($domain));
            const CODOMAIN_TYPE: Option<&'static str> = Some(stringify!($domain));
            const SUBJECT_TYPE: Option<&'static str> = None;
            const RUNTIME_STATE_TYPE: Option<&'static str> = None;
        }

        impl $crate::obstruction_engine::contracts::traits::operator::OperatorIdentity for $ty {
            fn name(&self) -> &'static str {
                $id
            }
        }

        impl $crate::obstruction_engine::contracts::traits::operator::ReducerOp<$domain> for $ty {
            fn apply(&self, $input: &$domain) -> Option<$domain> {
                Some($body)
            }
        }

        #[cfg(test)]
        mod __contract_test {
            use super::*;

            #[test]
            fn contract_binding_is_valid() {
                $crate::assert_contract_binding_with_types!($ty);
            }

            #[test]
            fn reducer_idempotence_witness_holds() {
                $crate::obstruction_engine::contracts::base_contracts::witness::assert_reducer_idempotent::<$ty, $domain>();
            }
        }
    };
}

#[macro_export]
macro_rules! define_transform {
    (
        type = $ty:ident,
        contract_id = $id:expr,
        domain = $domain:ty,
        body = |$input:ident| $body:expr
    ) => {
        #[derive(Debug, Clone, Copy, Default)]
        pub struct $ty;

        impl $crate::obstruction_engine::contracts::base_contracts::sealed::Sealed for $ty {}
        impl $crate::obstruction_engine::contracts::base_contracts::kinds::TransformKind for $ty {}

        impl $crate::obstruction_engine::contracts::base_contracts::binding::HasContract for $ty {
            const CONTRACT_ID: &'static str = $id;
        }

        impl $crate::obstruction_engine::contracts::base_contracts::binding::DeclaresKind for $ty {
            const KIND: $crate::obstruction_engine::contracts::base_contracts::schema::Kind =
                $crate::obstruction_engine::contracts::base_contracts::schema::Kind::Transform;
        }

        impl $crate::obstruction_engine::contracts::base_contracts::binding::DeclaresLaws for $ty {
            const PHI_LAW: Option<
                $crate::obstruction_engine::contracts::base_contracts::schema::PhiLawDecl
            > = Some($crate::obstruction_engine::contracts::base_contracts::schema::PhiLawDecl::Unrestricted);

            const STRUCTURE_LAW: Option<
                $crate::obstruction_engine::contracts::base_contracts::schema::StructureLawDecl
            > = Some($crate::obstruction_engine::contracts::base_contracts::schema::StructureLawDecl::Transforming);

            const EFFECT_LAW: Option<
                $crate::obstruction_engine::contracts::base_contracts::schema::EffectLawDecl
            > = Some($crate::obstruction_engine::contracts::base_contracts::schema::EffectLawDecl::Pure);
        }

        impl $crate::obstruction_engine::contracts::base_contracts::binding::DeclaresTypes for $ty {
            const DOMAIN_TYPE: Option<&'static str> = Some(stringify!($domain));
            const CODOMAIN_TYPE: Option<&'static str> = Some(stringify!($domain));
            const SUBJECT_TYPE: Option<&'static str> = None;
            const RUNTIME_STATE_TYPE: Option<&'static str> = None;
        }

        impl $crate::obstruction_engine::contracts::traits::operator::OperatorIdentity for $ty {
            fn name(&self) -> &'static str {
                $id
            }
        }

        impl $crate::obstruction_engine::contracts::traits::operator::TransformOp<$domain> for $ty {
            fn apply(&self, $input: &$domain) -> Option<$domain> {
                Some($body)
            }
        }

        #[cfg(test)]
        mod __contract_test {
            use super::*;

            #[test]
            fn contract_binding_is_valid() {
                $crate::assert_contract_binding_with_types!($ty);
            }

            #[test]
            fn transform_determinism_witness_holds() {
                $crate::obstruction_engine::contracts::base_contracts::witness::assert_transform_deterministic::<$ty, $domain>();
            }
        }
    };
}

#[macro_export]
macro_rules! define_meta {
    (
        type = $ty:ident,
        contract_id = $id:expr,
        subject = $subject:ty,
        output = $output:ty,
        evaluate = |$self:ident, $input:ident| $body:expr
    ) => {
        #[derive(Debug, Clone, Copy, Default)]
        pub struct $ty;

        impl $crate::obstruction_engine::contracts::base_contracts::sealed::Sealed for $ty {}
        impl $crate::obstruction_engine::contracts::base_contracts::kinds::MetaKind for $ty {}

        impl $crate::obstruction_engine::contracts::base_contracts::binding::HasContract for $ty {
            const CONTRACT_ID: &'static str = $id;
        }

        impl $crate::obstruction_engine::contracts::base_contracts::binding::DeclaresKind for $ty {
            const KIND: $crate::obstruction_engine::contracts::base_contracts::schema::Kind =
                $crate::obstruction_engine::contracts::base_contracts::schema::Kind::MetaRule;
        }

        impl $crate::obstruction_engine::contracts::base_contracts::binding::DeclaresLaws for $ty {
            const PHI_LAW: Option<
                $crate::obstruction_engine::contracts::base_contracts::schema::PhiLawDecl,
            > = None;

            const STRUCTURE_LAW: Option<
                $crate::obstruction_engine::contracts::base_contracts::schema::StructureLawDecl,
            > = None;

            const EFFECT_LAW: Option<
                $crate::obstruction_engine::contracts::base_contracts::schema::EffectLawDecl,
            > = Some(
                $crate::obstruction_engine::contracts::base_contracts::schema::EffectLawDecl::ReadOnly,
            );
        }

        impl $crate::obstruction_engine::contracts::base_contracts::binding::DeclaresTypes for $ty {
            const DOMAIN_TYPE: Option<&'static str> = None;
            const CODOMAIN_TYPE: Option<&'static str> = None;
            const SUBJECT_TYPE: Option<&'static str> = Some(stringify!($subject));
            const RUNTIME_STATE_TYPE: Option<&'static str> = None;
        }

        impl $crate::obstruction_engine::contracts::traits::analysis::MetaRule<$subject> for $ty {
            type Output = $output;
            type Error = $crate::obstruction_engine::types::failure_operator::OperatorFailure;

            fn evaluate(&self, $input: &$subject) -> Result<Self::Output, Self::Error> {
                let $self = self;
                Ok($body)
            }
        }

        #[cfg(test)]
        mod __contract_test {
            use super::*;

            #[test]
            fn contract_binding_is_valid() {
                $crate::assert_contract_binding_with_types!($ty);
            }
        }
    };
}

#[macro_export]
macro_rules! define_engine {
    (
        type = $ty:ident,
        contract_id = $id:expr,
        state = $state:ty,
        runtime_state = $runtime:ty,
        trace = $trace:ty,
        step = |$self:ident, $input:ident| $body:expr
    ) => {
        pub struct $ty;

        impl $crate::obstruction_engine::contracts::base_contracts::sealed::Sealed for $ty {}
        impl $crate::obstruction_engine::contracts::base_contracts::kinds::EngineKind for $ty {}

        impl $crate::obstruction_engine::contracts::base_contracts::binding::HasContract for $ty {
            const CONTRACT_ID: &'static str = $id;
        }

        impl $crate::obstruction_engine::contracts::base_contracts::binding::DeclaresKind for $ty {
            const KIND: $crate::obstruction_engine::contracts::base_contracts::schema::Kind =
                $crate::obstruction_engine::contracts::base_contracts::schema::Kind::Engine;
        }

        impl $crate::obstruction_engine::contracts::base_contracts::binding::DeclaresLaws for $ty {
            const PHI_LAW: Option<
                $crate::obstruction_engine::contracts::base_contracts::schema::PhiLawDecl,
            > = None;
            const STRUCTURE_LAW: Option<
                $crate::obstruction_engine::contracts::base_contracts::schema::StructureLawDecl,
            > = None;
            const EFFECT_LAW: Option<
                $crate::obstruction_engine::contracts::base_contracts::schema::EffectLawDecl,
            > = Some(
                $crate::obstruction_engine::contracts::base_contracts::schema::EffectLawDecl::Stateful,
            );
        }

        impl $crate::obstruction_engine::contracts::base_contracts::binding::DeclaresTypes for $ty {
            const DOMAIN_TYPE: Option<&'static str> = Some(stringify!($state));
            const CODOMAIN_TYPE: Option<&'static str> = Some(stringify!($state));
            const SUBJECT_TYPE: Option<&'static str> = None;
            const RUNTIME_STATE_TYPE: Option<&'static str> = Some(stringify!($runtime));
        }

        impl $crate::obstruction_engine::contracts::traits::execution::Engine<$state> for $ty {
            type RuntimeState = $runtime;
            type Output = $state;
            type Trace = $trace;
            type Error = $crate::obstruction_engine::types::failure_operator::OperatorFailure;

            fn step(
                &mut self,
                $input: $state,
            ) -> Result<(Self::RuntimeState, Self::Output, Self::Trace), Self::Error> {
                let $self = self;
                Ok($body)
            }
        }

        #[cfg(test)]
        mod __contract_test {
            use super::*;

            #[test]
            fn contract_binding_is_valid() {
                $crate::assert_contract_binding_with_types!($ty);
                let _ = {
                    fn assert_trace<
                        T: $crate::obstruction_engine::contracts::base_contracts::trace::TraceArtifact,
                    >() {
                    }
                    assert_trace::<$trace>();
                };
            }
        }
    };
}

#[macro_export]
macro_rules! define_pipeline {
    (
        type = $ty:ident,
        contract_id = $id:expr,
        state = $state:ty,
        pipeline_state = $pipeline_state:ty,
        trace = $trace:ty,
        run = |$self:ident, $input:ident| $body:expr
    ) => {
        pub struct $ty;

        impl $crate::obstruction_engine::contracts::base_contracts::sealed::Sealed for $ty {}
        impl $crate::obstruction_engine::contracts::base_contracts::kinds::PipelineKind for $ty {}

        impl $crate::obstruction_engine::contracts::base_contracts::binding::HasContract for $ty {
            const CONTRACT_ID: &'static str = $id;
        }

        impl $crate::obstruction_engine::contracts::base_contracts::binding::DeclaresKind for $ty {
            const KIND: $crate::obstruction_engine::contracts::base_contracts::schema::Kind =
                $crate::obstruction_engine::contracts::base_contracts::schema::Kind::Pipeline;
        }

        impl $crate::obstruction_engine::contracts::base_contracts::binding::DeclaresLaws for $ty {
            const PHI_LAW: Option<
                $crate::obstruction_engine::contracts::base_contracts::schema::PhiLawDecl,
            > = None;
            const STRUCTURE_LAW: Option<
                $crate::obstruction_engine::contracts::base_contracts::schema::StructureLawDecl,
            > = None;
            const EFFECT_LAW: Option<
                $crate::obstruction_engine::contracts::base_contracts::schema::EffectLawDecl,
            > = Some(
                $crate::obstruction_engine::contracts::base_contracts::schema::EffectLawDecl::Stateful,
            );
        }

        impl $crate::obstruction_engine::contracts::base_contracts::binding::DeclaresTypes for $ty {
            const DOMAIN_TYPE: Option<&'static str> = Some(stringify!($state));
            const CODOMAIN_TYPE: Option<&'static str> = Some(stringify!($state));
            const SUBJECT_TYPE: Option<&'static str> = None;
            const RUNTIME_STATE_TYPE: Option<&'static str> = Some(stringify!($pipeline_state));
        }

        impl $crate::obstruction_engine::contracts::traits::execution::Pipeline<$state> for $ty {
            type PipelineState = $pipeline_state;
            type Output = $state;
            type Trace = $trace;
            type Error = $crate::obstruction_engine::types::failure_operator::OperatorFailure;

            fn run(
                &mut self,
                $input: $state,
            ) -> Result<(Self::PipelineState, Self::Output, Self::Trace), Self::Error> {
                let $self = self;
                Ok($body)
            }
        }

        #[cfg(test)]
        mod __contract_test {
            use super::*;

            #[test]
            fn contract_binding_is_valid() {
                $crate::assert_contract_binding_with_types!($ty);
                let _ = {
                    fn assert_trace<
                        T: $crate::obstruction_engine::contracts::base_contracts::trace::TraceArtifact,
                    >() {
                    }
                    assert_trace::<$trace>();
                };
            }
        }
    };
}

#[macro_export]
macro_rules! define_runtime {
    (
        type = $ty:ident,
        contract_id = $id:expr,
        input = $input:ty,
        runtime_state = $runtime:ty,
        output = $output:ty,
        trace = $trace:ty,
        start = |$self:ident, $arg:ident| $body:expr
    ) => {
        pub struct $ty;

        impl $crate::obstruction_engine::contracts::base_contracts::sealed::Sealed for $ty {}
        impl $crate::obstruction_engine::contracts::base_contracts::kinds::RuntimeKind for $ty {}

        impl $crate::obstruction_engine::contracts::base_contracts::binding::HasContract for $ty {
            const CONTRACT_ID: &'static str = $id;
        }

        impl $crate::obstruction_engine::contracts::base_contracts::binding::DeclaresKind for $ty {
            const KIND: $crate::obstruction_engine::contracts::base_contracts::schema::Kind =
                $crate::obstruction_engine::contracts::base_contracts::schema::Kind::Runtime;
        }

        impl $crate::obstruction_engine::contracts::base_contracts::binding::DeclaresLaws for $ty {
            const PHI_LAW: Option<
                $crate::obstruction_engine::contracts::base_contracts::schema::PhiLawDecl,
            > = None;
            const STRUCTURE_LAW: Option<
                $crate::obstruction_engine::contracts::base_contracts::schema::StructureLawDecl,
            > = None;
            const EFFECT_LAW: Option<
                $crate::obstruction_engine::contracts::base_contracts::schema::EffectLawDecl,
            > = Some(
                $crate::obstruction_engine::contracts::base_contracts::schema::EffectLawDecl::Stateful,
            );
        }

        impl $crate::obstruction_engine::contracts::base_contracts::binding::DeclaresTypes for $ty {
            const DOMAIN_TYPE: Option<&'static str> = None;
            const CODOMAIN_TYPE: Option<&'static str> = None;
            const SUBJECT_TYPE: Option<&'static str> = None;
            const RUNTIME_STATE_TYPE: Option<&'static str> = Some(stringify!($runtime));
        }

        impl $crate::obstruction_engine::contracts::traits::execution::Runtime for $ty {
            type Input = $input;
            type RuntimeState = $runtime;
            type Output = $output;
            type Trace = $trace;
            type Error = $crate::obstruction_engine::types::failure_operator::OperatorFailure;

            fn start(
                &mut self,
                $arg: Self::Input,
            ) -> Result<(Self::RuntimeState, Self::Output, Self::Trace), Self::Error> {
                let $self = self;
                Ok($body)
            }
        }

        #[cfg(test)]
        mod __contract_test {
            use super::*;

            #[test]
            fn contract_binding_is_valid() {
                $crate::assert_contract_binding_with_types!($ty);
                let _ = {
                    fn assert_trace<
                        T: $crate::obstruction_engine::contracts::base_contracts::trace::TraceArtifact,
                    >() {
                    }
                    assert_trace::<$trace>();
                };
            }
        }
    };
}

#[macro_export]
macro_rules! define_analysis_unit {
    (
        type = $ty:ident,
        contract_id = $id:expr,
        subject = $subject:ty,
        output = $output:ty,
        analyze = |$self:ident, $input:ident| $body:expr
    ) => {
        #[derive(Debug, Clone, Copy, Default)]
        pub struct $ty;

        impl $crate::obstruction_engine::contracts::base_contracts::sealed::Sealed for $ty {}
        impl $crate::obstruction_engine::contracts::base_contracts::kinds::AnalysisUnitKind for $ty {}

        impl $crate::obstruction_engine::contracts::base_contracts::binding::HasContract for $ty {
            const CONTRACT_ID: &'static str = $id;
        }

        impl $crate::obstruction_engine::contracts::base_contracts::binding::DeclaresKind for $ty {
            const KIND: $crate::obstruction_engine::contracts::base_contracts::schema::Kind =
                $crate::obstruction_engine::contracts::base_contracts::schema::Kind::AnalysisUnit;
        }

        impl $crate::obstruction_engine::contracts::base_contracts::binding::DeclaresLaws for $ty {
            const PHI_LAW: Option<
                $crate::obstruction_engine::contracts::base_contracts::schema::PhiLawDecl,
            > = None;

            const STRUCTURE_LAW: Option<
                $crate::obstruction_engine::contracts::base_contracts::schema::StructureLawDecl,
            > = None;

            const EFFECT_LAW: Option<
                $crate::obstruction_engine::contracts::base_contracts::schema::EffectLawDecl,
            > = Some(
                $crate::obstruction_engine::contracts::base_contracts::schema::EffectLawDecl::ReadOnly,
            );
        }

        impl $crate::obstruction_engine::contracts::base_contracts::binding::DeclaresTypes for $ty {
            const DOMAIN_TYPE: Option<&'static str> = None;
            const CODOMAIN_TYPE: Option<&'static str> = None;
            const SUBJECT_TYPE: Option<&'static str> = Some(stringify!($subject));
            const RUNTIME_STATE_TYPE: Option<&'static str> = None;
        }

        impl $crate::obstruction_engine::contracts::traits::analysis::AnalysisUnit<$subject> for $ty {
            type Output = $output;
            type Error = $crate::obstruction_engine::types::failure_operator::OperatorFailure;

            fn analyze(&self, $input: &$subject) -> Result<Self::Output, Self::Error> {
                let $self = self;
                Ok($body)
            }
        }

        // --- enforce output is AnalysisArtifact ---
        const _: () = {
            fn assert_analysis<
                T: $crate::obstruction_engine::contracts::base_contracts::trace::AnalysisArtifact,
            >() {
            }
            fn check() {
                assert_analysis::<$output>();
            }
        };

        #[cfg(test)]
        mod __contract_test {
            use super::*;

            #[test]
            fn contract_binding_is_valid() {
                $crate::assert_contract_binding_with_types!($ty);
            }
        }
    };
}

#[macro_export]
macro_rules! define_policy_unit {
    (
        type = $ty:ident,
        contract_id = $id:expr,
        subject = $subject:ty,
        output = $output:ty,
        decide = |$self:ident, $input:ident| $body:expr
    ) => {
        #[derive(Debug, Clone, Copy, Default)]
        pub struct $ty;

        impl $crate::obstruction_engine::contracts::base_contracts::sealed::Sealed for $ty {}
        impl $crate::obstruction_engine::contracts::base_contracts::kinds::PolicyArtifactKind for $ty {}

        impl $crate::obstruction_engine::contracts::base_contracts::binding::HasContract for $ty {
            const CONTRACT_ID: &'static str = $id;
        }

        impl $crate::obstruction_engine::contracts::base_contracts::binding::DeclaresKind for $ty {
            const KIND: $crate::obstruction_engine::contracts::base_contracts::schema::Kind =
                $crate::obstruction_engine::contracts::base_contracts::schema::Kind::PolicyArtifact;
        }

        impl $crate::obstruction_engine::contracts::base_contracts::binding::DeclaresLaws for $ty {
            const PHI_LAW: Option<
                $crate::obstruction_engine::contracts::base_contracts::schema::PhiLawDecl
            > = None;
            const STRUCTURE_LAW: Option<
                $crate::obstruction_engine::contracts::base_contracts::schema::StructureLawDecl
            > = None;

            const EFFECT_LAW: Option<
                $crate::obstruction_engine::contracts::base_contracts::schema::EffectLawDecl
            > = Some(
                $crate::obstruction_engine::contracts::base_contracts::schema::EffectLawDecl::ReadOnly
            );
        }

        impl $crate::obstruction_engine::contracts::base_contracts::binding::DeclaresTypes for $ty {
            const DOMAIN_TYPE: Option<&'static str> = None;
            const CODOMAIN_TYPE: Option<&'static str> = None;
            const SUBJECT_TYPE: Option<&'static str> = Some(stringify!($subject));
            const RUNTIME_STATE_TYPE: Option<&'static str> = None;
        }

        impl $crate::obstruction_engine::contracts::traits::analysis::PolicyUnit<$subject> for $ty {
            type Output = $output;
            type Error = $crate::obstruction_engine::types::failure_operator::OperatorFailure;

            fn decide(
                &self,
                $input: &$subject,
            ) -> Result<Self::Output, Self::Error> {
                let $self = self;
                Ok($body)
            }
        }

        // --- enforce output is DecisionArtifact ---
        const _: () = {
            fn assert_decision<T: $crate::obstruction_engine::contracts::base_contracts::trace::DecisionArtifact>() {}
            fn check() {
                assert_decision::<$output>();
            }
        };

        #[cfg(test)]
        mod __contract_test {
            use super::*;

            #[test]
            fn contract_binding_is_valid() {
                $crate::assert_contract_binding_with_types!($ty);
            }
        }
    };
}

#[macro_export]
macro_rules! define_action_executor {
    (
        type = $ty:ident,
        contract_id = $id:expr,
        subject = $subject:ty,
        output = $output:ty,
        execute = |$self:ident, $decision:ident| $body:expr
    ) => {
        #[derive(Debug, Clone, Copy, Default)]
        pub struct $ty;

        impl $crate::obstruction_engine::contracts::base_contracts::sealed::Sealed for $ty {}
        impl $crate::obstruction_engine::contracts::base_contracts::kinds::ActionExecutorKind for $ty {}

        impl $crate::obstruction_engine::contracts::base_contracts::binding::HasContract for $ty {
            const CONTRACT_ID: &'static str = $id;
        }

        impl $crate::obstruction_engine::contracts::base_contracts::binding::DeclaresKind for $ty {
            const KIND: $crate::obstruction_engine::contracts::base_contracts::schema::Kind =
                $crate::obstruction_engine::contracts::base_contracts::schema::Kind::ActionExecutor;
        }

        impl $crate::obstruction_engine::contracts::base_contracts::binding::DeclaresLaws for $ty {
            const PHI_LAW: Option<
                $crate::obstruction_engine::contracts::base_contracts::schema::PhiLawDecl
            > = None;
            const STRUCTURE_LAW: Option<
                $crate::obstruction_engine::contracts::base_contracts::schema::StructureLawDecl
            > = None;
            const EFFECT_LAW: Option<
                $crate::obstruction_engine::contracts::base_contracts::schema::EffectLawDecl
            > = Some(
                $crate::obstruction_engine::contracts::base_contracts::schema::EffectLawDecl::Stateful
            );
        }

        impl $crate::obstruction_engine::contracts::base_contracts::binding::DeclaresTypes for $ty {
            const DOMAIN_TYPE: Option<&'static str> = None;
            const CODOMAIN_TYPE: Option<&'static str> = None;
            const SUBJECT_TYPE: Option<&'static str> = Some(stringify!($subject));
            const RUNTIME_STATE_TYPE: Option<&'static str> = None;
        }

        impl $crate::obstruction_engine::contracts::traits::analysis::ActionExecutor<$subject> for $ty {
            type Output = $output;
            type Error = $crate::obstruction_engine::types::failure_operator::OperatorFailure;

            fn execute(
                &mut self,
                $decision: &$subject,
            ) -> Result<Self::Output, Self::Error> {
                let $self = self;
                Ok($body)
            }
        }

        const _: () = {
            fn assert_result<T: $crate::obstruction_engine::contracts::base_contracts::trace::ActionResultArtifact>() {}
            fn check() {
                assert_result::<$output>();
            }
        };

        #[cfg(test)]
        mod __contract_test {
            use super::*;

            #[test]
            fn contract_binding_is_valid() {
                $crate::assert_contract_binding_with_types!($ty);
            }
        }
    };
}
