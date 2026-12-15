use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum Kind {
    BaseType,
    Lambda,
    Reducer,
    Transform,
    Adapter,
    AlgebraLaw,
    ValidationUnit,
    AnalysisUnit,
    MetaRule,
    Engine,
    Pipeline,
    Runtime,
    TraceArtifact,
    PolicyArtifact,
    ActionExecutor,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum PhiLawDecl {
    NonIncreasing,
    Reducing,
    Unrestricted,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum StructureLawDecl {
    Preserving,
    Reductive,
    Transforming,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum EffectLawDecl {
    Pure,
    ReadOnly,
    Stateful,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct LawBlock {
    pub phi: Option<PhiLawDecl>,
    pub structure: Option<StructureLawDecl>,
    pub effect: Option<EffectLawDecl>,
}

#[derive(Debug, Clone, Serialize, Deserialize, Default)]
pub struct ConstraintBlock {
    pub total_over_domain: Option<bool>,
    pub deterministic: Option<bool>,
    pub search_forbidden: Option<bool>,
    pub hidden_state_forbidden: Option<bool>,
    pub iteration_forbidden: Option<bool>,
    pub mutation_forbidden: Option<bool>,
    pub read_only: Option<bool>,
    pub typed_output_required: Option<bool>,
    pub operator_execution_forbidden: Option<bool>,
    pub runtime_orchestration_forbidden: Option<bool>,
    pub immutable_after_emit: Option<bool>,
    pub policy_version_required: Option<bool>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ContractDescriptor {
    pub id: String,
    pub name: String,
    pub kind: Kind,

    pub domain_type: Option<String>,
    pub codomain_type: Option<String>,
    pub subject_type: Option<String>,
    pub runtime_state_type: Option<String>,

    pub governed_layer: Option<Kind>,
    pub decision_scope: Option<Vec<String>>,

    pub laws: Option<LawBlock>,

    /// Algebra-layer law declarations (string-based, distinct from operator LawBlock).
    #[serde(default)]
    pub algebra_laws: Option<Vec<String>>,

    /// Algebra-layer governed layer label (string-based, e.g. "1_Scalars").
    #[serde(default)]
    pub governed_algebra_layer: Option<String>,

    #[serde(default)]
    pub constraints: ConstraintBlock,
}

impl ContractDescriptor {
    pub fn validate(&self) -> Result<(), String> {
        self.validate_common()?;

        match self.kind {
            Kind::BaseType => self.validate_base_type(),
            Kind::Lambda => self.validate_lambda(),
            Kind::Reducer => self.validate_reducer(),
            Kind::Transform => self.validate_transform(),
            Kind::Adapter => self.validate_adapter(),
            Kind::ValidationUnit => self.validate_validation(),
            Kind::AnalysisUnit => self.validate_analysis(),
            Kind::MetaRule => self.validate_meta(),
            Kind::Engine => self.validate_engine(),
            Kind::Pipeline => self.validate_pipeline(),
            Kind::Runtime => self.validate_runtime(),
            Kind::TraceArtifact => self.validate_trace(),
            Kind::PolicyArtifact => self.validate_policy(),
            Kind::ActionExecutor => self.validate_action_executor(),
            Kind::AlgebraLaw => self.validate_algebra(),
        }
    }

    fn validate_common(&self) -> Result<(), String> {
        if self.id.trim().is_empty() {
            return Err("contract id must not be empty".into());
        }

        if self.name.trim().is_empty() {
            return Err("contract name must not be empty".into());
        }

        Ok(())
    }

    fn validate_lambda(&self) -> Result<(), String> {
        let laws = self.laws.as_ref().ok_or("lambda requires laws")?;

        if laws.phi != Some(PhiLawDecl::NonIncreasing) {
            return Err("lambda must have phi=NonIncreasing".into());
        }

        if laws.structure != Some(StructureLawDecl::Preserving) {
            return Err("lambda must have structure=Preserving".into());
        }

        if laws.effect != Some(EffectLawDecl::Pure) {
            return Err("lambda must have effect=Pure".into());
        }

        if self.domain_type.is_none() || self.codomain_type.is_none() {
            return Err("lambda requires domain_type and codomain_type".into());
        }

        if self.constraints.search_forbidden != Some(true) {
            return Err("lambda must forbid search".into());
        }

        if self.constraints.hidden_state_forbidden != Some(true) {
            return Err("lambda must forbid hidden state".into());
        }

        Ok(())
    }

    fn validate_reducer(&self) -> Result<(), String> {
        let laws = self.laws.as_ref().ok_or("reducer requires laws")?;

        if laws.phi != Some(PhiLawDecl::Reducing) {
            return Err("reducer must have phi=Reducing".into());
        }

        if laws.structure != Some(StructureLawDecl::Reductive) {
            return Err("reducer must have structure=Reductive".into());
        }

        if laws.effect != Some(EffectLawDecl::Pure) {
            return Err("reducer must have effect=Pure".into());
        }

        if self.domain_type.is_none() || self.codomain_type.is_none() {
            return Err("reducer requires domain_type and codomain_type".into());
        }

        Ok(())
    }

    fn validate_transform(&self) -> Result<(), String> {
        let laws = self.laws.as_ref().ok_or("transform requires laws")?;

        if laws.phi != Some(PhiLawDecl::Unrestricted) {
            return Err("transform must have phi=Unrestricted".into());
        }

        if laws.structure != Some(StructureLawDecl::Transforming) {
            return Err("transform must have structure=Transforming".into());
        }

        if laws.effect != Some(EffectLawDecl::Pure) {
            return Err("transform must have effect=Pure".into());
        }

        if self.domain_type.is_none() || self.codomain_type.is_none() {
            return Err("transform requires domain_type and codomain_type".into());
        }

        Ok(())
    }

    fn validate_adapter(&self) -> Result<(), String> {
        if self.domain_type.is_none() || self.codomain_type.is_none() {
            return Err("adapter requires source and target types".into());
        }

        if self.laws.is_some() {
            return Err("adapter must not declare operator laws".into());
        }

        if self.subject_type.is_some() {
            return Err("adapter must not declare subject_type".into());
        }

        if self.runtime_state_type.is_some() {
            return Err("adapter must not declare runtime_state_type".into());
        }

        if self.governed_layer.is_some() || self.decision_scope.is_some() {
            return Err("adapter must not declare governed_layer or decision_scope".into());
        }

        Ok(())
    }

    fn validate_validation(&self) -> Result<(), String> {
        if self.subject_type.is_none() {
            return Err("validation unit requires subject_type".into());
        }

        if self.constraints.read_only != Some(true) {
            return Err("validation must be read-only".into());
        }

        if self.constraints.mutation_forbidden != Some(true) {
            return Err("validation must forbid mutation".into());
        }

        if self.constraints.typed_output_required != Some(true) {
            return Err("validation must require typed output".into());
        }

        Ok(())
    }

    fn validate_analysis(&self) -> Result<(), String> {
        if self.subject_type.is_none() {
            return Err("analysis unit requires subject_type".into());
        }

        if self.constraints.read_only != Some(true) {
            return Err("analysis must be read-only".into());
        }

        if self.constraints.operator_execution_forbidden != Some(true) {
            return Err("analysis must not execute operators".into());
        }

        Ok(())
    }

    fn validate_meta(&self) -> Result<(), String> {
        if self.subject_type.is_none() {
            return Err("meta rule requires subject_type".into());
        }

        if self.constraints.operator_execution_forbidden != Some(true) {
            return Err("meta must not execute operators".into());
        }

        if self.constraints.runtime_orchestration_forbidden != Some(true) {
            return Err("meta must not orchestrate runtime".into());
        }

        Ok(())
    }

    fn validate_engine(&self) -> Result<(), String> {
        let laws = self.laws.as_ref().ok_or("engine requires laws")?;

        if laws.effect != Some(EffectLawDecl::Stateful) {
            return Err("engine must have effect=Stateful".into());
        }

        if self.runtime_state_type.is_none() {
            return Err("engine requires runtime_state_type".into());
        }

        if self.constraints.iteration_forbidden == Some(true) {
            return Err("engine must allow iteration".into());
        }

        Ok(())
    }

    fn validate_pipeline(&self) -> Result<(), String> {
        if self.runtime_state_type.is_none() {
            return Err("pipeline requires pipeline_state".into());
        }

        if self.constraints.operator_execution_forbidden != Some(true) {
            return Err("pipeline must not execute operators directly".into());
        }

        Ok(())
    }

    fn validate_runtime(&self) -> Result<(), String> {
        if self.runtime_state_type.is_none() {
            return Err("runtime requires runtime_state_type".into());
        }

        if self.constraints.operator_execution_forbidden != Some(true) {
            return Err("runtime must not execute operators directly".into());
        }

        Ok(())
    }

    fn validate_trace(&self) -> Result<(), String> {
        if self.constraints.immutable_after_emit != Some(true) {
            return Err("trace must be immutable after emit".into());
        }

        if self.constraints.mutation_forbidden != Some(true) {
            return Err("trace must forbid mutation".into());
        }

        Ok(())
    }

    fn validate_policy(&self) -> Result<(), String> {
        if self.governed_layer.is_none() {
            return Err("policy must declare governed_layer".into());
        }

        if self.decision_scope.is_none() {
            return Err("policy must declare decision_scope".into());
        }

        if self.constraints.policy_version_required != Some(true) {
            return Err("policy must declare versioning".into());
        }

        Ok(())
    }

    fn validate_action_executor(&self) -> Result<(), String> {
        let laws = self.laws.as_ref().ok_or("action executor requires laws")?;

        if laws.effect != Some(EffectLawDecl::Stateful) {
            return Err("action executor must have effect=Stateful".into());
        }

        if self.subject_type.is_none() {
            return Err("action executor requires subject_type".into());
        }

        if self.constraints.typed_output_required != Some(true) {
            return Err("action executor must require typed_output_required".into());
        }

        Ok(())
    }

    fn validate_base_type(&self) -> Result<(), String> {
        if self.domain_type.is_some() || self.codomain_type.is_some() {
            return Err("base type must not declare domain/codomain".into());
        }

        if self.laws.is_some() {
            return Err("base type must not declare laws".into());
        }

        if self.subject_type.is_some() {
            return Err("base type must not declare subject_type".into());
        }

        if self.runtime_state_type.is_some() {
            return Err("base type must not declare runtime_state_type".into());
        }

        if self.governed_layer.is_some() || self.decision_scope.is_some() {
            return Err("base type must not declare governed_layer or decision_scope".into());
        }

        Ok(())
    }

    fn validate_algebra(&self) -> Result<(), String> {
        // Algebra contracts must NOT use operator-layer LawBlock.
        if self.laws.is_some() {
            return Err("algebra law must not use LawBlock (operator layer)".into());
        }

        // Algebra contracts must NOT hold runtime state.
        if self.runtime_state_type.is_some() {
            return Err("algebra law must not declare runtime_state_type".into());
        }

        // Algebra contracts must NOT use the typed governed_layer (Kind).
        if self.governed_layer.is_some() {
            return Err("algebra law must use governed_algebra_layer, not governed_layer".into());
        }

        // Algebra contracts SHOULD declare algebra_laws.
        // domain_type, codomain_type, subject_type are permitted for algebra typing.

        Ok(())
    }
}

pub fn validate_registry(contracts: &[ContractDescriptor]) -> Result<(), String> {
    use std::collections::HashSet;

    let mut ids = HashSet::new();

    for c in contracts {
        c.validate()?;

        if !ids.insert(&c.id) {
            return Err(format!("duplicate contract id: {}", c.id));
        }
    }

    Ok(())
}
