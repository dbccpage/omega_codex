use std::collections::{HashMap, HashSet};
use std::fmt;
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Concept {
    Monoid,
    Group,
    Ring,
    Field,
    Module,
    Algebra,
    Category,
    Functor,
    NaturalTransformation,
    Adjunction,
    Monad,
    Comonad,
    Kan,
    Yoneda,
    Profunctor,
    Topos,
    Presheaf,
    Sheaf,
    Sheafification,
    Site,
    Grothendieck,
    Descent,
    Stalks,
    EtaleSpace,
    ChainComplex,
    Differential,
    BoundaryOperator,
    Homology,
    Cohomology,
    CechCohomology,
    SpectralSequence,
    HomotopyGroup,
    FundamentalGroup,
    InfinityGroupoid,
    InfinityCategory,
    InfinityTopos,
    HomotopyType,
    PostnikovTower,
    GrassmannAlgebra,
    Nilpotency,
    Parity,
    SignTracking,
    FermionicComplex,
    BerezinIntegration,
    HeytingAlgebra,
    SubobjectClassifier,
    InternalLogic,
    Forcing,
    KripkeJoyal,
    DependentTypes,
    LinearTypes,
    AffineTypes,
    ModalTypes,
    Codensity,
    CPS,
    FreeMonad,
    SingleObstructionTheory,
    TopologicalTearing,
    ObstructionClass,
    ComparisonLemma,
    ModuleManifest,
    CapabilityRegistry,
    SubstrateAwareness,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SubstrateFeature {
    ConstGenerics,
    GATs,
    AsyncTraits,
    Specialization,
    ConstTraitImpls,
    GenericConstExprs,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SubstrateLimit {
    DependentTypes,
    HigherKindedTypes,
    UniversePolymorphism,
    GradedModalTypes,
    LinearTypes,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ModuleStatus {
    Crystallized,
    Goo,
    Coal,
    Disabled,
}
#[derive(Debug, Clone)]
pub struct ModuleCapability {
    pub name: String,
    pub status: ModuleStatus,
    pub logic_system: String,
    pub expresses: Vec<Concept>,
    pub depends_on: Vec<String>,
    pub substrate_needs: Vec<SubstrateFeature>,
    pub invariance_level: u8,
    pub lambda_id: Option<String>,
}
pub struct CapabilityRegistry {
    modules: HashMap<String, ModuleCapability>,
    concept_index: HashMap<Concept, Vec<String>>,
    feature_index: HashMap<SubstrateFeature, Vec<String>>,
}
#[derive(Debug, Clone)]
pub enum ExpressibilityResult {
    Expressible { modules: Vec<String> },
    NotExpressible { missing: Vec<Concept> },
    SubstrateLimit { limits: Vec<SubstrateLimit> },
    NeedsGeneration { template: String },
}
#[derive(Debug, Clone, Default)]
pub struct YamlHeader {
    pub title: String,
    pub file_name: String,
    pub file_location: String,
    pub status: String,
    pub invariance_level: Option<u8>,
    pub logic_system: String,
    pub substrate: String,
    pub expresses: Vec<String>,
    pub substrate_needs: Vec<String>,
    pub depends_on: Vec<String>,
    pub lambda_id: Option<String>,
}

pub fn merge_registries(
    static_manifest: CapabilityRegistry,
    dynamic_manifest: CapabilityRegistry,
) -> CapabilityRegistry {
    let mut merged = CapabilityRegistry::new();
    for cap in static_manifest.into_modules() {
        merged.register(cap);
    }
    for cap in dynamic_manifest.into_modules() {
        merged.register(cap);
    }
    merged
}
