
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

impl Concept {
    pub fn all() -> &'static [Concept] {
        use Concept::*;
        &[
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
        ]
    }

    pub fn from_str(s: &str) -> Option<Self> {
        use Concept::*;
        match s.to_lowercase().as_str() {
            "monoid" => Some(Monoid),
            "group" => Some(Group),
            "ring" => Some(Ring),
            "field" => Some(Field),
            "module" => Some(Module),
            "algebra" => Some(Algebra),
            "category" => Some(Category),
            "functor" => Some(Functor),
            "naturaltransformation" | "natural_transformation" => Some(NaturalTransformation),
            "adjunction" => Some(Adjunction),
            "monad" => Some(Monad),
            "comonad" => Some(Comonad),
            "kan" => Some(Kan),
            "yoneda" => Some(Yoneda),
            "profunctor" => Some(Profunctor),
            "topos" => Some(Topos),
            "presheaf" => Some(Presheaf),
            "sheaf" => Some(Sheaf),
            "sheafification" => Some(Sheafification),
            "site" => Some(Site),
            "grothendieck" => Some(Grothendieck),
            "descent" => Some(Descent),
            "stalks" => Some(Stalks),
            "etalespace" | "etale_space" => Some(EtaleSpace),
            "chaincomplex" | "chain_complex" => Some(ChainComplex),
            "differential" => Some(Differential),
            "boundaryoperator" | "boundary_operator" => Some(BoundaryOperator),
            "homology" => Some(Homology),
            "cohomology" => Some(Cohomology),
            "cechcohomology" | "cech_cohomology" => Some(CechCohomology),
            "spectralsequence" | "spectral_sequence" => Some(SpectralSequence),
            "homotopygroup" | "homotopy_group" => Some(HomotopyGroup),
            "fundamentalgroup" | "fundamental_group" => Some(FundamentalGroup),
            "infinitygroupoid" | "infinity_groupoid" => Some(InfinityGroupoid),
            "infinitycategory" | "infinity_category" => Some(InfinityCategory),
            "infinitytopos" | "infinity_topos" => Some(InfinityTopos),
            "homotopytype" | "homotopy_type" => Some(HomotopyType),
            "postnikovtower" | "postnikov_tower" => Some(PostnikovTower),
            "grassmannalgebra" | "grassmann_algebra" | "grassmann" => Some(GrassmannAlgebra),
            "nilpotency" => Some(Nilpotency),
            "parity" => Some(Parity),
            "signtracking" | "sign_tracking" => Some(SignTracking),
            "fermioniccomplex" | "fermionic_complex" => Some(FermionicComplex),
            "berezinintegration" | "berezin_integration" => Some(BerezinIntegration),
            "heytingalgebra" | "heyting_algebra" | "heyting" => Some(HeytingAlgebra),
            "subobjectclassifier" | "subobject_classifier" => Some(SubobjectClassifier),
            "internallogic" | "internal_logic" => Some(InternalLogic),
            "forcing" => Some(Forcing),
            "kripkejoyal" | "kripke_joyal" => Some(KripkeJoyal),
            "dependenttypes" | "dependent_types" => Some(DependentTypes),
            "lineartypes" | "linear_types" => Some(LinearTypes),
            "affinetypes" | "affine_types" => Some(AffineTypes),
            "modaltypes" | "modal_types" => Some(ModalTypes),
            "codensity" => Some(Codensity),
            "cps" => Some(CPS),
            "freemonad" | "free_monad" => Some(FreeMonad),
            "singleobstructiontheory" | "single_obstruction_theory" | "sot" => {
                Some(SingleObstructionTheory)
            }
            "topologicaltearing" | "topological_tearing" => Some(TopologicalTearing),
            "obstructionclass" | "obstruction_class" => Some(ObstructionClass),
            "comparisonlemma" | "comparison_lemma" => Some(ComparisonLemma),
            "modulemanifest" | "module_manifest" => Some(ModuleManifest),
            "capabilityregistry" | "capability_registry" => Some(CapabilityRegistry),
            "substrateawareness" | "substrate_awareness" => Some(SubstrateAwareness),
            _ => None,
        }
    }
}

impl fmt::Display for Concept {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}", self)
    }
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

impl SubstrateFeature {
    pub fn is_stable(&self) -> bool {
        match self {
            SubstrateFeature::ConstGenerics => true,
            SubstrateFeature::GATs => true,
            SubstrateFeature::AsyncTraits => true,
            SubstrateFeature::Specialization => false,
            SubstrateFeature::ConstTraitImpls => false,
            SubstrateFeature::GenericConstExprs => false,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SubstrateLimit {
    DependentTypes,
    HigherKindedTypes,
    UniversePolymorphism,
    GradedModalTypes,
    LinearTypes,
}

impl SubstrateLimit {
    pub fn impact(&self) -> &'static str {
        match self {
            SubstrateLimit::DependentTypes => {
                "Cannot prove d^2 = 0 at compile time (only type-state encoding)"
            }
            SubstrateLimit::HigherKindedTypes => "Cannot abstract over Functor itself",
            SubstrateLimit::UniversePolymorphism => "Cannot encode category of categories",
            SubstrateLimit::GradedModalTypes => "Cannot encode resource usage precisely",
            SubstrateLimit::LinearTypes => {
                "Only affine (use-at-most-once), not linear (use-exactly-once)"
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ModuleStatus {
    Crystallized,
    Goo,
    Coal,
    Disabled,
}

impl ModuleStatus {
    pub fn from_str(s: &str) -> Self {
        match s.to_lowercase().as_str() {
            "crystallized" | "crystal" => ModuleStatus::Crystallized,
            "goo" => ModuleStatus::Goo,
            "coal" => ModuleStatus::Coal,
            "disabled" => ModuleStatus::Disabled,
            _ => ModuleStatus::Goo,
        }
    }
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

impl ModuleCapability {
    pub fn new(name: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            status: ModuleStatus::Goo,
            logic_system: String::new(),
            expresses: Vec::new(),
            depends_on: Vec::new(),
            substrate_needs: Vec::new(),
            invariance_level: 0,
            lambda_id: None,
        }
    }

    pub fn with_status(mut self, status: ModuleStatus) -> Self {
        self.status = status;
        self
    }

    pub fn with_logic_system(mut self, system: impl Into<String>) -> Self {
        self.logic_system = system.into();
        self
    }

    pub fn expresses(mut self, concepts: impl IntoIterator<Item = Concept>) -> Self {
        self.expresses.extend(concepts);
        self
    }

    pub fn depends_on(mut self, deps: impl IntoIterator<Item = impl Into<String>>) -> Self {
        self.depends_on.extend(deps.into_iter().map(Into::into));
        self
    }

    pub fn needs(mut self, features: impl IntoIterator<Item = SubstrateFeature>) -> Self {
        self.substrate_needs.extend(features);
        self
    }

    pub fn can_express(&self, concept: Concept) -> bool {
        self.expresses.contains(&concept)
    }
}

pub struct CapabilityRegistry {
    modules: HashMap<String, ModuleCapability>,
    concept_index: HashMap<Concept, Vec<String>>,
    feature_index: HashMap<SubstrateFeature, Vec<String>>,
}

impl CapabilityRegistry {
    pub fn new() -> Self {
        Self {
            modules: HashMap::new(),
            concept_index: HashMap::new(),
            feature_index: HashMap::new(),
        }
    }

    pub fn register(&mut self, cap: ModuleCapability) {
        for &concept in &cap.expresses {
            self.concept_index
                .entry(concept)
                .or_default()
                .push(cap.name.clone());
        }

        for &feature in &cap.substrate_needs {
            self.feature_index
                .entry(feature)
                .or_default()
                .push(cap.name.clone());
        }

        self.modules.insert(cap.name.clone(), cap);
    }

    pub fn get(&self, name: &str) -> Option<&ModuleCapability> {
        self.modules.get(name)
    }

    pub fn find_by_concept(&self, concept: Concept) -> &[String] {
        self.concept_index
            .get(&concept)
            .map(|v| v.as_slice())
            .unwrap_or(&[])
    }

    pub fn find_best_match(&self, concepts: &[Concept]) -> Option<&ModuleCapability> {
        let mut best: Option<(&ModuleCapability, usize)> = None;

        for cap in self.modules.values() {
            let matches = concepts.iter().filter(|&&c| cap.can_express(c)).count();
            if matches > 0 && best.map(|(_, count)| matches > count).unwrap_or(true) {
                best = Some((cap, matches));
            }
        }

        best.map(|(cap, _)| cap)
    }

    pub fn can_express_all(&self, concepts: &[Concept]) -> ExpressibilityResult {
        let mut missing = Vec::new();
        let mut modules_needed = HashSet::new();

        for &concept in concepts {
            if let Some(mods) = self.concept_index.get(&concept) {
                if let Some(first) = mods.first() {
                    modules_needed.insert(first.clone());
                }
            } else {
                missing.push(concept);
            }
        }

        if missing.is_empty() {
            ExpressibilityResult::Expressible {
                modules: modules_needed.into_iter().collect(),
            }
        } else {
            ExpressibilityResult::NotExpressible { missing }
        }
    }

    pub fn all_modules(&self) -> impl Iterator<Item = &ModuleCapability> {
        self.modules.values()
    }

    pub fn len(&self) -> usize {
        self.modules.len()
    }

    pub fn is_empty(&self) -> bool {
        self.modules.is_empty()
    }

    pub fn all_known_concepts(&self) -> HashSet<Concept> {
        self.concept_index.keys().copied().collect()
    }

    pub fn into_modules(self) -> impl Iterator<Item = ModuleCapability> {
        self.modules.into_values()
    }
}

impl Default for CapabilityRegistry {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(Debug, Clone)]
pub enum ExpressibilityResult {
    Expressible { modules: Vec<String> },
    NotExpressible { missing: Vec<Concept> },
    SubstrateLimit { limits: Vec<SubstrateLimit> },
    NeedsGeneration { template: String },
}

impl ExpressibilityResult {
    pub fn is_ok(&self) -> bool {
        matches!(self, ExpressibilityResult::Expressible { .. })
    }
}

pub fn build_static_manifest() -> CapabilityRegistry {
    use SubstrateFeature::*;

    let mut registry = CapabilityRegistry::new();

    registry.register(
        ModuleCapability::new("monoid")
            .with_status(ModuleStatus::Crystallized)
            .with_logic_system("Algebraic Structures")
            .expresses([Concept::Monoid]),
    );

    registry.register(
        ModuleCapability::new("group")
            .with_status(ModuleStatus::Crystallized)
            .with_logic_system("Algebraic Structures")
            .expresses([Concept::Group])
            .depends_on(["monoid"]),
    );

    registry.register(
        ModuleCapability::new("category")
            .with_status(ModuleStatus::Crystallized)
            .with_logic_system("Category Theory")
            .expresses([Concept::Category]),
    );

    registry.register(
        ModuleCapability::new("functor")
            .with_status(ModuleStatus::Crystallized)
            .with_logic_system("Category Theory")
            .expresses([Concept::Functor, Concept::NaturalTransformation])
            .depends_on(["category"])
            .needs([GATs]),
    );

    registry.register(
        ModuleCapability::new("adjunction")
            .with_status(ModuleStatus::Crystallized)
            .with_logic_system("Category Theory")
            .expresses([Concept::Adjunction])
            .depends_on(["functor"]),
    );

    registry.register(
        ModuleCapability::new("monad")
            .with_status(ModuleStatus::Crystallized)
            .with_logic_system("Category Theory")
            .expresses([Concept::Monad])
            .depends_on(["functor", "adjunction"]),
    );

    registry.register(
        ModuleCapability::new("yoneda")
            .with_status(ModuleStatus::Crystallized)
            .with_logic_system("Category Theory")
            .expresses([Concept::Yoneda, Concept::Presheaf])
            .depends_on(["functor"]),
    );

    registry.register(
        ModuleCapability::new("profunctor")
            .with_status(ModuleStatus::Crystallized)
            .with_logic_system("Category Theory")
            .expresses([Concept::Profunctor])
            .depends_on(["functor"]),
    );

    registry.register(
        ModuleCapability::new("topos")
            .with_status(ModuleStatus::Crystallized)
            .with_logic_system("Topos Theory")
            .expresses([Concept::Topos, Concept::SubobjectClassifier])
            .depends_on(["presheaf"]),
    );

    registry.register(
        ModuleCapability::new("presheaf")
            .with_status(ModuleStatus::Crystallized)
            .with_logic_system("Sheaf Theory")
            .expresses([Concept::Presheaf, Concept::Site])
            .depends_on(["functor"]),
    );

    registry.register(
        ModuleCapability::new("sheafification")
            .with_status(ModuleStatus::Crystallized)
            .with_logic_system("Sheaf Theory")
            .expresses([Concept::Sheaf, Concept::Sheafification])
            .depends_on(["presheaf"]),
    );

    registry.register(
        ModuleCapability::new("stalks")
            .with_status(ModuleStatus::Crystallized)
            .with_logic_system("Sheaf Theory")
            .expresses([Concept::Stalks, Concept::EtaleSpace])
            .depends_on(["presheaf"]),
    );

    registry.register(
        ModuleCapability::new("grothendieck")
            .with_status(ModuleStatus::Crystallized)
            .with_logic_system("Category Theory")
            .expresses([Concept::Grothendieck])
            .depends_on(["functor"]),
    );

    registry.register(
        ModuleCapability::new("descent")
            .with_status(ModuleStatus::Crystallized)
            .with_logic_system("Descent Theory")
            .expresses([Concept::Descent])
            .depends_on(["sheafification"]),
    );

    registry.register(
        ModuleCapability::new("chain_complex_typed")
            .with_status(ModuleStatus::Crystallized)
            .with_logic_system("Homological Algebra")
            .expresses([
                Concept::ChainComplex,
                Concept::Differential,
                Concept::BoundaryOperator,
                Concept::Homology,
            ])
            .needs([ConstGenerics]),
    );

    registry.register(
        ModuleCapability::new("fermionic_complex")
            .with_status(ModuleStatus::Goo)
            .with_logic_system("Homological Algebra")
            .expresses([
                Concept::FermionicComplex,
                Concept::ChainComplex,
                Concept::Parity,
            ])
            .depends_on(["grassmann"]),
    );

    registry.register(
        ModuleCapability::new("infinity_groupoid")
            .with_status(ModuleStatus::Crystallized)
            .with_logic_system("Homotopy Type Theory")
            .expresses([
                Concept::InfinityGroupoid,
                Concept::HomotopyGroup,
                Concept::PostnikovTower,
                Concept::HomotopyType,
            ])
            .depends_on(["presheaf"]),
    );

    registry.register(
        ModuleCapability::new("grassmann")
            .with_status(ModuleStatus::Goo)
            .with_logic_system("Super Mathematics")
            .expresses([
                Concept::GrassmannAlgebra,
                Concept::Parity,
                Concept::BerezinIntegration,
            ]),
    );

    registry.register(
        ModuleCapability::new("grassmann_typed")
            .with_status(ModuleStatus::Crystallized)
            .with_logic_system("Type-State Grassmann Algebra")
            .expresses([
                Concept::GrassmannAlgebra,
                Concept::Nilpotency,
                Concept::AffineTypes,
            ])
            .depends_on(["grassmann"])
            .needs([ConstGenerics]),
    );

    registry.register(
        ModuleCapability::new("heyting")
            .with_status(ModuleStatus::Crystallized)
            .with_logic_system("Intuitionistic Logic")
            .expresses([Concept::HeytingAlgebra]),
    );

    registry.register(
        ModuleCapability::new("internal_logic")
            .with_status(ModuleStatus::Crystallized)
            .with_logic_system("Kripke-Joyal Forcing")
            .expresses([
                Concept::InternalLogic,
                Concept::Forcing,
                Concept::KripkeJoyal,
            ])
            .depends_on(["topos", "heyting"]),
    );

    registry.register(
        ModuleCapability::new("single_obstruction")
            .with_status(ModuleStatus::Crystallized)
            .with_logic_system("Single Obstruction Theory")
            .expresses([
                Concept::SingleObstructionTheory,
                Concept::TopologicalTearing,
                Concept::ObstructionClass,
            ])
            .depends_on(["sheafification", "cohomology"]),
    );

    registry.register(
        ModuleCapability::new("comparison")
            .with_status(ModuleStatus::Crystallized)
            .with_logic_system("Site Comparison")
            .expresses([Concept::ComparisonLemma, Concept::Site])
            .depends_on(["presheaf"]),
    );

    registry.register(
        ModuleCapability::new("codensity")
            .with_status(ModuleStatus::Crystallized)
            .with_logic_system("Categorical Computation")
            .expresses([Concept::Codensity, Concept::CPS])
            .depends_on(["monad"]),
    );

    registry.register(
        ModuleCapability::new("manifest")
            .with_status(ModuleStatus::Crystallized)
            .with_logic_system("Autopoietic Self-Description")
            .expresses([
                Concept::ModuleManifest,
                Concept::CapabilityRegistry,
                Concept::SubstrateAwareness,
            ]),
    );

    registry.register(
        ModuleCapability::new("substrate")
            .with_status(ModuleStatus::Goo)
            .with_logic_system("Substrate Architecture")
            .expresses([Concept::SubstrateAwareness]),
    );

    registry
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

impl YamlHeader {
    pub fn parse(content: &str) -> Option<Self> {
        let mut header = YamlHeader::default();
        let mut in_yaml = false;

        for line in content.lines() {
            let trimmed = line.trim();

            if trimmed == "//! --- yaml" || trimmed == "//! ---yaml" {
                in_yaml = true;
                continue;
            }
            if in_yaml && trimmed == "//! ---" {
                break;
            }

            if !in_yaml {
                continue;
            }

            let yaml_line = if trimmed.starts_with("//!") {
                trimmed[3..].trim()
            } else {
                continue;
            };

            if let Some(colon_pos) = yaml_line.find(':') {
                let key = yaml_line[..colon_pos].trim();
                let value = yaml_line[colon_pos + 1..].trim();

                match key {
                    "title" => header.title = value.to_string(),
                    "file_name" => header.file_name = value.to_string(),
                    "file_location" => header.file_location = value.to_string(),
                    "status" => header.status = value.to_string(),
                    "invariance_level" => {
                        let num_part = value.replace("Tier", "").trim().to_string();
                        header.invariance_level = num_part.parse().ok();
                    }
                    "logic_system" => header.logic_system = value.to_string(),
                    "substrate" => header.substrate = value.to_string(),
                    "expresses" => header.expresses = Self::parse_list(value),
                    "substrate_needs" => header.substrate_needs = Self::parse_list(value),
                    "depends_on" => header.depends_on = Self::parse_list(value),
                    "lambda" | "lambda_id" => header.lambda_id = Some(value.to_string()),
                    _ => {}
                }
            }
        }

        if header.title.is_empty() {
            None
        } else {
            Some(header)
        }
    }

    fn parse_list(s: &str) -> Vec<String> {
        let trimmed = s.trim();
        if trimmed == "[]" {
            return Vec::new();
        }

        let inner = if trimmed.starts_with('[') && trimmed.ends_with(']') {
            &trimmed[1..trimmed.len() - 1]
        } else {
            trimmed
        };

        inner
            .split(',')
            .map(|item| item.trim().to_string())
            .filter(|item| !item.is_empty())
            .collect()
    }

    pub fn to_capability(&self) -> ModuleCapability {
        let mut cap = ModuleCapability::new(&self.title)
            .with_status(ModuleStatus::from_str(&self.status))
            .with_logic_system(&self.logic_system);

        let concepts: Vec<Concept> = self
            .expresses
            .iter()
            .filter_map(|s| Concept::from_str(s))
            .collect();
        cap = cap.expresses(concepts);

        let features: Vec<SubstrateFeature> = self
            .substrate_needs
            .iter()
            .filter_map(|s| match s.to_lowercase().as_str() {
                "constgenerics" | "const_generics" => Some(SubstrateFeature::ConstGenerics),
                "gats" => Some(SubstrateFeature::GATs),
                "asynctraits" | "async_traits" => Some(SubstrateFeature::AsyncTraits),
                "specialization" => Some(SubstrateFeature::Specialization),
                "consttraitimpls" | "const_trait_impls" => Some(SubstrateFeature::ConstTraitImpls),
                "genericconstexprs" | "generic_const_exprs" => {
                    Some(SubstrateFeature::GenericConstExprs)
                }
                _ => None,
            })
            .collect();
        cap = cap.needs(features);

        cap = cap.depends_on(self.depends_on.iter().cloned());

        if let Some(level) = self.invariance_level {
            cap.invariance_level = level;
        }

        cap.lambda_id = self.lambda_id.clone();

        cap
    }
}

pub fn build_dynamic_manifest(sources: &[(&str, &str)]) -> CapabilityRegistry {
    let mut registry = CapabilityRegistry::new();

    for (name, content) in sources {
        if let Some(header) = YamlHeader::parse(content) {
            let mut cap = header.to_capability();
            if cap.name.is_empty() {
                cap.name = name.to_string();
            }
            registry.register(cap);
        }
    }

    registry
}

pub fn merge_manifests(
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_registry_creation() {
        let registry = build_static_manifest();
        assert!(registry.len() > 0);
    }

    #[test]
    fn test_concept_lookup() {
        let registry = build_static_manifest();

        let grassmann_modules = registry.find_by_concept(Concept::GrassmannAlgebra);
        assert!(!grassmann_modules.is_empty());
        assert!(
            grassmann_modules.contains(&"grassmann".to_string())
                || grassmann_modules.contains(&"grassmann_typed".to_string())
        );
    }

    #[test]
    fn test_expressibility_check() {
        let registry = build_static_manifest();

        let result = registry.can_express_all(&[Concept::Functor, Concept::Monad]);
        assert!(result.is_ok());

    }

    #[test]
    fn test_find_best_match() {
        let registry = build_static_manifest();

        let best = registry.find_best_match(&[
            Concept::GrassmannAlgebra,
            Concept::Nilpotency,
            Concept::AffineTypes,
        ]);

        assert!(best.is_some());
        assert_eq!(best.unwrap().name, "grassmann_typed");
    }

    #[test]
    fn test_module_capability_builder() {
        let cap = ModuleCapability::new("test_module")
            .with_status(ModuleStatus::Crystallized)
            .with_logic_system("Test Logic")
            .expresses([Concept::Category, Concept::Functor])
            .depends_on(["base_module"])
            .needs([SubstrateFeature::GATs]);

        assert_eq!(cap.name, "test_module");
        assert_eq!(cap.status, ModuleStatus::Crystallized);
        assert!(cap.can_express(Concept::Category));
        assert!(cap.can_express(Concept::Functor));
        assert!(!cap.can_express(Concept::Monad));
    }

    #[test]
    fn test_yaml_header_parsing() {
        let content = r#"
"#;

        let header = YamlHeader::parse(content).unwrap();
        assert_eq!(header.title, "test_module");
        assert_eq!(header.status, "Crystallized");
        assert_eq!(header.invariance_level, Some(3));
        assert_eq!(header.expresses, vec!["Functor", "Monad"]);
        assert_eq!(header.substrate_needs, vec!["GATs"]);
    }

    #[test]
    fn test_yaml_to_capability() {
        let content = r#"
"#;

        let header = YamlHeader::parse(content).unwrap();
        let cap = header.to_capability();

        assert_eq!(cap.name, "grassmann_typed");
        assert_eq!(cap.status, ModuleStatus::Crystallized);
        assert!(cap.can_express(Concept::GrassmannAlgebra));
        assert!(cap.can_express(Concept::Nilpotency));
        assert!(cap
            .substrate_needs
            .contains(&SubstrateFeature::ConstGenerics));
        assert!(cap.depends_on.contains(&"grassmann".to_string()));
    }

    #[test]
    fn test_dynamic_manifest_build() {
        let sources = [
            (
                "mod_a",
                r#"
"#,
            ),
            (
                "mod_b",
                r#"
"#,
            ),
        ];

        let registry = build_dynamic_manifest(&sources);
        assert_eq!(registry.len(), 2);

        let mod_a = registry.get("mod_a").unwrap();
        assert!(mod_a.can_express(Concept::Category));

        let mod_b = registry.get("mod_b").unwrap();
        assert!(mod_b.can_express(Concept::Functor));
        assert!(mod_b.depends_on.contains(&"mod_a".to_string()));
    }

    #[test]
    fn test_empty_list_parsing() {
        let content = r#"
"#;

        let header = YamlHeader::parse(content).unwrap();
        assert!(header.expresses.is_empty());
        assert!(header.substrate_needs.is_empty());
    }
}
