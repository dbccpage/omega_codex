// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l161__manifest.rs bytes=40839 sha256=39ffb90f9789a6a93f57bf1b5d77d57d97620781ddf3b2b632e299ac5bb11bb1
//! --- yaml
//! title: manifest
//! file_name: manifest.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/manifest.rs
//! status: Coal
//! invariance_level: Tier 5
//! logic_system: Autopoietic Self-Description
//! substrate: Rust
//! expresses: [ModuleManifest, CapabilityRegistry, SubstrateAwareness]
//! substrate_needs: []
//! lambda: L161
//! tower_address: ascent/lambdas/l161/manifest.rs
//! content_hash: 71d1ddbe2612c030fa4f298471b6ef9dd3f68319cdf74d8f5e86bdf63eb5b7ea
//! version: 2
//! ---
//!
//! # Module Manifest — Omega Engine Self-Introspection
//!
//! This module provides the infrastructure for the Omega Engine to:
//! 1. **Introspect** its own catkit modules
//! 2. **Query** what mathematical concepts it can express
//! 3. **Detect** when a problem exceeds current capabilities
//! 4. **Route** problems to appropriate modules
//!
//! ## Design
//!
//! Each catkit module has a YAML header that declares:
//! - `title`: Module name
//! - `status`: Crystallized | Goo | Coal
//! - `logic_system`: The mathematical framework
//! - `expresses`: List of mathematical concepts
//! - `substrate_needs`: Required Rust features (ConstGenerics, GATs, etc.)
//!
//! The manifest parses these headers into a queryable registry.

use std::collections::{HashMap, HashSet};
use std::fmt;

// ============================================================================
// 1. MATHEMATICAL CONCEPTS
// ============================================================================

/// Mathematical concepts that modules can express.
///
/// This enum serves as the "vocabulary" of what the Omega Engine knows.
/// When a new concept is needed, it must be added here first.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Concept {
    // Algebraic structures
    Monoid,
    Group,
    Ring,
    Field,
    Module,
    Algebra,

    // Category theory
    Category,
    Functor,
    NaturalTransformation,
    Adjunction,
    Monad,
    Comonad,
    Kan,
    Yoneda,
    Profunctor,

    // Topology & Sheaves
    Topos,
    Presheaf,
    Sheaf,
    Sheafification,
    Site,
    Grothendieck,
    Descent,
    Stalks,
    EtaleSpace,

    // Homological algebra
    ChainComplex,
    Differential,
    BoundaryOperator,
    Homology,
    Cohomology,
    CechCohomology,
    SpectralSequence,

    // Homotopy theory
    HomotopyGroup,
    FundamentalGroup,
    InfinityGroupoid,
    InfinityCategory,
    InfinityTopos,
    HomotopyType,
    PostnikovTower,

    // Fermionic / Sign problem
    GrassmannAlgebra,
    Nilpotency,
    Parity,
    SignTracking,
    FermionicComplex,
    BerezinIntegration,

    // Logic
    HeytingAlgebra,
    SubobjectClassifier,
    InternalLogic,
    Forcing,
    KripkeJoyal,

    // Type theory
    DependentTypes,
    LinearTypes,
    AffineTypes,
    ModalTypes,

    // Computation
    Codensity,
    CPS,
    FreeMonad,

    // SOT specific
    SingleObstructionTheory,
    TopologicalTearing,
    ObstructionClass,
    ComparisonLemma,

    // Meta
    ModuleManifest,
    CapabilityRegistry,
    SubstrateAwareness,
}

impl Concept {
    /// All concepts as a slice (for iteration).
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

    /// Parse from string (case-insensitive).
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

// ============================================================================
// 2. SUBSTRATE REQUIREMENTS
// ============================================================================

/// Rust substrate features that modules may require.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SubstrateFeature {
    /// Const generics (stable since Rust 1.51)
    ConstGenerics,
    /// Generic Associated Types (stable since Rust 1.65)
    GATs,
    /// Async traits (stable since Rust 1.75)
    AsyncTraits,
    /// Specialization (nightly only)
    Specialization,
    /// Const trait impls (nightly only)
    ConstTraitImpls,
    /// Generic const expressions (nightly only)
    GenericConstExprs,
}

impl SubstrateFeature {
    /// Is this feature available on stable Rust?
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

/// What cannot be expressed in the current substrate.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SubstrateLimit {
    /// Full dependent types (like Idris, Agda)
    DependentTypes,
    /// True higher-kinded types (beyond GATs)
    HigherKindedTypes,
    /// Universe polymorphism (Coq-style)
    UniversePolymorphism,
    /// Graded modal types (Granule-style)
    GradedModalTypes,
    /// Linear types (full, not just affine)
    LinearTypes,
}

impl SubstrateLimit {
    /// Description of what this prevents.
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

// ============================================================================
// 3. MODULE STATUS
// ============================================================================

/// Status of a catkit module.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ModuleStatus {
    /// Fully verified, stable, production-ready
    Crystallized,
    /// Work in progress, partially verified
    Goo,
    /// Broken, deprecated, or placeholder
    Coal,
    /// Disabled (commented out in mod.rs)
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

// ============================================================================
// 4. MODULE CAPABILITY
// ============================================================================

/// Capability declaration for a single catkit module.
#[derive(Debug, Clone)]
pub struct ModuleCapability {
    /// Module name (e.g., "grassmann_typed")
    pub name: String,
    /// Status
    pub status: ModuleStatus,
    /// Logic system (e.g., "Homotopy Type Theory")
    pub logic_system: String,
    /// Mathematical concepts this module expresses
    pub expresses: Vec<Concept>,
    /// Dependencies on other modules
    pub depends_on: Vec<String>,
    /// Required substrate features
    pub substrate_needs: Vec<SubstrateFeature>,
    /// Invariance level (Tier 0-5)
    pub invariance_level: u8,
    /// Associated lambda identifier (if any)
    pub lambda_id: Option<String>,
}

impl ModuleCapability {
    /// Create a new capability declaration.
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

    /// Builder: set status.
    pub fn with_status(mut self, status: ModuleStatus) -> Self {
        self.status = status;
        self
    }

    /// Builder: set logic system.
    pub fn with_logic_system(mut self, system: impl Into<String>) -> Self {
        self.logic_system = system.into();
        self
    }

    /// Builder: add expressed concepts.
    pub fn expresses(mut self, concepts: impl IntoIterator<Item = Concept>) -> Self {
        self.expresses.extend(concepts);
        self
    }

    /// Builder: add dependencies.
    pub fn depends_on(mut self, deps: impl IntoIterator<Item = impl Into<String>>) -> Self {
        self.depends_on.extend(deps.into_iter().map(Into::into));
        self
    }

    /// Builder: add substrate needs.
    pub fn needs(mut self, features: impl IntoIterator<Item = SubstrateFeature>) -> Self {
        self.substrate_needs.extend(features);
        self
    }

    /// Check if this module can express a concept.
    pub fn can_express(&self, concept: Concept) -> bool {
        self.expresses.contains(&concept)
    }
}

// ============================================================================
// 5. CAPABILITY REGISTRY
// ============================================================================

/// The central registry of all catkit module capabilities.
///
/// This is what the Omega Engine queries to understand itself.
pub struct CapabilityRegistry {
    /// All registered modules
    modules: HashMap<String, ModuleCapability>,
    /// Index: concept -> modules that express it
    concept_index: HashMap<Concept, Vec<String>>,
    /// Index: feature -> modules that need it
    feature_index: HashMap<SubstrateFeature, Vec<String>>,
}

impl CapabilityRegistry {
    /// Create an empty registry.
    pub fn new() -> Self {
        Self {
            modules: HashMap::new(),
            concept_index: HashMap::new(),
            feature_index: HashMap::new(),
        }
    }

    /// Register a module capability.
    pub fn register(&mut self, cap: ModuleCapability) {
        // Update concept index
        for &concept in &cap.expresses {
            self.concept_index
                .entry(concept)
                .or_default()
                .push(cap.name.clone());
        }

        // Update feature index
        for &feature in &cap.substrate_needs {
            self.feature_index
                .entry(feature)
                .or_default()
                .push(cap.name.clone());
        }

        self.modules.insert(cap.name.clone(), cap);
    }

    /// Get a module by name.
    pub fn get(&self, name: &str) -> Option<&ModuleCapability> {
        self.modules.get(name)
    }

    /// Find modules that express a concept.
    pub fn find_by_concept(&self, concept: Concept) -> &[String] {
        self.concept_index
            .get(&concept)
            .map(|v| v.as_slice())
            .unwrap_or(&[])
    }

    /// Find the best module for a set of concepts.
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

    /// Check if a problem is expressible with current modules.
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

    /// Get all registered modules.
    pub fn all_modules(&self) -> impl Iterator<Item = &ModuleCapability> {
        self.modules.values()
    }

    /// Get count of modules.
    pub fn len(&self) -> usize {
        self.modules.len()
    }

    /// Is registry empty?
    pub fn is_empty(&self) -> bool {
        self.modules.is_empty()
    }

    /// Get all concepts the registry knows about.
    pub fn all_known_concepts(&self) -> HashSet<Concept> {
        self.concept_index.keys().copied().collect()
    }

    /// Consume registry and return all module capabilities.
    pub fn into_modules(self) -> impl Iterator<Item = ModuleCapability> {
        self.modules.into_values()
    }
}

impl Default for CapabilityRegistry {
    fn default() -> Self {
        Self::new()
    }
}

// ============================================================================
// 6. EXPRESSIBILITY RESULT
// ============================================================================

/// Result of checking if a problem is expressible.
#[derive(Debug, Clone)]
pub enum ExpressibilityResult {
    /// Can be expressed using the listed modules.
    Expressible { modules: Vec<String> },
    /// Cannot be expressed; these concepts are missing.
    NotExpressible { missing: Vec<Concept> },
    /// Requires substrate features not available.
    SubstrateLimit { limits: Vec<SubstrateLimit> },
    /// Needs code generation (no existing module, but expressible in principle).
    NeedsGeneration { template: String },
}

impl ExpressibilityResult {
    pub fn is_ok(&self) -> bool {
        matches!(self, ExpressibilityResult::Expressible { .. })
    }
}

// ============================================================================
// 7. STATIC MANIFEST (compile-time known modules)
// ============================================================================

/// Build the static manifest of known catkit modules.
///
/// This is the compile-time registry. For runtime discovery from YAML headers,
/// use the parser module.
pub fn build_static_manifest() -> CapabilityRegistry {
    use SubstrateFeature::*;
    // Note: NOT using `use Concept::*` to avoid shadowing the CapabilityRegistry struct

    let mut registry = CapabilityRegistry::new();

    // Core algebra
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

    // Category theory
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

    // Topos theory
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

    // Homological algebra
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

    // Homotopy theory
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

    // Grassmann algebra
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

    // Logic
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

    // SOT specific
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

    // Computation
    registry.register(
        ModuleCapability::new("codensity")
            .with_status(ModuleStatus::Crystallized)
            .with_logic_system("Categorical Computation")
            .expresses([Concept::Codensity, Concept::CPS])
            .depends_on(["monad"]),
    );

    // Meta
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

    // Substrate awareness
    registry.register(
        ModuleCapability::new("substrate")
            .with_status(ModuleStatus::Goo)
            .with_logic_system("Substrate Architecture")
            .expresses([Concept::SubstrateAwareness]),
    );

    registry
}

// ============================================================================
// 8. YAML HEADER PARSER
// ============================================================================

/// Parsed YAML header from a Rust source file.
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
    /// Parse YAML header from Rust source content.
    ///
    /// Expects format:
    /// ```text
    /// //! --- yaml
    /// //! title: module_name
    /// //! status: Coal
    /// //! expresses: [Concept1, Concept2]
    /// //! ---
    /// ```
    pub fn parse(content: &str) -> Option<Self> {
        let mut header = YamlHeader::default();
        let mut in_yaml = false;

        for line in content.lines() {
            let trimmed = line.trim();

            // Check for YAML start/end markers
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

            // Strip doc comment prefix
            let yaml_line = if trimmed.starts_with("//!") {
                trimmed[3..].trim()
            } else {
                continue;
            };

            // Parse key: value
            if let Some(colon_pos) = yaml_line.find(':') {
                let key = yaml_line[..colon_pos].trim();
                let value = yaml_line[colon_pos + 1..].trim();

                match key {
                    "title" => header.title = value.to_string(),
                    "file_name" => header.file_name = value.to_string(),
                    "file_location" => header.file_location = value.to_string(),
                    "status" => header.status = value.to_string(),
                    "invariance_level" => {
                        // Parse "Tier N" or just "N"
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

    /// Parse a YAML list like `[Item1, Item2, Item3]` or empty `[]`.
    fn parse_list(s: &str) -> Vec<String> {
        let trimmed = s.trim();
        if trimmed == "[]" {
            return Vec::new();
        }

        // Remove brackets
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

    /// Convert to ModuleCapability.
    pub fn to_capability(&self) -> ModuleCapability {
        let mut cap = ModuleCapability::new(&self.title)
            .with_status(ModuleStatus::from_str(&self.status))
            .with_logic_system(&self.logic_system);

        // Parse concepts
        let concepts: Vec<Concept> = self
            .expresses
            .iter()
            .filter_map(|s| Concept::from_str(s))
            .collect();
        cap = cap.expresses(concepts);

        // Parse substrate needs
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

        // Set dependencies
        cap = cap.depends_on(self.depends_on.iter().cloned());

        // Set invariance level
        if let Some(level) = self.invariance_level {
            cap.invariance_level = level;
        }

        // Set lambda_id
        cap.lambda_id = self.lambda_id.clone();

        cap
    }
}

/// Build a registry by parsing YAML headers from module source files.
///
/// This enables runtime introspection without manual registration.
/// Pass a list of (module_name, source_content) pairs.
pub fn build_dynamic_manifest(sources: &[(&str, &str)]) -> CapabilityRegistry {
    let mut registry = CapabilityRegistry::new();

    for (name, content) in sources {
        if let Some(header) = YamlHeader::parse(content) {
            let mut cap = header.to_capability();
            // Override name if different from header title
            if cap.name.is_empty() {
                cap.name = name.to_string();
            }
            registry.register(cap);
        }
    }

    registry
}

/// Merge static and dynamic manifests.
///
/// Dynamic entries override static ones with the same name.
pub fn merge_manifests(
    static_manifest: CapabilityRegistry,
    dynamic_manifest: CapabilityRegistry,
) -> CapabilityRegistry {
    let mut merged = CapabilityRegistry::new();

    // Add static first
    for cap in static_manifest.into_modules() {
        merged.register(cap);
    }

    // Dynamic overrides
    for cap in dynamic_manifest.into_modules() {
        merged.register(cap);
    }

    merged
}

// ============================================================================
// TESTS
// ============================================================================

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

        // Should be expressible
        let result = registry.can_express_all(&[Concept::Functor, Concept::Monad]);
        assert!(result.is_ok());

        // DependentTypes is a substrate limit, not a concept we express
        // (we can only approximate it)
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
        // grassmann_typed should be the best match (has all three)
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
//! --- yaml
//! title: test_module
//! file_name: test_module.rs
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Category Theory
//! substrate: Rust
//! expresses: [Functor, Monad]
//! substrate_needs: [GATs]
//! ---
//!
//! Module documentation here.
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
//! --- yaml
//! title: grassmann_typed
//! status: Coal
//! logic_system: Type-State Grassmann
//! expresses: [GrassmannAlgebra, Nilpotency]
//! substrate_needs: [ConstGenerics]
//! depends_on: [grassmann]
//! ---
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
//! --- yaml
//! title: mod_a
//! status: Coal
//! expresses: [Category]
//! ---
"#,
            ),
            (
                "mod_b",
                r#"
//! --- yaml
//! title: mod_b
//! status: Coal
//! expresses: [Functor]
//! depends_on: [mod_a]
//! ---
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
//! --- yaml
//! title: minimal
//! status: Coal
//! expresses: []
//! substrate_needs: []
//! ---
"#;

        let header = YamlHeader::parse(content).unwrap();
        assert!(header.expresses.is_empty());
        assert!(header.substrate_needs.is_empty());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l161__manifest.rs
// --- begin source: omega_engine_v0/manifest.rs bytes=38255 sha256=8ad6863a7f1ac4f30d81498fcb2c97e7d81323c9baa6e8856c743959e5ffc218
//! --- yaml
//! title: manifest
//! file_name: manifest.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/manifest.rs
//! status: Crystallized
//! invariance_level: Tier 5
//! logic_system: Autopoietic Self-Description
//! substrate: Rust
//! expresses: [ModuleManifest, CapabilityRegistry, SubstrateAwareness]
//! substrate_needs: []
//! ---
//!
//! # Module Manifest — Omega Engine Self-Introspection
//!
//! This module provides the infrastructure for the Omega Engine to:
//! 1. **Introspect** its own catkit modules
//! 2. **Query** what mathematical concepts it can express
//! 3. **Detect** when a problem exceeds current capabilities
//! 4. **Route** problems to appropriate modules
//!
//! ## Design
//!
//! Each catkit module has a YAML header that declares:
//! - `title`: Module name
//! - `status`: Crystallized | Goo | Coal
//! - `logic_system`: The mathematical framework
//! - `expresses`: List of mathematical concepts
//! - `substrate_needs`: Required Rust features (ConstGenerics, GATs, etc.)
//!
//! The manifest parses these headers into a queryable registry.

use std::collections::{HashMap, HashSet};
use std::fmt;

// ============================================================================
// 1. MATHEMATICAL CONCEPTS
// ============================================================================

/// Mathematical concepts that modules can express.
///
/// This enum serves as the "vocabulary" of what the Omega Engine knows.
/// When a new concept is needed, it must be added here first.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Concept {
    // Algebraic structures
    Monoid,
    Group,
    Ring,
    Field,
    Module,
    Algebra,

    // Category theory
    Category,
    Functor,
    NaturalTransformation,
    Adjunction,
    Monad,
    Comonad,
    Kan,
    Yoneda,
    Profunctor,

    // Topology & Sheaves
    Topos,
    Presheaf,
    Sheaf,
    Sheafification,
    Site,
    Grothendieck,
    Descent,
    Stalks,
    EtaleSpace,

    // Homological algebra
    ChainComplex,
    Differential,
    BoundaryOperator,
    Homology,
    Cohomology,
    CechCohomology,
    SpectralSequence,

    // Homotopy theory
    HomotopyGroup,
    FundamentalGroup,
    InfinityGroupoid,
    InfinityCategory,
    InfinityTopos,
    HomotopyType,
    PostnikovTower,

    // Fermionic / Sign problem
    GrassmannAlgebra,
    Nilpotency,
    Parity,
    SignTracking,
    FermionicComplex,
    BerezinIntegration,

    // Logic
    HeytingAlgebra,
    SubobjectClassifier,
    InternalLogic,
    Forcing,
    KripkeJoyal,

    // Type theory
    DependentTypes,
    LinearTypes,
    AffineTypes,
    ModalTypes,

    // Computation
    Codensity,
    CPS,
    FreeMonad,

    // SOT specific
    SingleObstructionTheory,
    TopologicalTearing,
    ObstructionClass,
    ComparisonLemma,

    // Meta
    ModuleManifest,
    CapabilityRegistry,
    SubstrateAwareness,
}

impl Concept {
    /// All concepts as a slice (for iteration).
    pub fn all() -> &'static [Concept] {
        use Concept::*;
        &[
            Monoid, Group, Ring, Field, Module, Algebra,
            Category, Functor, NaturalTransformation, Adjunction, Monad, Comonad, Kan, Yoneda, Profunctor,
            Topos, Presheaf, Sheaf, Sheafification, Site, Grothendieck, Descent, Stalks, EtaleSpace,
            ChainComplex, Differential, BoundaryOperator, Homology, Cohomology, CechCohomology, SpectralSequence,
            HomotopyGroup, FundamentalGroup, InfinityGroupoid, InfinityCategory, InfinityTopos, HomotopyType, PostnikovTower,
            GrassmannAlgebra, Nilpotency, Parity, SignTracking, FermionicComplex, BerezinIntegration,
            HeytingAlgebra, SubobjectClassifier, InternalLogic, Forcing, KripkeJoyal,
            DependentTypes, LinearTypes, AffineTypes, ModalTypes,
            Codensity, CPS, FreeMonad,
            SingleObstructionTheory, TopologicalTearing, ObstructionClass, ComparisonLemma,
            ModuleManifest, CapabilityRegistry, SubstrateAwareness,
        ]
    }

    /// Parse from string (case-insensitive).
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
            "singleobstructiontheory" | "single_obstruction_theory" | "sot" => Some(SingleObstructionTheory),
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

// ============================================================================
// 2. SUBSTRATE REQUIREMENTS
// ============================================================================

/// Rust substrate features that modules may require.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SubstrateFeature {
    /// Const generics (stable since Rust 1.51)
    ConstGenerics,
    /// Generic Associated Types (stable since Rust 1.65)
    GATs,
    /// Async traits (stable since Rust 1.75)
    AsyncTraits,
    /// Specialization (nightly only)
    Specialization,
    /// Const trait impls (nightly only)
    ConstTraitImpls,
    /// Generic const expressions (nightly only)
    GenericConstExprs,
}

impl SubstrateFeature {
    /// Is this feature available on stable Rust?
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

/// What cannot be expressed in the current substrate.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SubstrateLimit {
    /// Full dependent types (like Idris, Agda)
    DependentTypes,
    /// True higher-kinded types (beyond GATs)
    HigherKindedTypes,
    /// Universe polymorphism (Coq-style)
    UniversePolymorphism,
    /// Graded modal types (Granule-style)
    GradedModalTypes,
    /// Linear types (full, not just affine)
    LinearTypes,
}

impl SubstrateLimit {
    /// Description of what this prevents.
    pub fn impact(&self) -> &'static str {
        match self {
            SubstrateLimit::DependentTypes => "Cannot prove d² = 0 at compile time (only type-state encoding)",
            SubstrateLimit::HigherKindedTypes => "Cannot abstract over Functor itself",
            SubstrateLimit::UniversePolymorphism => "Cannot encode category of categories",
            SubstrateLimit::GradedModalTypes => "Cannot encode resource usage precisely",
            SubstrateLimit::LinearTypes => "Only affine (use-at-most-once), not linear (use-exactly-once)",
        }
    }
}

// ============================================================================
// 3. MODULE STATUS
// ============================================================================

/// Status of a catkit module.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ModuleStatus {
    /// Fully verified, stable, production-ready
    Crystallized,
    /// Work in progress, partially verified
    Goo,
    /// Broken, deprecated, or placeholder
    Coal,
    /// Disabled (commented out in mod.rs)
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

// ============================================================================
// 4. MODULE CAPABILITY
// ============================================================================

/// Capability declaration for a single catkit module.
#[derive(Debug, Clone)]
pub struct ModuleCapability {
    /// Module name (e.g., "grassmann_typed")
    pub name: String,
    /// Status
    pub status: ModuleStatus,
    /// Logic system (e.g., "Homotopy Type Theory")
    pub logic_system: String,
    /// Mathematical concepts this module expresses
    pub expresses: Vec<Concept>,
    /// Dependencies on other modules
    pub depends_on: Vec<String>,
    /// Required substrate features
    pub substrate_needs: Vec<SubstrateFeature>,
    /// Invariance level (Tier 0-5)
    pub invariance_level: u8,
    /// Associated bounty (if any)
    pub bounty: Option<String>,
}

impl ModuleCapability {
    /// Create a new capability declaration.
    pub fn new(name: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            status: ModuleStatus::Goo,
            logic_system: String::new(),
            expresses: Vec::new(),
            depends_on: Vec::new(),
            substrate_needs: Vec::new(),
            invariance_level: 0,
            bounty: None,
        }
    }

    /// Builder: set status.
    pub fn with_status(mut self, status: ModuleStatus) -> Self {
        self.status = status;
        self
    }

    /// Builder: set logic system.
    pub fn with_logic_system(mut self, system: impl Into<String>) -> Self {
        self.logic_system = system.into();
        self
    }

    /// Builder: add expressed concepts.
    pub fn expresses(mut self, concepts: impl IntoIterator<Item = Concept>) -> Self {
        self.expresses.extend(concepts);
        self
    }

    /// Builder: add dependencies.
    pub fn depends_on(mut self, deps: impl IntoIterator<Item = impl Into<String>>) -> Self {
        self.depends_on.extend(deps.into_iter().map(Into::into));
        self
    }

    /// Builder: add substrate needs.
    pub fn needs(mut self, features: impl IntoIterator<Item = SubstrateFeature>) -> Self {
        self.substrate_needs.extend(features);
        self
    }

    /// Check if this module can express a concept.
    pub fn can_express(&self, concept: Concept) -> bool {
        self.expresses.contains(&concept)
    }
}

// ============================================================================
// 5. CAPABILITY REGISTRY
// ============================================================================

/// The central registry of all catkit module capabilities.
///
/// This is what the Omega Engine queries to understand itself.
pub struct CapabilityRegistry {
    /// All registered modules
    modules: HashMap<String, ModuleCapability>,
    /// Index: concept → modules that express it
    concept_index: HashMap<Concept, Vec<String>>,
    /// Index: feature → modules that need it
    feature_index: HashMap<SubstrateFeature, Vec<String>>,
}

impl CapabilityRegistry {
    /// Create an empty registry.
    pub fn new() -> Self {
        Self {
            modules: HashMap::new(),
            concept_index: HashMap::new(),
            feature_index: HashMap::new(),
        }
    }

    /// Register a module capability.
    pub fn register(&mut self, cap: ModuleCapability) {
        // Update concept index
        for &concept in &cap.expresses {
            self.concept_index
                .entry(concept)
                .or_default()
                .push(cap.name.clone());
        }

        // Update feature index
        for &feature in &cap.substrate_needs {
            self.feature_index
                .entry(feature)
                .or_default()
                .push(cap.name.clone());
        }

        self.modules.insert(cap.name.clone(), cap);
    }

    /// Get a module by name.
    pub fn get(&self, name: &str) -> Option<&ModuleCapability> {
        self.modules.get(name)
    }

    /// Find modules that express a concept.
    pub fn find_by_concept(&self, concept: Concept) -> &[String] {
        self.concept_index.get(&concept).map(|v| v.as_slice()).unwrap_or(&[])
    }

    /// Find the best module for a set of concepts.
    pub fn find_best_match(&self, concepts: &[Concept]) -> Option<&ModuleCapability> {
        let mut best: Option<(&ModuleCapability, usize)> = None;

        for cap in self.modules.values() {
            let matches = concepts.iter().filter(|&&c| cap.can_express(c)).count();
            if matches > 0 {
                if best.map(|(_, count)| matches > count).unwrap_or(true) {
                    best = Some((cap, matches));
                }
            }
        }

        best.map(|(cap, _)| cap)
    }

    /// Check if a problem is expressible with current modules.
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

    /// Get all registered modules.
    pub fn all_modules(&self) -> impl Iterator<Item = &ModuleCapability> {
        self.modules.values()
    }

    /// Get count of modules.
    pub fn len(&self) -> usize {
        self.modules.len()
    }

    /// Is registry empty?
    pub fn is_empty(&self) -> bool {
        self.modules.is_empty()
    }

    /// Get all concepts the registry knows about.
    pub fn all_known_concepts(&self) -> HashSet<Concept> {
        self.concept_index.keys().copied().collect()
    }

    /// Consume registry and return all module capabilities.
    pub fn into_modules(self) -> impl Iterator<Item = ModuleCapability> {
        self.modules.into_values()
    }
}

impl Default for CapabilityRegistry {
    fn default() -> Self {
        Self::new()
    }
}

// ============================================================================
// 6. EXPRESSIBILITY RESULT
// ============================================================================

/// Result of checking if a problem is expressible.
#[derive(Debug, Clone)]
pub enum ExpressibilityResult {
    /// Can be expressed using the listed modules.
    Expressible { modules: Vec<String> },
    /// Cannot be expressed; these concepts are missing.
    NotExpressible { missing: Vec<Concept> },
    /// Requires substrate features not available.
    SubstrateLimit { limits: Vec<SubstrateLimit> },
    /// Needs code generation (no existing module, but expressible in principle).
    NeedsGeneration { template: String },
}

impl ExpressibilityResult {
    pub fn is_ok(&self) -> bool {
        matches!(self, ExpressibilityResult::Expressible { .. })
    }
}

// ============================================================================
// 7. STATIC MANIFEST (compile-time known modules)
// ============================================================================

/// Build the static manifest of known catkit modules.
///
/// This is the compile-time registry. For runtime discovery from YAML headers,
/// use the parser module.
pub fn build_static_manifest() -> CapabilityRegistry {
    use SubstrateFeature::*;
    // Note: NOT using `use Concept::*` to avoid shadowing the CapabilityRegistry struct

    let mut registry = CapabilityRegistry::new();

    // Core algebra
    registry.register(ModuleCapability::new("monoid")
        .with_status(ModuleStatus::Crystallized)
        .with_logic_system("Algebraic Structures")
        .expresses([Concept::Monoid]));

    registry.register(ModuleCapability::new("group")
        .with_status(ModuleStatus::Crystallized)
        .with_logic_system("Algebraic Structures")
        .expresses([Concept::Group])
        .depends_on(["monoid"]));

    // Category theory
    registry.register(ModuleCapability::new("category")
        .with_status(ModuleStatus::Crystallized)
        .with_logic_system("Category Theory")
        .expresses([Concept::Category]));

    registry.register(ModuleCapability::new("functor")
        .with_status(ModuleStatus::Crystallized)
        .with_logic_system("Category Theory")
        .expresses([Concept::Functor, Concept::NaturalTransformation])
        .depends_on(["category"])
        .needs([GATs]));

    registry.register(ModuleCapability::new("adjunction")
        .with_status(ModuleStatus::Crystallized)
        .with_logic_system("Category Theory")
        .expresses([Concept::Adjunction])
        .depends_on(["functor"]));

    registry.register(ModuleCapability::new("monad")
        .with_status(ModuleStatus::Crystallized)
        .with_logic_system("Category Theory")
        .expresses([Concept::Monad])
        .depends_on(["functor", "adjunction"]));

    registry.register(ModuleCapability::new("yoneda")
        .with_status(ModuleStatus::Crystallized)
        .with_logic_system("Category Theory")
        .expresses([Concept::Yoneda, Concept::Presheaf])
        .depends_on(["functor"]));

    registry.register(ModuleCapability::new("profunctor")
        .with_status(ModuleStatus::Crystallized)
        .with_logic_system("Category Theory")
        .expresses([Concept::Profunctor])
        .depends_on(["functor"]));

    // Topos theory
    registry.register(ModuleCapability::new("topos")
        .with_status(ModuleStatus::Crystallized)
        .with_logic_system("Topos Theory")
        .expresses([Concept::Topos, Concept::SubobjectClassifier])
        .depends_on(["presheaf"]));

    registry.register(ModuleCapability::new("presheaf")
        .with_status(ModuleStatus::Crystallized)
        .with_logic_system("Sheaf Theory")
        .expresses([Concept::Presheaf, Concept::Site])
        .depends_on(["functor"]));

    registry.register(ModuleCapability::new("sheafification")
        .with_status(ModuleStatus::Crystallized)
        .with_logic_system("Sheaf Theory")
        .expresses([Concept::Sheaf, Concept::Sheafification])
        .depends_on(["presheaf"]));

    registry.register(ModuleCapability::new("stalks")
        .with_status(ModuleStatus::Crystallized)
        .with_logic_system("Sheaf Theory")
        .expresses([Concept::Stalks, Concept::EtaleSpace])
        .depends_on(["presheaf"]));

    registry.register(ModuleCapability::new("grothendieck")
        .with_status(ModuleStatus::Crystallized)
        .with_logic_system("Category Theory")
        .expresses([Concept::Grothendieck])
        .depends_on(["functor"]));

    registry.register(ModuleCapability::new("descent")
        .with_status(ModuleStatus::Crystallized)
        .with_logic_system("Descent Theory")
        .expresses([Concept::Descent])
        .depends_on(["sheafification"]));

    // Homological algebra
    registry.register(ModuleCapability::new("chain_complex_typed")
        .with_status(ModuleStatus::Crystallized)
        .with_logic_system("Homological Algebra")
        .expresses([Concept::ChainComplex, Concept::Differential, Concept::BoundaryOperator, Concept::Homology])
        .needs([ConstGenerics]));

    registry.register(ModuleCapability::new("fermionic_complex")
        .with_status(ModuleStatus::Goo)
        .with_logic_system("Homological Algebra")
        .expresses([Concept::FermionicComplex, Concept::ChainComplex, Concept::Parity])
        .depends_on(["grassmann"]));

    // Homotopy theory
    registry.register(ModuleCapability::new("infinity_groupoid")
        .with_status(ModuleStatus::Crystallized)
        .with_logic_system("Homotopy Type Theory")
        .expresses([Concept::InfinityGroupoid, Concept::HomotopyGroup, Concept::PostnikovTower, Concept::HomotopyType])
        .depends_on(["presheaf"]));

    // Grassmann algebra
    registry.register(ModuleCapability::new("grassmann")
        .with_status(ModuleStatus::Goo)
        .with_logic_system("Super Mathematics")
        .expresses([Concept::GrassmannAlgebra, Concept::Parity, Concept::BerezinIntegration]));

    registry.register(ModuleCapability::new("grassmann_typed")
        .with_status(ModuleStatus::Crystallized)
        .with_logic_system("Type-State Grassmann Algebra")
        .expresses([Concept::GrassmannAlgebra, Concept::Nilpotency, Concept::AffineTypes])
        .depends_on(["grassmann"])
        .needs([ConstGenerics]));

    // Logic
    registry.register(ModuleCapability::new("heyting")
        .with_status(ModuleStatus::Crystallized)
        .with_logic_system("Intuitionistic Logic")
        .expresses([Concept::HeytingAlgebra]));

    registry.register(ModuleCapability::new("internal_logic")
        .with_status(ModuleStatus::Crystallized)
        .with_logic_system("Kripke-Joyal Forcing")
        .expresses([Concept::InternalLogic, Concept::Forcing, Concept::KripkeJoyal])
        .depends_on(["topos", "heyting"]));

    // SOT specific
    registry.register(ModuleCapability::new("single_obstruction")
        .with_status(ModuleStatus::Crystallized)
        .with_logic_system("Single Obstruction Theory")
        .expresses([Concept::SingleObstructionTheory, Concept::TopologicalTearing, Concept::ObstructionClass])
        .depends_on(["sheafification", "cohomology"]));

    registry.register(ModuleCapability::new("comparison")
        .with_status(ModuleStatus::Crystallized)
        .with_logic_system("Site Comparison")
        .expresses([Concept::ComparisonLemma, Concept::Site])
        .depends_on(["presheaf"]));

    // Computation
    registry.register(ModuleCapability::new("codensity")
        .with_status(ModuleStatus::Crystallized)
        .with_logic_system("Categorical Computation")
        .expresses([Concept::Codensity, Concept::CPS])
        .depends_on(["monad"]));

    // Meta
    registry.register(ModuleCapability::new("manifest")
        .with_status(ModuleStatus::Crystallized)
        .with_logic_system("Autopoietic Self-Description")
        .expresses([Concept::ModuleManifest, Concept::CapabilityRegistry, Concept::SubstrateAwareness]));

    // Substrate awareness
    registry.register(ModuleCapability::new("substrate")
        .with_status(ModuleStatus::Goo)
        .with_logic_system("Substrate Architecture")
        .expresses([Concept::SubstrateAwareness]));

    registry
}

// ============================================================================
// 8. YAML HEADER PARSER
// ============================================================================

/// Parsed YAML header from a Rust source file.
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
    pub bounty: Option<String>,
}

impl YamlHeader {
    /// Parse YAML header from Rust source content.
    ///
    /// Expects format:
    /// ```text
    /// //! --- yaml
    /// //! title: module_name
    /// //! status: Crystallized
    /// //! expresses: [Concept1, Concept2]
    /// //! ---
    /// ```
    pub fn parse(content: &str) -> Option<Self> {
        let mut header = YamlHeader::default();
        let mut in_yaml = false;

        for line in content.lines() {
            let trimmed = line.trim();

            // Check for YAML start/end markers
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

            // Strip doc comment prefix
            let yaml_line = if trimmed.starts_with("//!") {
                trimmed[3..].trim()
            } else {
                continue;
            };

            // Parse key: value
            if let Some(colon_pos) = yaml_line.find(':') {
                let key = yaml_line[..colon_pos].trim();
                let value = yaml_line[colon_pos + 1..].trim();

                match key {
                    "title" => header.title = value.to_string(),
                    "file_name" => header.file_name = value.to_string(),
                    "file_location" => header.file_location = value.to_string(),
                    "status" => header.status = value.to_string(),
                    "invariance_level" => {
                        // Parse "Tier N" or just "N"
                        let num_part = value.replace("Tier", "").trim().to_string();
                        header.invariance_level = num_part.parse().ok();
                    }
                    "logic_system" => header.logic_system = value.to_string(),
                    "substrate" => header.substrate = value.to_string(),
                    "expresses" => header.expresses = Self::parse_list(value),
                    "substrate_needs" => header.substrate_needs = Self::parse_list(value),
                    "depends_on" => header.depends_on = Self::parse_list(value),
                    "bounty" => header.bounty = Some(value.to_string()),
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

    /// Parse a YAML list like `[Item1, Item2, Item3]` or empty `[]`.
    fn parse_list(s: &str) -> Vec<String> {
        let trimmed = s.trim();
        if trimmed == "[]" {
            return Vec::new();
        }

        // Remove brackets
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

    /// Convert to ModuleCapability.
    pub fn to_capability(&self) -> ModuleCapability {
        let mut cap = ModuleCapability::new(&self.title)
            .with_status(ModuleStatus::from_str(&self.status))
            .with_logic_system(&self.logic_system);

        // Parse concepts
        let concepts: Vec<Concept> = self.expresses
            .iter()
            .filter_map(|s| Concept::from_str(s))
            .collect();
        cap = cap.expresses(concepts);

        // Parse substrate needs
        let features: Vec<SubstrateFeature> = self.substrate_needs
            .iter()
            .filter_map(|s| match s.to_lowercase().as_str() {
                "constgenerics" | "const_generics" => Some(SubstrateFeature::ConstGenerics),
                "gats" => Some(SubstrateFeature::GATs),
                "asynctraits" | "async_traits" => Some(SubstrateFeature::AsyncTraits),
                "specialization" => Some(SubstrateFeature::Specialization),
                "consttraitimpls" | "const_trait_impls" => Some(SubstrateFeature::ConstTraitImpls),
                "genericconstexprs" | "generic_const_exprs" => Some(SubstrateFeature::GenericConstExprs),
                _ => None,
            })
            .collect();
        cap = cap.needs(features);

        // Set dependencies
        cap = cap.depends_on(self.depends_on.iter().cloned());

        // Set invariance level
        if let Some(level) = self.invariance_level {
            cap.invariance_level = level;
        }

        // Set bounty
        cap.bounty = self.bounty.clone();

        cap
    }
}

/// Build a registry by parsing YAML headers from module source files.
///
/// This enables runtime introspection without manual registration.
/// Pass a list of (module_name, source_content) pairs.
pub fn build_dynamic_manifest(sources: &[(&str, &str)]) -> CapabilityRegistry {
    let mut registry = CapabilityRegistry::new();

    for (name, content) in sources {
        if let Some(header) = YamlHeader::parse(content) {
            let mut cap = header.to_capability();
            // Override name if different from header title
            if cap.name.is_empty() {
                cap.name = name.to_string();
            }
            registry.register(cap);
        }
    }

    registry
}

/// Merge static and dynamic manifests.
///
/// Dynamic entries override static ones with the same name.
pub fn merge_manifests(
    static_manifest: CapabilityRegistry,
    dynamic_manifest: CapabilityRegistry,
) -> CapabilityRegistry {
    let mut merged = CapabilityRegistry::new();

    // Add static first
    for cap in static_manifest.into_modules() {
        merged.register(cap);
    }

    // Dynamic overrides
    for cap in dynamic_manifest.into_modules() {
        merged.register(cap);
    }

    merged
}

// ============================================================================
// TESTS
// ============================================================================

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
        assert!(grassmann_modules.contains(&"grassmann".to_string()) ||
                grassmann_modules.contains(&"grassmann_typed".to_string()));
    }

    #[test]
    fn test_expressibility_check() {
        let registry = build_static_manifest();

        // Should be expressible
        let result = registry.can_express_all(&[Concept::Functor, Concept::Monad]);
        assert!(result.is_ok());

        // DependentTypes is a substrate limit, not a concept we express
        // (we can only approximate it)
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
        // grassmann_typed should be the best match (has all three)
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
//! --- yaml
//! title: test_module
//! file_name: test_module.rs
//! status: Crystallized
//! invariance_level: Tier 3
//! logic_system: Category Theory
//! substrate: Rust
//! expresses: [Functor, Monad]
//! substrate_needs: [GATs]
//! ---
//!
//! Module documentation here.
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
//! --- yaml
//! title: grassmann_typed
//! status: Crystallized
//! logic_system: Type-State Grassmann
//! expresses: [GrassmannAlgebra, Nilpotency]
//! substrate_needs: [ConstGenerics]
//! depends_on: [grassmann]
//! ---
"#;

        let header = YamlHeader::parse(content).unwrap();
        let cap = header.to_capability();

        assert_eq!(cap.name, "grassmann_typed");
        assert_eq!(cap.status, ModuleStatus::Crystallized);
        assert!(cap.can_express(Concept::GrassmannAlgebra));
        assert!(cap.can_express(Concept::Nilpotency));
        assert!(cap.substrate_needs.contains(&SubstrateFeature::ConstGenerics));
        assert!(cap.depends_on.contains(&"grassmann".to_string()));
    }

    #[test]
    fn test_dynamic_manifest_build() {
        let sources = [
            ("mod_a", r#"
//! --- yaml
//! title: mod_a
//! status: Goo
//! expresses: [Category]
//! ---
"#),
            ("mod_b", r#"
//! --- yaml
//! title: mod_b
//! status: Crystallized
//! expresses: [Functor]
//! depends_on: [mod_a]
//! ---
"#),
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
//! --- yaml
//! title: minimal
//! status: Goo
//! expresses: []
//! substrate_needs: []
//! ---
"#;

        let header = YamlHeader::parse(content).unwrap();
        assert!(header.expresses.is_empty());
        assert!(header.substrate_needs.is_empty());
    }
}
// --- end source: omega_engine_v0/manifest.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__manifest.rs bytes=31843 sha256=f0fc5dc3964bc7babb6e8a1df34231a74d21bdba1e194f99ebbfdcf839029181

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__manifest.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__types__manifest.rs bytes=3365 sha256=1c229cb98894509adb608ce4a2407691c6707763322cd30fb03e9f1db5680e8e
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
// --- end source: omega_engine_v0.1.0__obstruction_engine__types__manifest.rs
