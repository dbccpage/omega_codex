// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__quip__basis.rs bytes=10547 sha256=8a229100dd59b6a1d3b04c53f0b79a430a2f0f81f795c101ff9555fbce6870e0
//! Fragment basis — the vectors of prompt Hilbert space.
//!
//! Each prompt fragment maps to one basis vector |i⟩.
//! The basis defines the dimension of the density matrix.

use crate::ascent::lambdas::l097::linear::Parity;
use serde::{Deserialize, Serialize};

// ============================================================================
// Fragment types
// ============================================================================

/// A single prompt fragment: one atomic piece of a composite prompt.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PromptFragment {
    /// Unique identifier within a basis.
    pub id: String,
    /// Functional category of this fragment.
    pub category: FragmentCategory,
    /// The actual prompt text.
    pub content: String,
    /// Hash of content for deduplication.
    pub content_hash: u64,
    /// Z2 parity for fermionic tracking.
    pub parity: Parity,
}

/// Functional and topical categories of prompt fragments.
///
/// These define the "basis directions" of prompt Hilbert space.
/// Instead of syntactic bigrams, the basis vectors represent semantic
/// directions and functional roles.
#[derive(Debug, Clone, Copy, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub enum FragmentCategory {
    /// Domain-specific marker (e.g., "You are analyzing a QFT problem").
    DomainMarker,
    /// Topical archetype (e.g., |physics⟩, |math⟩, |economics⟩).
    TopicalArchetype,
    /// Hard constraint (e.g., "You MUST preserve unitarity").
    Constraint,
    /// How the question is framed (e.g., "Derive step by step...").
    QuestionFraming,
    /// Epistemic directive (e.g., "Prefer silence over confident bullshit").
    EpistemicDirective,
    /// Anti-trap instruction (e.g., "Do NOT use fixed-node approximation").
    AntiTrap,
    /// Role assignment (e.g., "Act as a mathematical physicist").
    RoleAssignment,
}

// ============================================================================
// Fragment Basis
// ============================================================================

/// A basis of prompt fragments spanning the prompt Hilbert space.
///
/// The basis defines the dimension of the density matrix. Each fragment
/// maps to one basis vector |i⟩. Correlation priors encode known
/// dependencies between fragments.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FragmentBasis {
    /// The ordered set of fragments (index = basis vector index).
    pub fragments: Vec<PromptFragment>,
    /// Prior correlations between fragment pairs: (i,j) → correlation in [-1, 1].
    /// Positive = tend to co-occur, negative = mutually exclusive.
    pub correlation_priors: std::collections::HashMap<(usize, usize), f64>,
}

impl FragmentBasis {
    /// Number of fragments (= Hilbert space dimension).
    pub fn dim(&self) -> usize {
        self.fragments.len()
    }

    /// Create a basis with no correlation priors.
    pub fn new(fragments: Vec<PromptFragment>) -> Self {
        Self {
            fragments,
            correlation_priors: std::collections::HashMap::new(),
        }
    }

    /// Create a basis with correlation priors.
    pub fn with_priors(
        fragments: Vec<PromptFragment>,
        priors: std::collections::HashMap<(usize, usize), f64>,
    ) -> Self {
        Self {
            fragments,
            correlation_priors: priors,
        }
    }
}

// ============================================================================
// Prompt Realization — a measurement outcome
// ============================================================================

/// The result of measuring a QuipState: a concrete prompt selection.
///
/// Born rule sampling from the diagonal of the density matrix determines
/// which fragments are included. This IS the collapse.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PromptRealization {
    /// Indices of fragments selected by measurement.
    pub included_fragments: Vec<usize>,
    /// Entropy at the moment of measurement.
    pub entropy_at_measurement: f64,
    /// Monotonically increasing measurement counter.
    pub measurement_id: u64,
}

impl PromptRealization {
    /// Render the realization as a concatenated prompt string.
    pub fn render(&self, basis: &FragmentBasis) -> String {
        self.included_fragments
            .iter()
            .filter_map(|&idx| basis.fragments.get(idx))
            .map(|f| f.content.as_str())
            .collect::<Vec<_>>()
            .join("\n\n")
    }
}

// ============================================================================
// Morphism → FragmentBasis builder
// ============================================================================

/// Build a `FragmentBasis` from a `PromptMorphism`'s structural fields.
///
/// Maps morphism metadata to prompt fragments so QUIP can operate on any
/// morphism without manual basis construction. Returns `None` if fewer than
/// 2 fragments can be extracted. Caps at 32 fragments.
pub fn fragment_basis_from_morphism(
    morphism: &crate::omega_engine::omega_engine_morphism::PromptMorphism,
) -> Option<FragmentBasis> {
    use crate::ascent::lambdas::l097::linear::Parity;
    use std::collections::HashSet;
    use std::hash::{Hash, Hasher};

    let mut fragments: Vec<PromptFragment> = Vec::new();
    let mut seen_hashes: HashSet<u64> = HashSet::new();
    let cap = 32usize;

    let mut push = |id: String, cat: FragmentCategory, content: String| {
        if fragments.len() >= cap {
            return;
        }
        let hash = {
            let mut h = std::collections::hash_map::DefaultHasher::new();
            content.hash(&mut h);
            h.finish()
        };
        if seen_hashes.insert(hash) {
            fragments.push(PromptFragment {
                id,
                category: cat,
                content,
                content_hash: hash,
                parity: Parity::Even,
            });
        }
    };

    // 1. Domain → DomainMarker + TopicalArchetype
    let domain_str = morphism.domain.source_object();
    push(
        "domain".into(),
        FragmentCategory::DomainMarker,
        format!("Domain: {}", domain_str),
    );

    let archetype = if domain_str.to_lowercase().contains("phys") {
        Some(("physics", "Intrinsic Physics Archetype"))
    } else if domain_str.to_lowercase().contains("math") {
        Some(("math", "Intrinsic Mathematical Archetype"))
    } else if domain_str.to_lowercase().contains("econ")
        || domain_str.to_lowercase().contains("market")
    {
        Some(("economics", "Intrinsic Economic Archetype"))
    } else {
        None
    };

    if let Some((id, desc)) = archetype {
        push(
            format!("archetype_{}", id),
            FragmentCategory::TopicalArchetype,
            format!("|{}⟩: {}", id, desc),
        );
    }

    // 2. SolutionShape → QuestionFraming
    let shape_str = morphism.solution_shape.target_object();
    push(
        "shape".into(),
        FragmentCategory::QuestionFraming,
        format!("Solution shape: {}", shape_str),
    );

    // 3. Top 2 epistemic priorities → EpistemicDirective
    {
        let mut __iter = (morphism.priority_order.iter().take(2).enumerate()).into_iter();
        loop {
            match __iter.next() {
                Some((i, priority)) => {
                    push(
                        format!("priority_{}", i),
                        FragmentCategory::EpistemicDirective,
                        format!("Epistemic priority: {:?}", priority),
                    );
                }
                None => break,
            }
        }
    }

    // 4. Active antibodies → mandatory_outputs as Constraint
    {
        let mut __iter = (morphism.active_antibodies.iter().enumerate()).into_iter();
        loop {
            match __iter.next() {
                Some((ab_idx, antibody)) => {
                    {
                        let mut __iter =
                            (antibody.mandatory_outputs.iter().enumerate()).into_iter();
                        loop {
                            match __iter.next() {
                                Some((mo_idx, output)) => {
                                    push(
                                        format!("constraint_{}_{}", ab_idx, mo_idx),
                                        FragmentCategory::Constraint,
                                        format!("REQUIRED: {}", output),
                                    );
                                }
                                None => break,
                            }
                        }
                    }

                    // 5. Active antibodies → additional_detectors as AntiTrap
                    {
                        let mut __iter =
                            (antibody.additional_detectors.iter().enumerate()).into_iter();
                        loop {
                            match __iter.next() {
                                Some((det_idx, detector)) => {
                                    push(
                                        format!("antitrap_ab_{}_{}", ab_idx, det_idx),
                                        FragmentCategory::AntiTrap,
                                        format!("ANTI-TRAP: {:?}", detector),
                                    );
                                }
                                None => break,
                            }
                        }
                    }
                }
                None => break,
            }
        }
    }

    // 6. Top 3 trap detectors → AntiTrap
    {
        let mut __iter = (morphism.trap_detectors.iter().take(3).enumerate()).into_iter();
        loop {
            match __iter.next() {
                Some((i, detector)) => {
                    push(
                        format!("trap_{}", i),
                        FragmentCategory::AntiTrap,
                        format!("Trap detector: {:?}", detector),
                    );
                }
                None => break,
            }
        }
    }

    if fragments.len() < 2 {
        return None;
    }

    Some(FragmentBasis::new(fragments))
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__quip__basis.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__basis.rs bytes=6846 sha256=10b7e6052aa40f9dac78396ec6dd6cb0f74c74d9be1d385073f521d7e345f043

use crate::ascent::lambdas::l097::linear::Parity;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PromptFragment {
    pub id: String,
    pub category: FragmentCategory,
    pub content: String,
    pub content_hash: u64,
    pub parity: Parity,
}

#[derive(Debug, Clone, Copy, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub enum FragmentCategory {
    DomainMarker,
    TopicalArchetype,
    Constraint,
    QuestionFraming,
    EpistemicDirective,
    AntiTrap,
    RoleAssignment,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FragmentBasis {
    pub fragments: Vec<PromptFragment>,
    pub correlation_priors: std::collections::HashMap<(usize, usize), f64>,
}

impl FragmentBasis {
    pub fn dim(&self) -> usize {
        self.fragments.len()
    }

    pub fn new(fragments: Vec<PromptFragment>) -> Self {
        Self {
            fragments,
            correlation_priors: std::collections::HashMap::new(),
        }
    }

    pub fn with_priors(
        fragments: Vec<PromptFragment>,
        priors: std::collections::HashMap<(usize, usize), f64>,
    ) -> Self {
        Self {
            fragments,
            correlation_priors: priors,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PromptRealization {
    pub included_fragments: Vec<usize>,
    pub entropy_at_measurement: f64,
    pub measurement_id: u64,
}

impl PromptRealization {
    pub fn render(&self, basis: &FragmentBasis) -> String {
        self.included_fragments
            .iter()
            .filter_map(|&idx| basis.fragments.get(idx))
            .map(|f| f.content.as_str())
            .collect::<Vec<_>>()
            .join("\n\n")
    }
}

pub fn fragment_basis_from_morphism(
    morphism: &crate::omega_engine::omega_engine_morphism::PromptMorphism,
) -> Option<FragmentBasis> {
    use crate::ascent::lambdas::l097::linear::Parity;
    use std::collections::HashSet;
    use std::hash::{Hash, Hasher};

    let mut fragments: Vec<PromptFragment> = Vec::new();
    let mut seen_hashes: HashSet<u64> = HashSet::new();
    let cap = 32usize;

    let mut push = |id: String, cat: FragmentCategory, content: String| {
        if fragments.len() >= cap {
            return;
        }
        let hash = {
            let mut h = std::collections::hash_map::DefaultHasher::new();
            content.hash(&mut h);
            h.finish()
        };
        if seen_hashes.insert(hash) {
            fragments.push(PromptFragment {
                id,
                category: cat,
                content,
                content_hash: hash,
                parity: Parity::Even,
            });
        }
    };

    let domain_str = morphism.domain.source_object();
    push(
        "domain".into(),
        FragmentCategory::DomainMarker,
        format!("Domain: {}", domain_str),
    );

    let archetype = if domain_str.to_lowercase().contains("phys") {
        Some(("physics", "Intrinsic Physics Archetype"))
    } else if domain_str.to_lowercase().contains("math") {
        Some(("math", "Intrinsic Mathematical Archetype"))
    } else if domain_str.to_lowercase().contains("econ")
        || domain_str.to_lowercase().contains("market")
    {
        Some(("economics", "Intrinsic Economic Archetype"))
    } else {
        None
    };

    if let Some((id, desc)) = archetype {
        push(
            format!("archetype_{}", id),
            FragmentCategory::TopicalArchetype,
            format!("|{}⟩: {}", id, desc),
        );
    }

    let shape_str = morphism.solution_shape.target_object();
    push(
        "shape".into(),
        FragmentCategory::QuestionFraming,
        format!("Solution shape: {}", shape_str),
    );

    {
        let mut __iter = (morphism.priority_order.iter().take(2).enumerate()).into_iter();
        loop {
            match __iter.next() {
                Some((i, priority)) => {
                    push(
                        format!("priority_{}", i),
                        FragmentCategory::EpistemicDirective,
                        format!("Epistemic priority: {:?}", priority),
                    );
                }
                None => break,
            }
        }
    }

    {
        let mut __iter = (morphism.active_antibodies.iter().enumerate()).into_iter();
        loop {
            match __iter.next() {
                Some((ab_idx, antibody)) => {
                    {
                        let mut __iter =
                            (antibody.mandatory_outputs.iter().enumerate()).into_iter();
                        loop {
                            match __iter.next() {
                                Some((mo_idx, output)) => {
                                    push(
                                        format!("constraint_{}_{}", ab_idx, mo_idx),
                                        FragmentCategory::Constraint,
                                        format!("REQUIRED: {}", output),
                                    );
                                }
                                None => break,
                            }
                        }
                    }

                    {
                        let mut __iter =
                            (antibody.additional_detectors.iter().enumerate()).into_iter();
                        loop {
                            match __iter.next() {
                                Some((det_idx, detector)) => {
                                    push(
                                        format!("antitrap_ab_{}_{}", ab_idx, det_idx),
                                        FragmentCategory::AntiTrap,
                                        format!("ANTI-TRAP: {:?}", detector),
                                    );
                                }
                                None => break,
                            }
                        }
                    }
                }
                None => break,
            }
        }
    }

    {
        let mut __iter = (morphism.trap_detectors.iter().take(3).enumerate()).into_iter();
        loop {
            match __iter.next() {
                Some((i, detector)) => {
                    push(
                        format!("trap_{}", i),
                        FragmentCategory::AntiTrap,
                        format!("Trap detector: {:?}", detector),
                    );
                }
                None => break,
            }
        }
    }

    if fragments.len() < 2 {
        return None;
    }

    Some(FragmentBasis::new(fragments))
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__basis.rs
