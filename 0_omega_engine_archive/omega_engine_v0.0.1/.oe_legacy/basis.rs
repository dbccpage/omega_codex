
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
