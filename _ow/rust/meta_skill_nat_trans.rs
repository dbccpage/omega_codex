// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l161__meta_skill_nat_trans.rs bytes=12695 sha256=76aa20fef5c29fc5e4a6479b19314cc958e948023a5547bfe6b0d653d56bff1b
//! --- yaml
//! title: meta_skill_nat_trans
//! file_name: meta_skill_nat_trans.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l161/meta_skill_nat_trans.rs
//! lambda: L161
//! tower_address: ascent/lambdas/l161/meta_skill_nat_trans.rs
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! content_hash: 359fea1e6aa0a011bb8efc2319fe9f0c640c7cfc52cd9d592b1d81dea6ca2d29
//! version: 2
//! ---
//!
//! # Meta-Skill Natural Transformations
//!
//! Meta-skills (autoskill, cartographer, review-skills) are natural
//! transformations `η: F => G` between family functors.
//!
//! A naturality square commutes when:
//! ```text
//!     η_c
//! F(c) -----> G(c)
//!  |            |
//!  | F(rule)    | G(rule)
//!  v            v
//! F(c') ----> G(c')
//!     η_c'
//! ```
//!
//! Each component η_c at constraint c is a concrete Skill morphism
//! (the correction to apply).

use std::collections::HashMap;

use crate::ascent::lambdas::l161::agent_functor::Skill;
use crate::ascent::lambdas::l161::family_category::FamilyFunctor;

// ---------------------------------------------------------------------------
// 1. MetaSkillNatTrans — Natural transformation between family functors
// ---------------------------------------------------------------------------

/// A meta-skill natural transformation η: F => G.
///
/// The source and target are family functors. Each component maps
/// a constraint to the skill correction that should be applied.
#[derive(Debug)]
pub struct MetaSkillNatTrans {
    /// Unique identifier (e.g. "autoskill", "review-skills")
    pub id: String,
    /// Source family ID
    pub source_family: String,
    /// Target family ID
    pub target_family: String,
    /// Components: constraint_id -> Skill (the correction morphism)
    pub components: HashMap<String, Skill>,
    /// Link to K09NaturalTransformation kernel type-state
    pub kernel_nat_trans_id: u128,
}

impl MetaSkillNatTrans {
    pub fn new(
        id: &str,
        source_family: &str,
        target_family: &str,
        kernel_nat_trans_id: u128,
    ) -> Self {
        Self {
            id: id.to_string(),
            source_family: source_family.to_string(),
            target_family: target_family.to_string(),
            components: HashMap::new(),
            kernel_nat_trans_id,
        }
    }

    /// Add a component at a constraint.
    pub fn add_component(&mut self, constraint_id: &str, skill: Skill) {
        self.components.insert(constraint_id.to_string(), skill);
    }

    /// Get the component skill at a constraint.
    pub fn component_at(&self, constraint_id: &str) -> Option<&Skill> {
        self.components.get(constraint_id)
    }

    /// Check if a naturality square commutes for a given constraint pair.
    ///
    /// For naturality to hold:
    ///   η_target ∘ F(rule) = G(rule) ∘ η_source
    ///
    /// Since we can't execute skills at compile time, we check structural
    /// consistency: both source and target constraints have components,
    /// and the skill types are compatible.
    pub fn verify_naturality(
        &self,
        source_constraint: &str,
        target_constraint: &str,
        source_functor: &FamilyFunctor,
        target_functor: &FamilyFunctor,
    ) -> NaturalityResult {
        let has_source_component = self.components.contains_key(source_constraint);
        let has_target_component = self.components.contains_key(target_constraint);

        // Check that both constraints exist in their respective families
        let source_in_family = source_functor
            .family
            .constraints
            .iter()
            .any(|c| c.id == source_constraint);
        let target_in_family = target_functor
            .family
            .constraints
            .iter()
            .any(|c| c.id == target_constraint);

        if !source_in_family || !target_in_family {
            return NaturalityResult::ConstraintMissing {
                source_missing: !source_in_family,
                target_missing: !target_in_family,
            };
        }

        if !has_source_component || !has_target_component {
            return NaturalityResult::ComponentMissing {
                source_missing: !has_source_component,
                target_missing: !has_target_component,
            };
        }

        // Structural check: source and target components should have
        // compatible capability domains
        let source_comp = &self.components[source_constraint];
        let target_comp = &self.components[target_constraint];

        if source_comp.target_capability.domain == target_comp.source_capability.domain {
            NaturalityResult::Commutes
        } else {
            NaturalityResult::TypeMismatch {
                expected: source_comp.target_capability.domain.clone(),
                actual: target_comp.source_capability.domain.clone(),
            }
        }
    }

    /// Verify naturality for all constraint pairs in the transformation.
    pub fn verify_all_naturality(
        &self,
        source_functor: &FamilyFunctor,
        target_functor: &FamilyFunctor,
    ) -> Vec<(String, NaturalityResult)> {
        let mut results = Vec::new();

        for constraint_id in self.components.keys() {
            let result = self.verify_naturality(
                constraint_id,
                constraint_id,
                source_functor,
                target_functor,
            );
            results.push((constraint_id.clone(), result));
        }

        results
    }

    /// Count how many naturality squares commute.
    pub fn commuting_count(
        &self,
        source_functor: &FamilyFunctor,
        target_functor: &FamilyFunctor,
    ) -> (usize, usize) {
        let results = self.verify_all_naturality(source_functor, target_functor);
        let commuting = results
            .iter()
            .filter(|(_, r)| matches!(r, NaturalityResult::Commutes))
            .count();
        (commuting, results.len())
    }
}

/// Result of a naturality check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NaturalityResult {
    /// The naturality square commutes.
    Commutes,
    /// A constraint is missing from one of the families.
    ConstraintMissing {
        source_missing: bool,
        target_missing: bool,
    },
    /// A component is missing for one of the constraints.
    ComponentMissing {
        source_missing: bool,
        target_missing: bool,
    },
    /// Type mismatch between component domains.
    TypeMismatch { expected: String, actual: String },
}

// ---------------------------------------------------------------------------
// 2. MetaTransEngine — Propagation computation engine
// ---------------------------------------------------------------------------

/// Engine for computing cross-family natural transformations from corrections.
///
/// When autoskill detects a correction to `lint` (member of `code-quality`):
/// 1. METATRANS looks up: lint ∈ {code-quality, code-generation}
/// 2. For each family F, computes η: F_lint => F_target
/// 3. Each component is a concrete Skill morphism (the correction to apply)
pub struct MetaTransEngine;

impl MetaTransEngine {
    /// Given a correction to a skill, compute the propagation targets
    /// and generate natural transformation components.
    pub fn propagate_correction(
        skill_id: &str,
        correction: &Skill,
        families: &HashMap<String, FamilyFunctor>,
    ) -> Vec<PropagationTarget> {
        let mut targets = Vec::new();

        for (family_id, functor) in families {
            if !functor.family.contains_active(skill_id) {
                continue;
            }

            let family_targets = functor.get_propagation_targets(skill_id);
            for target_skill in family_targets {
                targets.push(PropagationTarget {
                    family_id: family_id.clone(),
                    source_skill: skill_id.to_string(),
                    target_skill,
                    correction_id: correction.meta.id.clone(),
                });
            }
        }

        targets
    }

    /// Build a MetaSkillNatTrans from a set of propagation targets.
    pub fn build_nat_trans(
        id: &str,
        source_family: &str,
        target_family: &str,
        correction: &Skill,
        shared_constraints: &[String],
    ) -> MetaSkillNatTrans {
        let mut nat_trans = MetaSkillNatTrans::new(id, source_family, target_family, 0);

        // Each shared constraint gets the correction as its component
        for constraint_id in shared_constraints {
            nat_trans.add_component(constraint_id, correction.clone());
        }

        nat_trans
    }
}

/// A computed propagation target.
#[derive(Debug, Clone)]
pub struct PropagationTarget {
    pub family_id: String,
    pub source_skill: String,
    pub target_skill: String,
    pub correction_id: String,
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l161::agent_functor::Capability;
    use crate::ascent::lambdas::l161::family_category::{
        Constraint, FamilyMember, PropagationRule, Severity, SkillFamily,
    };

    fn make_test_family(id: &str, members: &[&str], constraints: &[&str]) -> SkillFamily {
        let mut family = SkillFamily::new(id, &format!("Test family {}", id));
        for m in members {
            family.members.push(FamilyMember::active(m));
        }
        for c in constraints {
            family
                .constraints
                .push(Constraint::new(c, c, Severity::Medium));
        }
        family.propagation_rules.push(PropagationRule::new(
            "test_pattern",
            "test example",
            vec!["All members".to_string()],
        ));
        family
    }

    fn make_test_skill(id: &str, domain: &str) -> Skill {
        use crate::ascent::lambdas::l161::structcat::MorphismKind;
        Skill::new_prompt(
            id,
            id,
            Capability::new(&format!("{}_src", id), id, domain, 3),
            Capability::new(&format!("{}_tgt", id), id, domain, 3),
            "test prompt",
        )
    }

    #[test]
    fn test_meta_skill_nat_trans_creation() {
        let nt = MetaSkillNatTrans::new("autoskill", "code-quality", "code-generation", 42);
        assert_eq!(nt.id, "autoskill");
        assert_eq!(nt.source_family, "code-quality");
        assert_eq!(nt.target_family, "code-generation");
        assert!(nt.components.is_empty());
    }

    #[test]
    fn test_add_component() {
        let mut nt = MetaSkillNatTrans::new("autoskill", "code-quality", "testing", 42);
        let skill = make_test_skill("lint-fix", "code-quality");
        nt.add_component("severity_thresholds", skill);

        assert!(nt.component_at("severity_thresholds").is_some());
        assert!(nt.component_at("nonexistent").is_none());
    }

    #[test]
    fn test_propagation_targets() {
        let mut families = HashMap::new();

        let cq = make_test_family(
            "code-quality",
            &["lint", "code-review", "run-tests"],
            &["sev"],
        );
        families.insert("code-quality".to_string(), FamilyFunctor::from_family(cq));

        let cg = make_test_family("code-generation", &["lint", "fastapi", "react"], &["types"]);
        families.insert(
            "code-generation".to_string(),
            FamilyFunctor::from_family(cg),
        );

        let correction = make_test_skill("lint-fix", "general");
        let targets = MetaTransEngine::propagate_correction("lint", &correction, &families);

        // lint is in both families, so targets should include members from both
        let target_skills: Vec<&str> = targets.iter().map(|t| t.target_skill.as_str()).collect();
        assert!(target_skills.contains(&"code-review"));
        assert!(target_skills.contains(&"run-tests"));
        assert!(target_skills.contains(&"fastapi"));
        assert!(target_skills.contains(&"react"));
        assert!(!target_skills.contains(&"lint")); // source excluded
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l161__meta_skill_nat_trans.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__meta_skill_nat_trans.rs bytes=8836 sha256=253ad50a34908f709c25d1426e3a876bc824124b83caf661765fd8ae44750634

use std::collections::HashMap;

use crate::ascent::lambdas::l161::agent_functor::Skill;
use crate::ascent::lambdas::l161::family_category::FamilyFunctor;

#[derive(Debug)]
pub struct MetaSkillNatTrans {
    pub id: String,
    pub source_family: String,
    pub target_family: String,
    pub components: HashMap<String, Skill>,
    pub kernel_nat_trans_id: u128,
}

impl MetaSkillNatTrans {
    pub fn new(
        id: &str,
        source_family: &str,
        target_family: &str,
        kernel_nat_trans_id: u128,
    ) -> Self {
        Self {
            id: id.to_string(),
            source_family: source_family.to_string(),
            target_family: target_family.to_string(),
            components: HashMap::new(),
            kernel_nat_trans_id,
        }
    }

    pub fn add_component(&mut self, constraint_id: &str, skill: Skill) {
        self.components.insert(constraint_id.to_string(), skill);
    }

    pub fn component_at(&self, constraint_id: &str) -> Option<&Skill> {
        self.components.get(constraint_id)
    }

    pub fn verify_naturality(
        &self,
        source_constraint: &str,
        target_constraint: &str,
        source_functor: &FamilyFunctor,
        target_functor: &FamilyFunctor,
    ) -> NaturalityResult {
        let has_source_component = self.components.contains_key(source_constraint);
        let has_target_component = self.components.contains_key(target_constraint);

        let source_in_family = source_functor
            .family
            .constraints
            .iter()
            .any(|c| c.id == source_constraint);
        let target_in_family = target_functor
            .family
            .constraints
            .iter()
            .any(|c| c.id == target_constraint);

        if !source_in_family || !target_in_family {
            return NaturalityResult::ConstraintMissing {
                source_missing: !source_in_family,
                target_missing: !target_in_family,
            };
        }

        if !has_source_component || !has_target_component {
            return NaturalityResult::ComponentMissing {
                source_missing: !has_source_component,
                target_missing: !has_target_component,
            };
        }

        let source_comp = &self.components[source_constraint];
        let target_comp = &self.components[target_constraint];

        if source_comp.target_capability.domain == target_comp.source_capability.domain {
            NaturalityResult::Commutes
        } else {
            NaturalityResult::TypeMismatch {
                expected: source_comp.target_capability.domain.clone(),
                actual: target_comp.source_capability.domain.clone(),
            }
        }
    }

    pub fn verify_all_naturality(
        &self,
        source_functor: &FamilyFunctor,
        target_functor: &FamilyFunctor,
    ) -> Vec<(String, NaturalityResult)> {
        let mut results = Vec::new();

        for constraint_id in self.components.keys() {
            let result = self.verify_naturality(
                constraint_id,
                constraint_id,
                source_functor,
                target_functor,
            );
            results.push((constraint_id.clone(), result));
        }

        results
    }

    pub fn commuting_count(
        &self,
        source_functor: &FamilyFunctor,
        target_functor: &FamilyFunctor,
    ) -> (usize, usize) {
        let results = self.verify_all_naturality(source_functor, target_functor);
        let commuting = results
            .iter()
            .filter(|(_, r)| matches!(r, NaturalityResult::Commutes))
            .count();
        (commuting, results.len())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NaturalityResult {
    Commutes,
    ConstraintMissing {
        source_missing: bool,
        target_missing: bool,
    },
    ComponentMissing {
        source_missing: bool,
        target_missing: bool,
    },
    TypeMismatch { expected: String, actual: String },
}

pub struct MetaTransEngine;

impl MetaTransEngine {
    pub fn propagate_correction(
        skill_id: &str,
        correction: &Skill,
        families: &HashMap<String, FamilyFunctor>,
    ) -> Vec<PropagationTarget> {
        let mut targets = Vec::new();

        for (family_id, functor) in families {
            if !functor.family.contains_active(skill_id) {
                continue;
            }

            let family_targets = functor.get_propagation_targets(skill_id);
            for target_skill in family_targets {
                targets.push(PropagationTarget {
                    family_id: family_id.clone(),
                    source_skill: skill_id.to_string(),
                    target_skill,
                    correction_id: correction.meta.id.clone(),
                });
            }
        }

        targets
    }

    pub fn build_nat_trans(
        id: &str,
        source_family: &str,
        target_family: &str,
        correction: &Skill,
        shared_constraints: &[String],
    ) -> MetaSkillNatTrans {
        let mut nat_trans = MetaSkillNatTrans::new(id, source_family, target_family, 0);

        for constraint_id in shared_constraints {
            nat_trans.add_component(constraint_id, correction.clone());
        }

        nat_trans
    }
}

#[derive(Debug, Clone)]
pub struct PropagationTarget {
    pub family_id: String,
    pub source_skill: String,
    pub target_skill: String,
    pub correction_id: String,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l161::agent_functor::Capability;
    use crate::ascent::lambdas::l161::family_category::{
        Constraint, FamilyMember, PropagationRule, Severity, SkillFamily,
    };

    fn make_test_family(id: &str, members: &[&str], constraints: &[&str]) -> SkillFamily {
        let mut family = SkillFamily::new(id, &format!("Test family {}", id));
        for m in members {
            family.members.push(FamilyMember::active(m));
        }
        for c in constraints {
            family
                .constraints
                .push(Constraint::new(c, c, Severity::Medium));
        }
        family.propagation_rules.push(PropagationRule::new(
            "test_pattern",
            "test example",
            vec!["All members".to_string()],
        ));
        family
    }

    fn make_test_skill(id: &str, domain: &str) -> Skill {
        use crate::ascent::lambdas::l161::structcat::MorphismKind;
        Skill::new_prompt(
            id,
            id,
            Capability::new(&format!("{}_src", id), id, domain, 3),
            Capability::new(&format!("{}_tgt", id), id, domain, 3),
            "test prompt",
        )
    }

    #[test]
    fn test_meta_skill_nat_trans_creation() {
        let nt = MetaSkillNatTrans::new("autoskill", "code-quality", "code-generation", 42);
        assert_eq!(nt.id, "autoskill");
        assert_eq!(nt.source_family, "code-quality");
        assert_eq!(nt.target_family, "code-generation");
        assert!(nt.components.is_empty());
    }

    #[test]
    fn test_add_component() {
        let mut nt = MetaSkillNatTrans::new("autoskill", "code-quality", "testing", 42);
        let skill = make_test_skill("lint-fix", "code-quality");
        nt.add_component("severity_thresholds", skill);

        assert!(nt.component_at("severity_thresholds").is_some());
        assert!(nt.component_at("nonexistent").is_none());
    }

    #[test]
    fn test_propagation_targets() {
        let mut families = HashMap::new();

        let cq = make_test_family(
            "code-quality",
            &["lint", "code-review", "run-tests"],
            &["sev"],
        );
        families.insert("code-quality".to_string(), FamilyFunctor::from_family(cq));

        let cg = make_test_family("code-generation", &["lint", "fastapi", "react"], &["types"]);
        families.insert(
            "code-generation".to_string(),
            FamilyFunctor::from_family(cg),
        );

        let correction = make_test_skill("lint-fix", "general");
        let targets = MetaTransEngine::propagate_correction("lint", &correction, &families);

        let target_skills: Vec<&str> = targets.iter().map(|t| t.target_skill.as_str()).collect();
        assert!(target_skills.contains(&"code-review"));
        assert!(target_skills.contains(&"run-tests"));
        assert!(target_skills.contains(&"fastapi"));
        assert!(target_skills.contains(&"react"));
        assert!(!target_skills.contains(&"lint")); // source excluded
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__meta_skill_nat_trans.rs
