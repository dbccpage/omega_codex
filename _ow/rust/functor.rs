// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l020__functor.rs bytes=9985 sha256=b889f34be36890385c45e97b3c4c87244aba4ec1f9889b0fb272faec96b78f64
//! # Functor — The Structure-Preserving Map
//!
//! A functor `F : C → D` maps:
//! - Objects: `F(A)` for each object `A` in `C`
//! - Morphisms: `F(f) : F(A) → F(B)` for each `f : A → B` in `C`
//!
//! Two laws:
//! 1. Identity:    `F(id_A) = id_{F(A)}`
//! 2. Composition: `F(g ∘ f) = F(g) ∘ F(f)`
//!
//! In the Tower:
//! - Every Lambda IS a functor: it maps state-before to state-after
//!   while preserving algebraic structure.
//! - The U functor (l079) lifts source code to IR.
//! - The Hom functor maps objects to morphism sets.
//!
//! The Lambda layer (l079/functor_sem.rs) builds the GAT-based `Functor1`
//! trait (with higher-kinded `Wrap<A>`) on top of this ground definition.

use std::collections::BTreeMap;

// ─── Functor (finite, explicit) ──────────────────────────────────────

/// An explicit functor between finite categories.
///
/// Maps objects to objects and morphisms to morphisms.
/// This is the ontology-level record (data, not behavior).
/// The Lambda layer's `Functor1` trait (l079) handles the
/// higher-kinded type-level version.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FiniteFunctor {
    pub name: String,
    /// Object map: source object name → target object name
    pub object_map: BTreeMap<String, String>,
    /// Morphism map: source morphism name → target morphism name
    pub morphism_map: BTreeMap<String, String>,
}

impl FiniteFunctor {
    pub fn new(name: &str) -> Self {
        Self {
            name: name.into(),
            object_map: BTreeMap::new(),
            morphism_map: BTreeMap::new(),
        }
    }

    pub fn map_object(&mut self, src: &str, tgt: &str) {
        self.object_map.insert(src.into(), tgt.into());
    }

    pub fn map_morphism(&mut self, src: &str, tgt: &str) {
        self.morphism_map.insert(src.into(), tgt.into());
    }

    /// Apply the functor to an object name. Returns `None` if unmapped.
    pub fn on_object(&self, obj: &str) -> Option<&str> {
        self.object_map.get(obj).map(|s| s.as_str())
    }

    /// Apply the functor to a morphism name. Returns `None` if unmapped.
    pub fn on_morphism(&self, mor: &str) -> Option<&str> {
        self.morphism_map.get(mor).map(|s| s.as_str())
    }

    /// Identity functor on a set of objects.
    /// Maps every object and identity morphism to itself.
    pub fn identity(name: &str, objects: &[&str]) -> Self {
        let mut f = Self::new(name);
        for &obj in objects {
            f.map_object(obj, obj);
            let id_name = format!("id_{}", obj);
            f.map_morphism(&id_name, &id_name);
        }
        f
    }
}

// ─── Functor law checkers ────────────────────────────────────────────

/// Check the identity law: F(id_A) = id_{F(A)} for all objects A.
///
/// Returns a list of violations (empty = law satisfied).
pub fn check_identity_law(functor: &FiniteFunctor) -> Vec<String> {
    let mut violations = Vec::new();
    for (src_obj, tgt_obj) in &functor.object_map {
        let src_id = format!("id_{}", src_obj);
        let expected_tgt_id = format!("id_{}", tgt_obj);
        match functor.morphism_map.get(&src_id) {
            Some(mapped) if mapped == &expected_tgt_id => {} // OK
            Some(mapped) => {
                violations.push(format!(
                    "Identity law violated at {}: F(id_{}) = {} but expected {}",
                    src_obj, src_obj, mapped, expected_tgt_id
                ));
            }
            None => {
                violations.push(format!("Identity law: F(id_{}) not defined", src_obj));
            }
        }
    }
    violations
}

/// Check the composition law for an explicit composition table.
///
/// `compositions`: list of (f, g, g∘f) in the source category.
/// Verifies: F(g∘f) = F(g) ∘ F(f) (looked up via `target_compositions`).
pub fn check_composition_law(
    functor: &FiniteFunctor,
    source_compositions: &[(&str, &str, &str)], // (f, g, g∘f) in source
    target_compositions: &BTreeMap<(String, String), String>, // (f, g) → g∘f in target
) -> Vec<String> {
    let mut violations = Vec::new();
    for &(f, g, gf) in source_compositions {
        let f_img = match functor.on_morphism(f) {
            Some(v) => v.to_string(),
            None => continue,
        };
        let g_img = match functor.on_morphism(g) {
            Some(v) => v.to_string(),
            None => continue,
        };
        let gf_img = match functor.on_morphism(gf) {
            Some(v) => v.to_string(),
            None => continue,
        };

        // F(g) ∘ F(f) in target
        let key = (f_img.clone(), g_img.clone());
        match target_compositions.get(&key) {
            Some(composed) if *composed == gf_img => {} // OK
            Some(composed) => {
                violations.push(format!(
                    "Composition law violated: F({}∘{}) = {} but F({})∘F({}) = {}",
                    g, f, gf_img, g, f, composed
                ));
            }
            None => {
                violations.push(format!(
                    "Composition law: F({})∘F({}) = {}∘{} not in target composition table",
                    g, f, g_img, f_img
                ));
            }
        }
    }
    violations
}

// ─── Contravariant Functor ───────────────────────────────────────────

/// A contravariant functor reverses arrows: if `f : A → B` then `F(f) : F(B) → F(A)`.
///
/// The Hom functor `Hom(-, X)` is the canonical example.
/// Contravariance shows up in the Tower via presheaves (l079/presheaf.rs).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ContravariantFunctor {
    pub name: String,
    pub object_map: BTreeMap<String, String>,
    /// Morphism map: reverses direction.
    /// If source has `f : A → B`, this maps `f` to some `g : F(B) → F(A)`.
    pub morphism_map: BTreeMap<String, String>,
}

impl ContravariantFunctor {
    pub fn new(name: &str) -> Self {
        Self {
            name: name.into(),
            object_map: BTreeMap::new(),
            morphism_map: BTreeMap::new(),
        }
    }

    pub fn map_object(&mut self, src: &str, tgt: &str) {
        self.object_map.insert(src.into(), tgt.into());
    }

    pub fn map_morphism(&mut self, src: &str, tgt: &str) {
        self.morphism_map.insert(src.into(), tgt.into());
    }

    pub fn on_object(&self, obj: &str) -> Option<&str> {
        self.object_map.get(obj).map(|s| s.as_str())
    }

    pub fn on_morphism(&self, mor: &str) -> Option<&str> {
        self.morphism_map.get(mor).map(|s| s.as_str())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_identity_functor() {
        let f = FiniteFunctor::identity("Id", &["A", "B"]);
        assert_eq!(f.on_object("A"), Some("A"));
        assert_eq!(f.on_object("B"), Some("B"));
        assert_eq!(f.on_morphism("id_A"), Some("id_A"));
    }

    #[test]
    fn test_identity_law_passes_for_id_functor() {
        let f = FiniteFunctor::identity("Id", &["A", "B"]);
        let violations = check_identity_law(&f);
        assert!(
            violations.is_empty(),
            "Identity functor should satisfy identity law: {:?}",
            violations
        );
    }

    #[test]
    fn test_identity_law_fails_for_bad_functor() {
        let mut f = FiniteFunctor::new("Bad");
        f.map_object("A", "X");
        f.map_morphism("id_A", "not_id_X"); // Violates: F(id_A) ≠ id_{F(A)}
        let violations = check_identity_law(&f);
        assert_eq!(violations.len(), 1);
    }

    #[test]
    fn test_composition_law() {
        // Functor: {A,B,C} → {X,Y,Z}
        // f: A→B, g: B→C, g∘f: A→C
        // F(f): X→Y, F(g): Y→Z, F(g∘f): X→Z
        let mut functor = FiniteFunctor::new("F");
        functor.map_object("A", "X");
        functor.map_object("B", "Y");
        functor.map_object("C", "Z");
        functor.map_morphism("f", "Ff");
        functor.map_morphism("g", "Fg");
        functor.map_morphism("gf", "Fgf");

        // Target composition table: (Ff, Fg) → Fgf
        let target_comp: BTreeMap<(String, String), String> =
            [(("Ff".into(), "Fg".into()), "Fgf".into())]
                .into_iter()
                .collect();

        let violations = check_composition_law(&functor, &[("f", "g", "gf")], &target_comp);
        assert!(
            violations.is_empty(),
            "Should satisfy composition law: {:?}",
            violations
        );
    }

    #[test]
    fn test_composition_law_violation() {
        let mut functor = FiniteFunctor::new("Bad");
        functor.map_morphism("f", "Ff");
        functor.map_morphism("g", "Fg");
        functor.map_morphism("gf", "WRONG");

        let target_comp: BTreeMap<(String, String), String> =
            [(("Ff".into(), "Fg".into()), "RIGHT".into())]
                .into_iter()
                .collect();

        let violations = check_composition_law(&functor, &[("f", "g", "gf")], &target_comp);
        assert_eq!(violations.len(), 1);
    }

    #[test]
    fn test_contravariant_functor() {
        let mut cf = ContravariantFunctor::new("Hom(-,X)");
        cf.map_object("A", "Hom(A,X)");
        cf.map_object("B", "Hom(B,X)");
        // f: A→B maps contravariantly to f*: Hom(B,X)→Hom(A,X)
        cf.map_morphism("f", "f_star");
        assert_eq!(cf.on_object("A"), Some("Hom(A,X)"));
        assert_eq!(cf.on_morphism("f"), Some("f_star"));
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l020__functor.rs
// --- begin source: omega_engine_v0/functor.rs bytes=2435 sha256=33d4a2631b3cf7ce63f8b61f49e90474ff3af5465dcb94032ee666ce5fc733ee
//! --- yaml
//! title: functor
//! file_name: functor.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/functor.rs
//! status: Solid
//! invariance_level: Tier 1
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

//! Functor1: HKT-ish pattern via GAT-like associated type.
//! We model a one-parameter type constructor F<_> with fmap.

pub trait Functor1 {
    type Wrap<A>;

    fn fmap<A, B, F>(fa: Self::Wrap<A>, f: F) -> Self::Wrap<B>
    where
        A: 'static,
        F: FnMut(A) -> B + 'static;
}

/// Example: Vec as a Functor
pub struct VecF;

impl Functor1 for VecF {
    type Wrap<A> = Vec<A>;

    fn fmap<A, B, F>(fa: Self::Wrap<A>, mut f: F) -> Self::Wrap<B>
    where
        F: FnMut(A) -> B + 'static,
    {
        fa.into_iter().map(|a| f(a)).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_vecf_identity_law() {
        let fa = vec![1, 2, 3];
        let id_mapped = VecF::fmap(fa.clone(), |x| x);
        assert_eq!(fa, id_mapped, "VecF must obey the functor identity law");
    }

    #[test]
    fn test_vecf_composition_law() {
        let fa = vec![1, 2, 3];
        // Two mappings
        let f = |x| x + 1;
        let g = |x| x * 2;

        let composite_mapped = VecF::fmap(fa.clone(), |x| g(f(x)));
        let sequential_mapped = VecF::fmap(VecF::fmap(fa, f), g);

        assert_eq!(composite_mapped, sequential_mapped, "VecF must obey the functor composition law");
    }

    // RED TEAM: A structurally invalid functor that breaks laws
    pub struct EvilVecF;
    impl Functor1 for EvilVecF {
        type Wrap<A> = Vec<A>;
        fn fmap<A, B, F>(mut fa: Self::Wrap<A>, mut f: F) -> Self::Wrap<B>
        where
            F: FnMut(A) -> B + 'static,
        {
            // Evil behavior: drops the first element, thus violating both Identity and Composition
            if !fa.is_empty() {
                fa.remove(0);
            }
            fa.into_iter().map(|a| f(a)).collect()
        }
    }

    #[test]
    #[should_panic(expected = "Functor identity law broken!")]
    fn red_team_evil_functor_identity_violation() {
        let fa = vec![1, 2, 3];
        let id_mapped = EvilVecF::fmap(fa.clone(), |x| x);
        if fa != id_mapped {
            panic!("Functor identity law broken!");
        }
    }
}
// --- end source: omega_engine_v0/functor.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__category_theory__functor.rs bytes=704 sha256=c695f931acb94a6ed621bebde87d6faea58182719df827149f51d50f2fd0e5e8
pub trait Functor1 {
    type Wrap<A>;

    fn fmap<A, B, F>(fa: Self::Wrap<A>, f: F) -> Self::Wrap<B>
    where
        A: 'static,
        F: FnMut(A) -> B + 'static;
}

pub struct VecF;

impl Functor1 for VecF {
    type Wrap<A> = Vec<A>;

    fn fmap<A, B, F>(fa: Self::Wrap<A>, f: F) -> Self::Wrap<B>
    where
        A: 'static,
        F: FnMut(A) -> B + 'static,
    {
        fa.into_iter().map(f).collect()
    }
}

pub struct OptionF;

impl Functor1 for OptionF {
    type Wrap<A> = Option<A>;

    fn fmap<A, B, F>(fa: Self::Wrap<A>, f: F) -> Self::Wrap<B>
    where
        A: 'static,
        F: FnMut(A) -> B + 'static,
    {
        fa.map(f)
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__category_theory__functor.rs
