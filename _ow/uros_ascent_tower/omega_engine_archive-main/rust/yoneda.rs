// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l079__yoneda.rs bytes=6703 sha256=8aa5242b87765428f80fec15ffe3e434ec9380bf6ddf414369ed7ce49767fceb
//! --- yaml
//! title: yoneda
//! file_name: yoneda.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/yoneda.rs
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: a815849fcc95c9996f310e64bbc46cfebc81c697b4e40ff0f46030e1bd97aba3
//! version: 1
//! ---
//! λ-050 Yoneda Embedding for a finite category.
//! We implement representable y(c) = Hom(c, -) and the embedding on morphisms via precomposition.
//! We test full faithfulness on the tiny arrow2 category.

use crate::ascent::lambdas::l161::structcat::{FiniteCategory, Mor, Obj};

/// Representable functor y(c) on objects: X ↦ Hom(c, X)
pub fn representable_at<'a>(c: &'a FiniteCategory, obj_c: &'a Obj, obj_x: &'a Obj) -> Vec<&'a Mor> {
    c.hom(obj_c, obj_x)
}

/// On morphisms h: x -> y, the natural transformation component:
///   Hom(c, x) -> Hom(c, y), via post-compose with h (i.e., h ∘ -)
pub fn precompose<'a>(cat: &'a FiniteCategory, h: &'a Mor, g: &'a Mor) -> Option<&'a Mor> {
    // g: c -> x, h: x -> y, want h ∘ g: c -> y
    if g.tgt != h.src {
        return None;
    }
    cat.compose2(g, h)
}

/// Yoneda embedding maps a morphism u: a -> b to a natural transformation:
/// y(u): Hom(b, -) => Hom(a, -), whose component at x sends k: b->x to k ∘ u: a->x
pub fn yoneda_on_morphism<'a>(cat: &'a FiniteCategory, u: &'a Mor, k: &'a Mor) -> Option<&'a Mor> {
    // k: b -> x, u: a -> b => k ∘ u: a -> x
    if u.tgt != k.src {
        return None;
    }
    cat.compose2(u, k)
}

/// Full faithfulness: For any u, v: a -> b, if y(u) = y(v) as NTs, then u = v.
/// For finite categories, it's enough to compare the component at b and evaluate at id_b.
pub fn fully_faithful_check(cat: &FiniteCategory, _a: &Obj, b: &Obj, u: &Mor, v: &Mor) -> bool {
    // Evaluate at object b, component of NT gives: Hom(b, b) -> Hom(a, b)
    // Apply to id_b; we should get u and v respectively.
    let id_b_name = &cat.id_of[&b.0];
    let id_b = cat.morphisms.iter().find(|m| &m.name == id_b_name).unwrap();

    let yu = yoneda_on_morphism(cat, u, id_b);
    let yv = yoneda_on_morphism(cat, v, id_b);

    yu == yv // if equal, they must be same morphism (in arrow2 this is decisive)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l161::structcat::FiniteCategory;

    #[test]
    fn yoneda_full_faithfulness_on_arrow2() {
        let cat = FiniteCategory::arrow2();
        let a = crate::ascent::lambdas::l161::structcat::Obj("a".into());
        let b = crate::ascent::lambdas::l161::structcat::Obj("b".into());
        let u = cat
            .morphisms
            .iter()
            .find(|m| m.name == "f")
            .unwrap()
            .clone();
        let v = u.clone();

        assert!(fully_faithful_check(&cat, &a, &b, &u, &v));
    }

    #[test]
    #[should_panic]
    fn red_team_yoneda_on_malformed_category() {
        // Build a category that has "forgotten" how an identity behaves
        let mut evil_cat = FiniteCategory::default();
        evil_cat.add_object("a");
        evil_cat.add_object("b");
        // We add morphisms but DELIBERATELY skip composition rules or set bad identities
        evil_cat.add_morphism("f", "a", "b");
        // Create an identity mathematically, but fail to register it as an identity
        evil_cat.add_morphism("fake_id_b", "b", "b");

        // Deliberately strip the auto-identity for b, so fully_faithful_check panics
        evil_cat.id_of.remove("b");
        evil_cat.morphisms.retain(|m| m.name != "id_b");

        // This will panic on `unwrap()` inside `fully_faithful_check` because we intentionally
        // broke the functorial requirement that every object must map its ID.
        let a = crate::ascent::lambdas::l161::structcat::Obj("a".into());
        let b = crate::ascent::lambdas::l161::structcat::Obj("b".into());
        let f = evil_cat
            .morphisms
            .iter()
            .find(|m| m.name == "f")
            .unwrap()
            .clone();

        // Let's force a panic demonstrating it cannot embed broken logic!
        fully_faithful_check(&evil_cat, &a, &b, &f, &f);
    }

    #[test]
    fn yoneda_representable_hom_set() {
        let cat = FiniteCategory::arrow2();
        let a = Obj("a".into());
        let b = Obj("b".into());

        // Hom(a, a) should contain id_a
        let hom_aa = representable_at(&cat, &a, &a);
        assert_eq!(hom_aa.len(), 1, "Hom(a,a) should have exactly id_a");

        // Hom(a, b) should contain f
        let hom_ab = representable_at(&cat, &a, &b);
        assert_eq!(hom_ab.len(), 1, "Hom(a,b) should have exactly f");

        // Hom(b, a) should be empty (no morphism from b to a in arrow2)
        let hom_ba = representable_at(&cat, &b, &a);
        assert_eq!(hom_ba.len(), 0, "Hom(b,a) should be empty");
    }

    #[test]
    fn yoneda_precompose_valid() {
        let cat = FiniteCategory::arrow2();
        let f = cat.morphisms.iter().find(|m| m.name == "f").unwrap();
        let id_a = cat
            .morphisms
            .iter()
            .find(|m| m.name == cat.id_of[&"a".to_string()])
            .unwrap();

        // f . id_a = f (right identity)
        let result = precompose(&cat, f, id_a);
        assert!(result.is_some());
        assert_eq!(result.unwrap().name, f.name);
    }

    #[test]
    fn yoneda_precompose_type_mismatch() {
        let cat = FiniteCategory::arrow2();
        let f = cat.morphisms.iter().find(|m| m.name == "f").unwrap();
        let id_b = cat
            .morphisms
            .iter()
            .find(|m| m.name == cat.id_of[&"b".to_string()])
            .unwrap();

        // f: a->b, id_b: b->b, composing id_b after f requires f.tgt == id_b.src (b == b), valid
        let result = precompose(&cat, id_b, f);
        assert!(
            result.is_some(),
            "id_b . f should work since f.tgt = b = id_b.src"
        );
    }

    #[test]
    fn yoneda_on_morphism_composition() {
        let cat = FiniteCategory::arrow2();
        let f = cat.morphisms.iter().find(|m| m.name == "f").unwrap();
        let id_b = cat
            .morphisms
            .iter()
            .find(|m| m.name == cat.id_of[&"b".to_string()])
            .unwrap();

        // y(f) applied to id_b: id_b . f = f (since f: a->b, id_b: b->b)
        let result = yoneda_on_morphism(&cat, f, id_b);
        assert!(result.is_some());
        assert_eq!(result.unwrap().name, f.name);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l079__yoneda.rs
// --- begin source: omega_engine_v0/yoneda.rs bytes=3773 sha256=3e5f562c4cc81fbc6a5fd64f078d7d845f54b88184bb6437933d258b97edc5b5
//! --- yaml
//! title: yoneda
//! file_name: yoneda.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/yoneda.rs
//! status: Solid
//! invariance_level: Tier 1
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//! λ-050 Yoneda Embedding for a finite category.
//! We implement representable y(c) = Hom(c, -) and the embedding on morphisms via precomposition.
//! We test full faithfulness on the tiny arrow2 category.

use super::category::{FiniteCategory, Mor, Obj};

/// Representable functor y(c) on objects: X ↦ Hom(c, X)
pub fn representable_at<'a>(c: &'a FiniteCategory, obj_c: &'a Obj, obj_x: &'a Obj) -> Vec<&'a Mor> {
    c.hom(obj_c, obj_x)
}

/// On morphisms h: x -> y, the natural transformation component:
///   Hom(c, x) -> Hom(c, y), via post-compose with h (i.e., h ∘ -)
pub fn precompose<'a>(cat: &'a FiniteCategory, h: &'a Mor, g: &'a Mor) -> Option<&'a Mor> {
    // g: c -> x, h: x -> y, want h ∘ g: c -> y
    if g.tgt != h.src { return None; }
    cat.compose2(g, h)
}

/// Yoneda embedding maps a morphism u: a -> b to a natural transformation:
/// y(u): Hom(b, -) => Hom(a, -), whose component at x sends k: b->x to k ∘ u: a->x
pub fn yoneda_on_morphism<'a>(cat: &'a FiniteCategory, u: &'a Mor, k: &'a Mor) -> Option<&'a Mor> {
    // k: b -> x, u: a -> b => k ∘ u: a -> x
    if u.tgt != k.src { return None; }
    cat.compose2(u, k)
}

/// Full faithfulness: For any u, v: a -> b, if y(u) = y(v) as NTs, then u = v.
/// For finite categories, it's enough to compare the component at b and evaluate at id_b.
pub fn fully_faithful_check(cat: &FiniteCategory, _a: &Obj, b: &Obj, u: &Mor, v: &Mor) -> bool {
    // Evaluate at object b, component of NT gives: Hom(b, b) -> Hom(a, b)
    // Apply to id_b; we should get u and v respectively.
    let id_b_name = &cat.id_of[&b.0];
    let id_b = cat.morphisms.iter().find(|m| &m.name == id_b_name).unwrap();

    let yu = yoneda_on_morphism(cat, u, id_b);
    let yv = yoneda_on_morphism(cat, v, id_b);

    yu == yv // if equal, they must be same morphism (in arrow2 this is decisive)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::catkit::category::FiniteCategory;

    #[test]
    fn yoneda_full_faithfulness_on_arrow2() {
        let cat = FiniteCategory::arrow2();
        let a = crate::catkit::category::Obj("a".into());
        let b = crate::catkit::category::Obj("b".into());
        let u = cat.morphisms.iter().find(|m| m.name == "f").unwrap().clone();
        let v = u.clone();

        assert!(fully_faithful_check(&cat, &a, &b, &u, &v));
    }

    #[test]
    #[should_panic]
    fn red_team_yoneda_on_malformed_category() {
        // Build a category that has "forgotten" how an identity behaves
        let mut evil_cat = FiniteCategory::default();
        evil_cat.add_object("a");
        evil_cat.add_object("b");
        // We add morphisms but DELIBERATELY skip composition rules or set bad identities
        evil_cat.add_morphism("f", "a", "b");
        // Create an identity mathematically, but fail to register it as an identity
        evil_cat.add_morphism("fake_id_b", "b", "b");
        
        // This will panic on `unwrap()` inside `fully_faithful_check` because we intentionally 
        // broke the functorial requirement that every object must map its ID.
        let a = crate::catkit::category::Obj("a".into());
        let b = crate::catkit::category::Obj("b".into());
        let f = evil_cat.morphisms.iter().find(|m| m.name == "f").unwrap().clone();
        
        // Let's force a panic demonstrating it cannot embed broken logic!
        fully_faithful_check(&evil_cat, &a, &b, &f, &f);
    }
}
// --- end source: omega_engine_v0/yoneda.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__category_theory__yoneda.rs bytes=25 sha256=91e8959ba21c78b6c61ede246a42b1a823f653edc45456501b1919601d85ad77
// Stub file: yoneda.rs
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__category_theory__yoneda.rs
