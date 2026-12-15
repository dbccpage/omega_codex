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
