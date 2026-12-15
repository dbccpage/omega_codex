//! --- yaml
//! title: category
//! file_name: category.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/category.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//! A minimal finite category to support λ-050 Yoneda tests.

use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Obj(pub String);

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Mor {
    pub name: String,
    pub src: Obj,
    pub tgt: Obj,
}

#[derive(Debug, Default, Clone)]
pub struct FiniteCategory {
    pub objects: BTreeSet<Obj>,
    pub morphisms: BTreeSet<Mor>,
    // Composition table: (g ∘ f) by name pairs -> resulting morphism name
    pub compose: BTreeMap<(String, String), String>,
    // Identities: obj -> id morphism name
    pub id_of: BTreeMap<String, String>,
}

impl FiniteCategory {
    pub fn add_object(&mut self, name: &str) {
        self.objects.insert(Obj(name.to_string()));
        let id = format!("id_{}", name);
        self.morphisms.insert(Mor {
            name: id.clone(),
            src: Obj(name.to_string()),
            tgt: Obj(name.to_string()),
        });
        self.id_of.insert(name.to_string(), id);
    }

    pub fn add_morphism(&mut self, name: &str, src: &str, tgt: &str) {
        self.morphisms.insert(Mor {
            name: name.to_string(),
            src: Obj(src.to_string()),
            tgt: Obj(tgt.to_string()),
        });
    }

    pub fn set_composition(&mut self, f: &str, g: &str, gof: &str) {
        // f: a -> b, g: b -> c, g ∘ f: a -> c
        self.compose.insert((f.to_string(), g.to_string()), gof.to_string());
    }

    pub fn hom(&self, a: &Obj, b: &Obj) -> Vec<&Mor> {
        self.morphisms
            .iter()
            .filter(|m| &m.src == a && &m.tgt == b)
            .collect()
    }

    pub fn compose2(&self, f: &Mor, g: &Mor) -> Option<&Mor> {
        // Expect types align: f: a->b, g: b->c
        if f.tgt != g.src { return None; }
        let key = (f.name.clone(), g.name.clone());
        let name = self.compose.get(&key)?;
        self.morphisms.iter().find(|m| &m.name == name)
    }

    /// A tiny arrow category: a -> b with identities.
    pub fn arrow2() -> Self {
        let mut c = FiniteCategory::default();
        c.add_object("a");
        c.add_object("b");
        c.add_morphism("f", "a", "b");
        // identities exist by add_object; set compositions
        // id_b ∘ f = f, f ∘ id_a = f
        let id_a = c.id_of["a"].clone();
        let id_b = c.id_of["b"].clone();
        c.set_composition(&id_a, "f", "f"); // f ∘ id_a = f (note: we store (f, g) as (left, right))
        c.set_composition("f", &id_b, "f"); // id_b ∘ f = f
        c.set_composition(&id_a, &id_a, &id_a);
        c.set_composition(&id_b, &id_b, &id_b);
        c
    }
}
