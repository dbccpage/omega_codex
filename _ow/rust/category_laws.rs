// --- begin source: omega_engine_v0/category_laws.rs bytes=17049 sha256=216f89ba0da99e04d6113121b21119116ee4d4316fa569871b98c3d544ac2ed9
//! --- yaml
//! title: category_laws
//! file_name: category_laws.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/category_laws.rs
//! status: Solid
//! invariance_level: Tier 1
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//! Property-based fuzzing and law verification for finite categories.
//!
//! Generates random poset categories and verifies:
//!   - Identity laws (left and right)
//!   - Associativity of composition
//!   - Composition closure
//!   - Hom-set properties
//!   - Yoneda full faithfulness

use super::category::{FiniteCategory, Mor};

// ============================================================================
// Poset category builder
// ============================================================================

/// Build a poset category from a topological ordering with specified edges.
///
/// Objects: o0, o1, …, o(n-1).
/// Input `edges`: pairs (i, j) with i < j meaning o_i ≤ o_j.
/// Closes under transitivity (Floyd–Warshall) and adds identities.
///
/// In a poset category every hom-set has at most one morphism,
/// so associativity is automatic.
pub fn poset_category(n: usize, edges: &[(usize, usize)]) -> FiniteCategory {
    let mut cat = FiniteCategory::default();
    for i in 0..n {
        cat.add_object(&format!("o{i}"));
    }

    let mut reach = vec![vec![false; n]; n];
    for i in 0..n { reach[i][i] = true; }
    for &(i, j) in edges {
        if i < n && j < n && i != j {
            reach[i][j] = true;
        }
    }
    for k in 0..n {
        for i in 0..n {
            for j in 0..n {
                if reach[i][k] && reach[k][j] {
                    reach[i][j] = true;
                }
            }
        }
    }

    for i in 0..n {
        for j in 0..n {
            if i != j && reach[i][j] {
                cat.add_morphism(
                    &format!("m_{i}_{j}"),
                    &format!("o{i}"),
                    &format!("o{j}"),
                );
            }
        }
    }

    let all_mors: Vec<Mor> = cat.morphisms.iter().cloned().collect();
    for m1 in &all_mors {
        for m2 in &all_mors {
            if m1.tgt != m2.src { continue; }
            let result_name = if m1.src == m2.tgt {
                cat.id_of[&m1.src.0].clone()
            } else if m1.src == m1.tgt {
                m2.name.clone()
            } else if m2.src == m2.tgt {
                m1.name.clone()
            } else {
                let i: usize = m1.src.0[1..].parse().unwrap();
                let k: usize = m2.tgt.0[1..].parse().unwrap();
                format!("m_{i}_{k}")
            };
            cat.set_composition(&m1.name, &m2.name, &result_name);
        }
    }

    cat
}

// ============================================================================
// Category law validators
// ============================================================================

#[derive(Debug, Clone)]
pub struct LawViolation {
    pub law: &'static str,
    pub detail: String,
}

/// Verify left/right identity: id∘f = f = f∘id for all morphisms f.
pub fn check_identity_law(cat: &FiniteCategory) -> Vec<LawViolation> {
    let mut violations = Vec::new();
    for m in &cat.morphisms {
        let id_src_name = match cat.id_of.get(&m.src.0) {
            Some(n) => n,
            None => {
                violations.push(LawViolation {
                    law: "identity_existence",
                    detail: format!("no identity for object {}", m.src.0),
                });
                continue;
            }
        };
        let id_tgt_name = match cat.id_of.get(&m.tgt.0) {
            Some(n) => n,
            None => {
                violations.push(LawViolation {
                    law: "identity_existence",
                    detail: format!("no identity for object {}", m.tgt.0),
                });
                continue;
            }
        };

        let id_src = cat.morphisms.iter().find(|x| &x.name == id_src_name).unwrap();
        let id_tgt = cat.morphisms.iter().find(|x| &x.name == id_tgt_name).unwrap();

        match cat.compose2(id_src, m) {
            Some(result) if result.name == m.name => {},
            Some(result) => violations.push(LawViolation {
                law: "left_identity",
                detail: format!("id_{} ; {} = {} ≠ {}", m.src.0, m.name, result.name, m.name),
            }),
            None => violations.push(LawViolation {
                law: "left_identity",
                detail: format!("id_{} ; {} has no composite", m.src.0, m.name),
            }),
        }

        match cat.compose2(m, id_tgt) {
            Some(result) if result.name == m.name => {},
            Some(result) => violations.push(LawViolation {
                law: "right_identity",
                detail: format!("{} ; id_{} = {} ≠ {}", m.name, m.tgt.0, result.name, m.name),
            }),
            None => violations.push(LawViolation {
                law: "right_identity",
                detail: format!("{} ; id_{} has no composite", m.name, m.tgt.0),
            }),
        }
    }
    violations
}

/// Verify associativity: (f;g);h = f;(g;h) for all composable triples.
pub fn check_associativity(cat: &FiniteCategory) -> Vec<LawViolation> {
    let mut violations = Vec::new();
    let mors: Vec<&Mor> = cat.morphisms.iter().collect();
    for &f in &mors {
        for &g in &mors {
            if f.tgt != g.src { continue; }
            for &h in &mors {
                if g.tgt != h.src { continue; }
                let fg = cat.compose2(f, g);
                let gh = cat.compose2(g, h);

                let left = fg.and_then(|fg_m| cat.compose2(fg_m, h));
                let right = gh.and_then(|gh_m| cat.compose2(f, gh_m));

                match (left, right) {
                    (Some(l), Some(r)) if l.name == r.name => {},
                    (Some(l), Some(r)) => violations.push(LawViolation {
                        law: "associativity",
                        detail: format!(
                            "({};{});{} = {} ≠ {} = {};({};{})",
                            f.name, g.name, h.name, l.name, r.name, f.name, g.name, h.name
                        ),
                    }),
                    (None, _) => violations.push(LawViolation {
                        law: "associativity",
                        detail: format!("({};{});{} undefined", f.name, g.name, h.name),
                    }),
                    (_, None) => violations.push(LawViolation {
                        law: "associativity",
                        detail: format!("{};({};{}) undefined", f.name, g.name, h.name),
                    }),
                }
            }
        }
    }
    violations
}

/// Verify composition closure: every composable pair has a composite.
pub fn check_composition_closure(cat: &FiniteCategory) -> Vec<LawViolation> {
    let mut violations = Vec::new();
    for f in &cat.morphisms {
        for g in &cat.morphisms {
            if f.tgt != g.src { continue; }
            if cat.compose2(f, g).is_none() {
                violations.push(LawViolation {
                    law: "composition_closure",
                    detail: format!("{} ; {} has no composite", f.name, g.name),
                });
            }
        }
    }
    violations
}

/// Run all category law checks. Returns empty vec if valid.
pub fn validate_category(cat: &FiniteCategory) -> Vec<LawViolation> {
    let mut v = check_identity_law(cat);
    v.extend(check_associativity(cat));
    v.extend(check_composition_closure(cat));
    v
}

// ============================================================================
// Named constructors for additional categories
// ============================================================================

/// Triangle category: a → b → c with composite a → c.
pub fn triangle() -> FiniteCategory {
    let mut cat = FiniteCategory::default();
    for name in ["a", "b", "c"] { cat.add_object(name); }
    cat.add_morphism("f", "a", "b");
    cat.add_morphism("g", "b", "c");
    cat.add_morphism("gf", "a", "c");

    let id_a = cat.id_of["a"].clone();
    let id_b = cat.id_of["b"].clone();
    let id_c = cat.id_of["c"].clone();

    for id in [&id_a, &id_b, &id_c] {
        cat.set_composition(id, id, id);
    }
    cat.set_composition(&id_a, "f", "f");
    cat.set_composition("f", &id_b, "f");
    cat.set_composition(&id_b, "g", "g");
    cat.set_composition("g", &id_c, "g");
    cat.set_composition(&id_a, "gf", "gf");
    cat.set_composition("gf", &id_c, "gf");
    cat.set_composition("f", "g", "gf");
    cat
}

/// Discrete category (only identity morphisms).
pub fn discrete(n: usize) -> FiniteCategory {
    let mut cat = FiniteCategory::default();
    for i in 0..n {
        let name = format!("o{i}");
        cat.add_object(&name);
        let id = cat.id_of[&name].clone();
        cat.set_composition(&id, &id, &id);
    }
    cat
}

// ============================================================================
// Unit tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn arrow2_valid() {
        let cat = FiniteCategory::arrow2();
        let violations = validate_category(&cat);
        assert!(violations.is_empty(), "arrow2 violations: {:?}", violations);
    }

    #[test]
    fn triangle_valid() {
        let cat = triangle();
        let violations = validate_category(&cat);
        assert!(violations.is_empty(), "triangle violations: {:?}", violations);
    }

    #[test]
    fn discrete_valid() {
        for n in 0..6 {
            let cat = discrete(n);
            let violations = validate_category(&cat);
            assert!(violations.is_empty(), "discrete({n}) violations: {:?}", violations);
        }
    }

    #[test]
    fn poset_linear_valid() {
        let cat = poset_category(4, &[(0, 1), (1, 2), (2, 3)]);
        let violations = validate_category(&cat);
        assert!(violations.is_empty(), "linear poset violations: {:?}", violations);
        assert_eq!(cat.objects.len(), 4);
        let m03 = cat.morphisms.iter().find(|m| m.name == "m_0_3");
        assert!(m03.is_some(), "transitive closure should create m_0_3");
    }

    #[test]
    fn poset_diamond_valid() {
        let cat = poset_category(4, &[(0, 1), (0, 2), (1, 3), (2, 3)]);
        let violations = validate_category(&cat);
        assert!(violations.is_empty(), "diamond poset violations: {:?}", violations);
    }

    #[test]
    fn poset_single_object() {
        let cat = poset_category(1, &[]);
        let violations = validate_category(&cat);
        assert!(violations.is_empty());
        assert_eq!(cat.objects.len(), 1);
        assert_eq!(cat.morphisms.len(), 1);
    }

    #[test]
    fn red_team_missing_identity() {
        // Construct a category intentionally missing an identity morphism
        let mut cat = FiniteCategory::default();
        cat.add_object("A");
        cat.add_morphism("f", "A", "A"); // f: A -> A
        // Forget to map the identity
        // We know `check_identity_law` will flag this.
        let violations = check_identity_law(&cat);
        assert!(!violations.is_empty(), "Red team: Should detect missing identity");
        let has_identity_err = violations.iter().any(|v| v.law == "identity_existence");
        assert!(has_identity_err, "Should flag identity_existence");
    }

    #[test]
    fn red_team_invalid_composition() {
        // Construct a category where composition doesn't close
        let mut cat = FiniteCategory::default();
        cat.add_object("A");
        cat.add_object("B");
        cat.add_object("C");
        cat.add_morphism("f", "A", "B");
        cat.add_morphism("g", "B", "C");
        
        let id_a = "id_A".to_string();
        let id_b = "id_B".to_string();
        let id_c = "id_C".to_string();
        
        // Add identities so identity check passes conceptually (though we might skip it)
        cat.id_of.insert("A".to_string(), id_a.clone());
        cat.id_of.insert("B".to_string(), id_b.clone());
        cat.id_of.insert("C".to_string(), id_c.clone());
        
        cat.add_morphism(&id_a, "A", "A");
        cat.add_morphism(&id_b, "B", "B");
        cat.add_morphism(&id_c, "C", "C");
        
        // Missing composition f ; g -> ?
        let violations = check_composition_closure(&cat);
        assert!(!violations.is_empty(), "Red team: Should detect non-closed composition");
    }
}

// ============================================================================
// Property-based fuzzing
// ============================================================================

#[cfg(test)]
mod proptest_fuzz {
    use super::*;
    use proptest::prelude::*;

    fn arb_poset_category() -> impl Strategy<Value = FiniteCategory> {
        (2usize..=5).prop_flat_map(|n| {
            let max_edges = n * (n - 1) / 2;
            prop::collection::vec(any::<bool>(), max_edges..=max_edges)
                .prop_map(move |flags| {
                    let mut edges = Vec::new();
                    let mut idx = 0;
                    for i in 0..n {
                        for j in (i + 1)..n {
                            if flags[idx] { edges.push((i, j)); }
                            idx += 1;
                        }
                    }
                    poset_category(n, &edges)
                })
        })
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(300))]

        #[test]
        fn fuzz_identity_law(cat in arb_poset_category()) {
            let violations = check_identity_law(&cat);
            prop_assert!(violations.is_empty(),
                "identity law violated: {:?}", violations);
        }

        #[test]
        fn fuzz_associativity(cat in arb_poset_category()) {
            let violations = check_associativity(&cat);
            prop_assert!(violations.is_empty(),
                "associativity violated: {:?}", violations);
        }

        #[test]
        fn fuzz_composition_closure(cat in arb_poset_category()) {
            let violations = check_composition_closure(&cat);
            prop_assert!(violations.is_empty(),
                "composition closure violated: {:?}", violations);
        }

        #[test]
        fn fuzz_full_validation(cat in arb_poset_category()) {
            let violations = validate_category(&cat);
            prop_assert!(violations.is_empty(),
                "category invalid: {:?}", violations);
        }

        #[test]
        fn fuzz_hom_sets_are_singletons(cat in arb_poset_category()) {
            for a in &cat.objects {
                for b in &cat.objects {
                    let hom = cat.hom(a, b);
                    prop_assert!(hom.len() <= 1,
                        "poset hom({}, {}) has {} morphisms", a.0, b.0, hom.len());
                }
            }
        }

        #[test]
        fn fuzz_identity_is_endomorphism(cat in arb_poset_category()) {
            for obj in &cat.objects {
                let id_name = &cat.id_of[&obj.0];
                let id_mor = cat.morphisms.iter().find(|m| &m.name == id_name).unwrap();
                prop_assert_eq!(&id_mor.src, obj);
                prop_assert_eq!(&id_mor.tgt, obj);
            }
        }

        #[test]
        fn fuzz_composition_types_agree(cat in arb_poset_category()) {
            for f in &cat.morphisms {
                for g in &cat.morphisms {
                    if f.tgt != g.src { continue; }
                    if let Some(gf) = cat.compose2(f, g) {
                        prop_assert_eq!(&gf.src, &f.src,
                            "src of {} ; {} should be {}", f.name, g.name, f.src.0);
                        prop_assert_eq!(&gf.tgt, &g.tgt,
                            "tgt of {} ; {} should be {}", f.name, g.name, g.tgt.0);
                    }
                }
            }
        }

        #[test]
        fn fuzz_yoneda_on_poset(cat in arb_poset_category()) {
            use crate::catkit::yoneda::fully_faithful_check;
            for a in &cat.objects {
                for b in &cat.objects {
                    let hom = cat.hom(a, b);
                    if hom.len() == 1 {
                        let u = hom[0];
                        prop_assert!(fully_faithful_check(&cat, a, b, u, u),
                            "Yoneda should detect u=u for {}", u.name);
                    }
                }
            }
        }
    }
}
// --- end source: omega_engine_v0/category_laws.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__diagnostics__category_laws.rs bytes=32 sha256=2b3d867ea150b78c55bd30bd325996742dd6539b7645a72adc513b0c820a15d2
// Stub file: category_laws.rs
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__diagnostics__category_laws.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__diagnostics__category_laws.rs bytes=26 sha256=814ef7e68859aa3f3a9f6932619fc2a8de3a79d39c63fde1d8de9779839760bd
//! Category laws bounds
// --- end source: omega_engine_v0.1.0__obstruction_engine__diagnostics__category_laws.rs
