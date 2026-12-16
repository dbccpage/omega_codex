// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__operad.rs bytes=10303 sha256=3aace53c9a59ae7a0154ec1c2432198881fd8694fea8686d3c5adbc9903e87d0
//! --- yaml
//! title: operad
//! file_name: operad.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/operad.rs
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: ca1b5ec7bb9cfd69ef2b5c4a0be6838ec696f405211c9121052d1c4479ecdb31
//! version: 1
//! ---

// Colored Operad for AQFT Local-to-Global Gluing
//
// In Algebraic QFT, observables on spacetime regions form a colored operad:
//   Colors  = spacetime regions (causal diamonds / mode subsets)
//   Ops     = local algebras / solutions
//   Compose = Fredenhagen local-to-global extension
//
// The key property: spacelike-separated operations commute. If each local
// patch has a valid solution (e.g. negative magic gap), the operad composition
// produces a globally consistent solution respecting Einstein causality.
//
// Application to the Sign Problem:
//   1. Decompose the fermion system into disjoint patches
//   2. On each patch, find a negative-magic-gap embedding
//   3. Glue via operad composition → global solution
//   SE is additive under tensor product, so local gaps compose.

use std::collections::BTreeSet;

/// A region: subset of mode indices (ordered for deterministic operations).
pub type Region = BTreeSet<usize>;

/// Two regions are spacelike-separated iff they are disjoint.
pub fn spacelike(a: &Region, b: &Region) -> bool {
    a.is_disjoint(b)
}

/// A local observable / solution assigned to a region.
pub struct LocalObs<T> {
    pub region: Region,
    pub value: T,
}

/// An operadic composition: an outer region with inner sub-algebras.
pub struct Composition<T> {
    pub outer: Region,
    pub inners: Vec<LocalObs<T>>,
}

/// Validate: each inner ⊂ outer, inners pairwise disjoint.
pub fn is_valid<T>(comp: &Composition<T>) -> bool {
    for inner in &comp.inners {
        if !inner.region.is_subset(&comp.outer) {
            return false;
        }
    }
    for i in 0..comp.inners.len() {
        for j in (i + 1)..comp.inners.len() {
            if !comp.inners[i].region.is_disjoint(&comp.inners[j].region) {
                return false;
            }
        }
    }
    true
}

/// Compose: apply a gluing function to combine inner values into a single
/// value for the outer region (Fredenhagen extension).
pub fn compose<T: Clone>(
    outer_val: &T,
    comp: &Composition<T>,
    glue: impl Fn(&T, &[T]) -> T,
) -> Option<LocalObs<T>> {
    if !is_valid(comp) {
        return None;
    }
    let inner_vals: Vec<T> = comp.inners.iter().map(|s| s.value.clone()).collect();
    Some(LocalObs {
        region: comp.outer.clone(),
        value: glue(outer_val, &inner_vals),
    })
}

/// Identity: trivial operation on a region.
pub fn identity<T>(region: Region, value: T) -> LocalObs<T> {
    LocalObs { region, value }
}

/// Sequential composition: chain two solutions (union of regions).
pub fn sequential<T: Clone>(
    first: &LocalObs<T>,
    second: &LocalObs<T>,
    chain: impl Fn(&T, &T) -> T,
) -> LocalObs<T> {
    LocalObs {
        region: first.region.union(&second.region).copied().collect(),
        value: chain(&first.value, &second.value),
    }
}

/// Decompose a region into patches of bounded size.
pub fn decompose(region: &Region, max_patch: usize) -> Vec<Region> {
    let elems: Vec<usize> = region.iter().copied().collect();
    elems
        .chunks(max_patch)
        .map(|c| c.iter().copied().collect())
        .collect()
}

/// Additive glue: total = sum of local magic gaps.
///
/// Exact for tensor-product decompositions (SE is additive: M(ψ⊗φ) = M(ψ)+M(φ)).
pub fn additive_glue(patches: &[LocalObs<f64>]) -> f64 {
    patches.iter().map(|p| p.value).sum()
}

/// Multiplicative glue: partition function = product of local contributions.
pub fn multiplicative_glue(patches: &[LocalObs<f64>]) -> f64 {
    patches.iter().map(|p| p.value).product()
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_spacelike_separation() {
        let a: Region = [0, 1, 2].into_iter().collect();
        let b: Region = [3, 4, 5].into_iter().collect();
        let c: Region = [2, 3].into_iter().collect();

        assert!(spacelike(&a, &b));
        assert!(!spacelike(&a, &c));
    }

    #[test]
    fn test_valid_composition() {
        let comp = Composition {
            outer: (0..6).collect(),
            inners: vec![
                LocalObs {
                    region: [0, 1, 2].into_iter().collect(),
                    value: 1.0,
                },
                LocalObs {
                    region: [3, 4, 5].into_iter().collect(),
                    value: 2.0,
                },
            ],
        };
        assert!(is_valid(&comp));
    }

    #[test]
    fn test_invalid_overlap() {
        let comp = Composition {
            outer: (0..6).collect(),
            inners: vec![
                LocalObs {
                    region: [0, 1, 2].into_iter().collect(),
                    value: 1.0,
                },
                LocalObs {
                    region: [2, 3, 4].into_iter().collect(),
                    value: 2.0,
                },
            ],
        };
        assert!(!is_valid(&comp));
    }

    #[test]
    fn test_invalid_not_subset() {
        let comp = Composition {
            outer: [0, 1, 2].into_iter().collect(),
            inners: vec![LocalObs {
                region: [0, 1, 9].into_iter().collect(),
                value: 1.0,
            }],
        };
        assert!(!is_valid(&comp));
    }

    #[test]
    fn test_compose_additive() {
        let comp = Composition {
            outer: (0..4).collect(),
            inners: vec![
                LocalObs {
                    region: [0, 1].into_iter().collect(),
                    value: 3.0,
                },
                LocalObs {
                    region: [2, 3].into_iter().collect(),
                    value: 5.0,
                },
            ],
        };
        let result = compose(&0.0, &comp, |_, inners| inners.iter().sum::<f64>());
        assert!(result.is_some());
        assert!((result.unwrap().value - 8.0).abs() < 1e-10);
    }

    #[test]
    fn test_compose_multiplicative() {
        let comp = Composition {
            outer: (0..6).collect(),
            inners: vec![
                LocalObs {
                    region: [0, 1].into_iter().collect(),
                    value: 2.0,
                },
                LocalObs {
                    region: [2, 3].into_iter().collect(),
                    value: 3.0,
                },
                LocalObs {
                    region: [4, 5].into_iter().collect(),
                    value: 4.0,
                },
            ],
        };
        let result = compose(&1.0, &comp, |o, inners| o * inners.iter().product::<f64>());
        assert!((result.unwrap().value - 24.0).abs() < 1e-10);
    }

    #[test]
    fn test_decompose_region() {
        let region: Region = (0..10).collect();
        let patches = decompose(&region, 3);
        assert_eq!(patches.len(), 4);

        for i in 0..patches.len() {
            for j in (i + 1)..patches.len() {
                assert!(patches[i].is_disjoint(&patches[j]));
            }
        }

        let union: Region = patches.into_iter().flatten().collect();
        assert_eq!(union, region);
    }

    #[test]
    fn test_sequential_composition() {
        let a = LocalObs {
            region: [0, 1].into_iter().collect(),
            value: 2.0,
        };
        let b = LocalObs {
            region: [2, 3].into_iter().collect(),
            value: 3.0,
        };
        let result = sequential(&a, &b, |x, y| x * y);
        assert_eq!(result.region, (0..4).collect::<Region>());
        assert!((result.value - 6.0_f64).abs() < 1e-10);
    }

    #[test]
    fn test_additive_glue() {
        let patches = vec![
            LocalObs {
                region: [0].into_iter().collect(),
                value: -0.05,
            },
            LocalObs {
                region: [1].into_iter().collect(),
                value: -0.03,
            },
            LocalObs {
                region: [2].into_iter().collect(),
                value: 0.01,
            },
        ];
        let total = additive_glue(&patches);
        assert!((total - (-0.07)).abs() < 1e-10);
    }

    #[test]
    fn test_identity_operation() {
        let obs = identity([0, 1, 2].into_iter().collect(), 42.0);
        assert_eq!(obs.region.len(), 3);
        assert!((obs.value - 42.0_f64).abs() < 1e-10);
    }

    // RED TEAM: Checking boundary violations and topological breaches during Gluing
    #[test]
    fn red_team_adversarial_gluing_breach_prevention() {
        // Build a deliberately misaligned composition where region bounds intersect
        // to form a closed timelike loop / non-spacelike interference pattern
        let bad_comp = Composition {
            outer: (0..10).collect(),
            inners: vec![
                LocalObs {
                    region: [1, 2, 5].into_iter().collect(),
                    value: 100.0,
                },
                LocalObs {
                    region: [5, 6, 7].into_iter().collect(),
                    value: 200.0,
                }, // 5 overlaps!
            ],
        };

        // Let's maliciously try to sum these overlapping regions.
        // The composing boundary should intercept this and collapse returning None instead of doubling region 5's weight!
        let glue_fn = |_: &f64, patches: &[f64]| patches.iter().sum::<f64>();

        let safe_result = compose(&0.0, &bad_comp, glue_fn);
        assert!(
            safe_result.is_none(),
            "Operad compositor must intercept spacelike overlaps mathematically!"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__operad.rs
// --- begin source: omega_engine_v0/operad.rs bytes=9310 sha256=0b7ef892865c7095cb42440725daa73861df09023548411da57e92b4583bf4b6
//! --- yaml
//! title: operad
//! file_name: operad.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/operad.rs
//! status: Solid
//! invariance_level: Tier 1
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

// Colored Operad for AQFT Local-to-Global Gluing
//
// In Algebraic QFT, observables on spacetime regions form a colored operad:
//   Colors  = spacetime regions (causal diamonds / mode subsets)
//   Ops     = local algebras / solutions
//   Compose = Fredenhagen local-to-global extension
//
// The key property: spacelike-separated operations commute. If each local
// patch has a valid solution (e.g. negative magic gap), the operad composition
// produces a globally consistent solution respecting Einstein causality.
//
// Application to the Sign Problem:
//   1. Decompose the fermion system into disjoint patches
//   2. On each patch, find a negative-magic-gap embedding
//   3. Glue via operad composition → global solution
//   SE is additive under tensor product, so local gaps compose.

use std::collections::BTreeSet;

/// A region: subset of mode indices (ordered for deterministic operations).
pub type Region = BTreeSet<usize>;

/// Two regions are spacelike-separated iff they are disjoint.
pub fn spacelike(a: &Region, b: &Region) -> bool {
    a.is_disjoint(b)
}

/// A local observable / solution assigned to a region.
pub struct LocalObs<T> {
    pub region: Region,
    pub value: T,
}

/// An operadic composition: an outer region with inner sub-algebras.
pub struct Composition<T> {
    pub outer: Region,
    pub inners: Vec<LocalObs<T>>,
}

/// Validate: each inner ⊂ outer, inners pairwise disjoint.
pub fn is_valid<T>(comp: &Composition<T>) -> bool {
    for inner in &comp.inners {
        if !inner.region.is_subset(&comp.outer) {
            return false;
        }
    }
    for i in 0..comp.inners.len() {
        for j in (i + 1)..comp.inners.len() {
            if !comp.inners[i].region.is_disjoint(&comp.inners[j].region) {
                return false;
            }
        }
    }
    true
}

/// Compose: apply a gluing function to combine inner values into a single
/// value for the outer region (Fredenhagen extension).
pub fn compose<T: Clone>(
    outer_val: &T,
    comp: &Composition<T>,
    glue: impl Fn(&T, &[T]) -> T,
) -> Option<LocalObs<T>> {
    if !is_valid(comp) {
        return None;
    }
    let inner_vals: Vec<T> = comp.inners.iter().map(|s| s.value.clone()).collect();
    Some(LocalObs {
        region: comp.outer.clone(),
        value: glue(outer_val, &inner_vals),
    })
}

/// Identity: trivial operation on a region.
pub fn identity<T>(region: Region, value: T) -> LocalObs<T> {
    LocalObs { region, value }
}

/// Sequential composition: chain two solutions (union of regions).
pub fn sequential<T: Clone>(
    first: &LocalObs<T>,
    second: &LocalObs<T>,
    chain: impl Fn(&T, &T) -> T,
) -> LocalObs<T> {
    LocalObs {
        region: first.region.union(&second.region).copied().collect(),
        value: chain(&first.value, &second.value),
    }
}

/// Decompose a region into patches of bounded size.
pub fn decompose(region: &Region, max_patch: usize) -> Vec<Region> {
    let elems: Vec<usize> = region.iter().copied().collect();
    elems.chunks(max_patch)
        .map(|c| c.iter().copied().collect())
        .collect()
}

/// Additive glue: total = sum of local magic gaps.
///
/// Exact for tensor-product decompositions (SE is additive: M(ψ⊗φ) = M(ψ)+M(φ)).
pub fn additive_glue(patches: &[LocalObs<f64>]) -> f64 {
    patches.iter().map(|p| p.value).sum()
}

/// Multiplicative glue: partition function = product of local contributions.
pub fn multiplicative_glue(patches: &[LocalObs<f64>]) -> f64 {
    patches.iter().map(|p| p.value).product()
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_spacelike_separation() {
        let a: Region = [0, 1, 2].into_iter().collect();
        let b: Region = [3, 4, 5].into_iter().collect();
        let c: Region = [2, 3].into_iter().collect();

        assert!(spacelike(&a, &b));
        assert!(!spacelike(&a, &c));
    }

    #[test]
    fn test_valid_composition() {
        let comp = Composition {
            outer: (0..6).collect(),
            inners: vec![
                LocalObs { region: [0, 1, 2].into_iter().collect(), value: 1.0 },
                LocalObs { region: [3, 4, 5].into_iter().collect(), value: 2.0 },
            ],
        };
        assert!(is_valid(&comp));
    }

    #[test]
    fn test_invalid_overlap() {
        let comp = Composition {
            outer: (0..6).collect(),
            inners: vec![
                LocalObs { region: [0, 1, 2].into_iter().collect(), value: 1.0 },
                LocalObs { region: [2, 3, 4].into_iter().collect(), value: 2.0 },
            ],
        };
        assert!(!is_valid(&comp));
    }

    #[test]
    fn test_invalid_not_subset() {
        let comp = Composition {
            outer: [0, 1, 2].into_iter().collect(),
            inners: vec![
                LocalObs { region: [0, 1, 9].into_iter().collect(), value: 1.0 },
            ],
        };
        assert!(!is_valid(&comp));
    }

    #[test]
    fn test_compose_additive() {
        let comp = Composition {
            outer: (0..4).collect(),
            inners: vec![
                LocalObs { region: [0, 1].into_iter().collect(), value: 3.0 },
                LocalObs { region: [2, 3].into_iter().collect(), value: 5.0 },
            ],
        };
        let result = compose(&0.0, &comp, |_, inners| inners.iter().sum::<f64>());
        assert!(result.is_some());
        assert!((result.unwrap().value - 8.0).abs() < 1e-10);
    }

    #[test]
    fn test_compose_multiplicative() {
        let comp = Composition {
            outer: (0..6).collect(),
            inners: vec![
                LocalObs { region: [0, 1].into_iter().collect(), value: 2.0 },
                LocalObs { region: [2, 3].into_iter().collect(), value: 3.0 },
                LocalObs { region: [4, 5].into_iter().collect(), value: 4.0 },
            ],
        };
        let result = compose(&1.0, &comp, |o, inners| {
            o * inners.iter().product::<f64>()
        });
        assert!((result.unwrap().value - 24.0).abs() < 1e-10);
    }

    #[test]
    fn test_decompose_region() {
        let region: Region = (0..10).collect();
        let patches = decompose(&region, 3);
        assert_eq!(patches.len(), 4);

        for i in 0..patches.len() {
            for j in (i + 1)..patches.len() {
                assert!(patches[i].is_disjoint(&patches[j]));
            }
        }

        let union: Region = patches.into_iter().flatten().collect();
        assert_eq!(union, region);
    }

    #[test]
    fn test_sequential_composition() {
        let a = LocalObs { region: [0, 1].into_iter().collect(), value: 2.0 };
        let b = LocalObs { region: [2, 3].into_iter().collect(), value: 3.0 };
        let result = sequential(&a, &b, |x, y| x * y);
        assert_eq!(result.region, (0..4).collect::<Region>());
        assert!((result.value - 6.0_f64).abs() < 1e-10);
    }

    #[test]
    fn test_additive_glue() {
        let patches = vec![
            LocalObs { region: [0].into_iter().collect(), value: -0.05 },
            LocalObs { region: [1].into_iter().collect(), value: -0.03 },
            LocalObs { region: [2].into_iter().collect(), value: 0.01 },
        ];
        let total = additive_glue(&patches);
        assert!((total - (-0.07)).abs() < 1e-10);
    }

    #[test]
    fn test_identity_operation() {
        let obs = identity([0, 1, 2].into_iter().collect(), 42.0);
        assert_eq!(obs.region.len(), 3);
        assert!((obs.value - 42.0_f64).abs() < 1e-10);
    }

    // RED TEAM: Checking boundary violations and topological breaches during Gluing
    #[test]
    fn red_team_adversarial_gluing_breach_prevention() {
        // Build a deliberately misaligned composition where region bounds intersect 
        // to form a closed timelike loop / non-spacelike interference pattern
        let bad_comp = Composition {
            outer: (0..10).collect(),
            inners: vec![
                LocalObs { region: [1, 2, 5].into_iter().collect(), value: 100.0 },
                LocalObs { region: [5, 6, 7].into_iter().collect(), value: 200.0 }, // 5 overlaps!
            ],
        };
        
        // Let's maliciously try to sum these overlapping regions. 
        // The composing boundary should intercept this and collapse returning None instead of doubling region 5's weight!
        let glue_fn = |_: &f64, patches: &[f64]| patches.iter().sum::<f64>();
        
        let safe_result = compose(&0.0, &bad_comp, glue_fn);
        assert!(safe_result.is_none(), "Operad compositor must intercept spacelike overlaps mathematically!");
    }
}
// --- end source: omega_engine_v0/operad.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l061__operad.rs bytes=1335 sha256=b9f6009a96060785979b051dd5d26261d239f9fb296d5677d943e22ba9f8f0a1
//! # L061 — Operads & Multicategories
//! status: Coal
//! An operad is a collection of operations P(n) with n inputs labeled and 1 output.
//! Composition: stick output of one operation into input of another.
//! Models: A∞-algebras, L∞-algebras, BRST complex composition.
//! Tower: down → l060 (category, composition), up → l097/bv_algebra (BV = operad)

/// An operad element: an n-ary operation.
#[derive(Debug, Clone)]
pub struct OperadElem {
    pub arity: usize,
    pub label: String,
}

/// Operadic composition: γ(f; g₁,...,gₙ) = plug gᵢ into the i-th input of f.
/// Arity result: arity(f) inputs each replaced by arity(gᵢ) inputs.
pub fn operad_compose_arity(f_arity: usize, g_arities: &[usize]) -> Option<usize> {
    if g_arities.len() != f_arity {
        return None;
    }
    Some(g_arities.iter().sum())
}

/// Associative operad Ass: P(n) = n! (all permutations = all ways to compose n inputs).
pub fn assoc_operad_dim(n: usize) -> u64 {
    (1..=n as u64).product()
}

/// Commutative operad Com: P(n) = 1 (only one way, order doesn't matter).
pub fn comm_operad_dim(_n: usize) -> u64 {
    1
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_compose_arity() {
        assert_eq!(operad_compose_arity(2, &[3, 2]), Some(5));
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l061__operad.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__types__operad.rs bytes=470 sha256=88e5488d4b57a44c995c4c510d9a86de156ddb6d2ae746a862c66366e59ccbf3
use std::collections::BTreeSet;

pub type Region = BTreeSet<usize>;

#[derive(Debug, Clone, PartialEq)]
pub struct LocalObs {
    pub region: Region,
    pub value: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct Composition {
    pub outer: Region,
    pub inners: Vec<LocalObs>,
}

#[derive(Debug, Clone, Default, PartialEq)]
pub struct OperadMetrics {
    pub success_rate: f64,
    pub mean_phi_delta: f64,
    pub rejection_rate: f64,
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__types__operad.rs
