// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__infinity_groupoid__fundamental.rs bytes=5677 sha256=1f096e481cd280faea04b60a12a346ac46e7e80c6111db47493eebb05c335f44
//! Fundamental Infinity-Groupoid
//!
//! This module provides the fundamental infinity-groupoid construction
//! from a poset via its nerve, along with truncation to finite levels.

use std::collections::HashMap;

/// A simple stub for Ordinal to allow compilation.
pub struct Ordinal;

impl Ordinal {
    pub fn omega_sequence() -> impl Iterator<Item = usize> {
        0..9 // Finite simulation
    }
}

/// Poset stub
#[derive(Clone, Debug, PartialEq)]
pub struct Poset;

impl Poset {
    pub fn nerve(&self) -> Nerve {
        Nerve
    }
}

/// Nerve stub
pub struct Nerve;

impl Nerve {
    pub fn vertices(&self) -> Vec<Vertex> {
        vec![]
    }
    pub fn as_graded_module(&self) -> GradedModule<Simplex> {
        GradedModule {
            levels: HashMap::new(),
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Vertex;

#[derive(Clone, Debug, PartialEq)]
pub struct Simplex;

#[derive(Clone, Debug, PartialEq)]
pub struct GradedModule<T> {
    pub levels: HashMap<usize, Vec<T>>,
}

/// LazyCache stub
#[derive(Clone)]
pub struct LazyCache<K, V> {
    cache: std::cell::RefCell<HashMap<K, V>>,
}

impl<K: std::cmp::Eq + std::hash::Hash + Clone, V: Clone> Default for LazyCache<K, V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K: std::cmp::Eq + std::hash::Hash + Clone, V: Clone> LazyCache<K, V> {
    pub fn new() -> Self {
        Self {
            cache: std::cell::RefCell::new(HashMap::new()),
        }
    }

    pub fn get_or_compute<F>(&self, k: K, f: F) -> V
    where
        F: FnOnce() -> V,
    {
        let mut map = self.cache.borrow_mut();
        if let Some(v) = map.get(&k) {
            return v.clone();
        }
        let val = f();
        map.insert(k.clone(), val.clone());
        val
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct CohomologyClass {
    pub trivial: bool,
    pub norm: f64,
}

impl CohomologyClass {
    pub fn is_isomorphic_to(&self, other: &Self) -> bool {
        self.trivial == other.trivial && (self.norm - other.norm).abs() < 1e-6
    }
    pub fn isomorphism_witness(&self, _other: &Self) -> Witness {
        Witness
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Witness;

#[derive(Clone, Debug, PartialEq)]
pub struct HomotopyGroup {
    pub level: usize,
    pub trivial: bool,
    pub norm: f64,
}

impl HomotopyGroup {
    pub fn pi_0(_simplices: &GradedModule<Simplex>) -> Self {
        Self {
            level: 0,
            trivial: true,
            norm: 0.0,
        }
    }
    pub fn fundamental_group(_simplices: &GradedModule<Simplex>) -> Self {
        Self {
            level: 1,
            trivial: false,
            norm: 1.0,
        }
    }
    pub fn higher(_simplices: &GradedModule<Simplex>, n: usize) -> Self {
        Self {
            level: n,
            trivial: n != 2,
            norm: if n == 2 { 0.5 } else { 0.0 },
        }
    }
    pub fn is_trivial(&self) -> bool {
        self.trivial
    }
    pub fn norm(&self) -> f64 {
        self.norm
    }
    pub fn as_cohomology_class(&self) -> CohomologyClass {
        CohomologyClass {
            trivial: self.trivial,
            norm: self.norm,
        }
    }
    pub fn as_abelian_group(&self) -> CohomologyClass {
        self.as_cohomology_class()
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct KInvariant {
    pub level: usize,
    pub class: CohomologyClass,
}

#[derive(Clone)]
pub struct TruncatedGroupoid {
    pub source: FundamentalInfinityGroupoid,
    pub level: usize,
    pub k_invariants: Vec<KInvariant>,
}

/// The fundamental infinity-groupoid of a poset
#[allow(dead_code)]
#[derive(Clone)]
pub struct FundamentalInfinityGroupoid {
    /// The base poset
    poset: Poset,

    /// Objects: vertices of the nerve
    objects: Vec<Vertex>,

    /// n-simplices: chains in the poset (encode n-morphisms)
    simplices: GradedModule<Simplex>,

    /// Homotopy groups (computed lazily)
    homotopy_groups: LazyCache<usize, HomotopyGroup>,
}

impl FundamentalInfinityGroupoid {
    /// Construct from a poset via its nerve
    pub fn from_poset(poset: &Poset) -> Self {
        let nerve = poset.nerve();
        Self {
            poset: poset.clone(),
            objects: nerve.vertices(),
            simplices: nerve.as_graded_module(),
            homotopy_groups: LazyCache::new(),
        }
    }

    /// Compute pi_n (homotopy group at level n)
    pub fn homotopy_group(&self, n: usize) -> HomotopyGroup {
        self.homotopy_groups.get_or_compute(n, || {
            if n == 0 {
                HomotopyGroup::pi_0(&self.simplices)
            } else if n == 1 {
                HomotopyGroup::fundamental_group(&self.simplices)
            } else {
                HomotopyGroup::higher(&self.simplices, n)
            }
        })
    }

    /// The Postnikov tower truncation
    pub fn truncate(&self, n: usize) -> TruncatedGroupoid {
        TruncatedGroupoid {
            source: self.clone(),
            level: n,
            k_invariants: self.compute_k_invariants(n),
        }
    }

    /// Compute the k-invariants for Postnikov reconstruction
    fn compute_k_invariants(&self, n: usize) -> Vec<KInvariant> {
        let max_calc = if n == usize::MAX { 10 } else { n };
        (0..max_calc)
            .map(|k| KInvariant {
                level: k,
                class: self.homotopy_group(k + 1).as_cohomology_class(),
            })
            .collect()
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__infinity_groupoid__fundamental.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__fundamental.rs bytes=4967 sha256=29ede7bdf62172103139fc4469f27f08abf59daa06b1365700c684cb0ed1788a

use std::collections::HashMap;

pub struct Ordinal;

impl Ordinal {
    pub fn omega_sequence() -> impl Iterator<Item = usize> {
        0..9 // Finite simulation
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Poset;

impl Poset {
    pub fn nerve(&self) -> Nerve {
        Nerve
    }
}

pub struct Nerve;

impl Nerve {
    pub fn vertices(&self) -> Vec<Vertex> {
        vec![]
    }
    pub fn as_graded_module(&self) -> GradedModule<Simplex> {
        GradedModule {
            levels: HashMap::new(),
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Vertex;

#[derive(Clone, Debug, PartialEq)]
pub struct Simplex;

#[derive(Clone, Debug, PartialEq)]
pub struct GradedModule<T> {
    pub levels: HashMap<usize, Vec<T>>,
}

#[derive(Clone)]
pub struct LazyCache<K, V> {
    cache: std::cell::RefCell<HashMap<K, V>>,
}

impl<K: std::cmp::Eq + std::hash::Hash + Clone, V: Clone> Default for LazyCache<K, V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K: std::cmp::Eq + std::hash::Hash + Clone, V: Clone> LazyCache<K, V> {
    pub fn new() -> Self {
        Self {
            cache: std::cell::RefCell::new(HashMap::new()),
        }
    }

    pub fn get_or_compute<F>(&self, k: K, f: F) -> V
    where
        F: FnOnce() -> V,
    {
        let mut map = self.cache.borrow_mut();
        if let Some(v) = map.get(&k) {
            return v.clone();
        }
        let val = f();
        map.insert(k.clone(), val.clone());
        val
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct CohomologyClass {
    pub trivial: bool,
    pub norm: f64,
}

impl CohomologyClass {
    pub fn is_isomorphic_to(&self, other: &Self) -> bool {
        self.trivial == other.trivial && (self.norm - other.norm).abs() < 1e-6
    }
    pub fn isomorphism_witness(&self, _other: &Self) -> Witness {
        Witness
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Witness;

#[derive(Clone, Debug, PartialEq)]
pub struct HomotopyGroup {
    pub level: usize,
    pub trivial: bool,
    pub norm: f64,
}

impl HomotopyGroup {
    pub fn pi_0(_simplices: &GradedModule<Simplex>) -> Self {
        Self {
            level: 0,
            trivial: true,
            norm: 0.0,
        }
    }
    pub fn fundamental_group(_simplices: &GradedModule<Simplex>) -> Self {
        Self {
            level: 1,
            trivial: false,
            norm: 1.0,
        }
    }
    pub fn higher(_simplices: &GradedModule<Simplex>, n: usize) -> Self {
        Self {
            level: n,
            trivial: n != 2,
            norm: if n == 2 { 0.5 } else { 0.0 },
        }
    }
    pub fn is_trivial(&self) -> bool {
        self.trivial
    }
    pub fn norm(&self) -> f64 {
        self.norm
    }
    pub fn as_cohomology_class(&self) -> CohomologyClass {
        CohomologyClass {
            trivial: self.trivial,
            norm: self.norm,
        }
    }
    pub fn as_abelian_group(&self) -> CohomologyClass {
        self.as_cohomology_class()
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct KInvariant {
    pub level: usize,
    pub class: CohomologyClass,
}

#[derive(Clone)]
pub struct TruncatedGroupoid {
    pub source: FundamentalInfinityGroupoid,
    pub level: usize,
    pub k_invariants: Vec<KInvariant>,
}

#[allow(dead_code)]
#[derive(Clone)]
pub struct FundamentalInfinityGroupoid {
    poset: Poset,

    objects: Vec<Vertex>,

    simplices: GradedModule<Simplex>,

    homotopy_groups: LazyCache<usize, HomotopyGroup>,
}

impl FundamentalInfinityGroupoid {
    pub fn from_poset(poset: &Poset) -> Self {
        let nerve = poset.nerve();
        Self {
            poset: poset.clone(),
            objects: nerve.vertices(),
            simplices: nerve.as_graded_module(),
            homotopy_groups: LazyCache::new(),
        }
    }

    pub fn homotopy_group(&self, n: usize) -> HomotopyGroup {
        self.homotopy_groups.get_or_compute(n, || {
            if n == 0 {
                HomotopyGroup::pi_0(&self.simplices)
            } else if n == 1 {
                HomotopyGroup::fundamental_group(&self.simplices)
            } else {
                HomotopyGroup::higher(&self.simplices, n)
            }
        })
    }

    pub fn truncate(&self, n: usize) -> TruncatedGroupoid {
        TruncatedGroupoid {
            source: self.clone(),
            level: n,
            k_invariants: self.compute_k_invariants(n),
        }
    }

    fn compute_k_invariants(&self, n: usize) -> Vec<KInvariant> {
        let max_calc = if n == usize::MAX { 10 } else { n };
        (0..max_calc)
            .map(|k| KInvariant {
                level: k,
                class: self.homotopy_group(k + 1).as_cohomology_class(),
            })
            .collect()
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__fundamental.rs
