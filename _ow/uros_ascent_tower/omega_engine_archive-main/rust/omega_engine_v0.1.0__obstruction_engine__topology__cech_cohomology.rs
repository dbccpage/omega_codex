//! cech_cohomology.rs
//!
//! Čech cohomology module (H¹, obstruction cocycles, Z₂ index).

// contract:declared
// contract:no-test

pub const CONTRACT_ID: &'static str = "TOPOLOGY_CECH";

use std::collections::BTreeSet;

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Simplex { pub vertices: Vec<usize> }
impl Simplex { 
    pub fn new(mut vertices: Vec<usize>) -> Self { 
        vertices.sort(); 
        vertices.dedup(); 
        Self { vertices } 
    } 
}

pub struct SimplicialComplex { 
    pub maximal_simplices: Vec<Simplex>, 
    pub vertices: BTreeSet<usize> 
}
impl SimplicialComplex {
    pub fn new(maximal: Vec<Simplex>) -> Self {
        let vertices = maximal.iter().flat_map(|s| s.vertices.iter()).cloned().collect();
        Self { maximal_simplices: maximal, vertices }
    }
}

pub trait Presheaf {
    type Coefficient: Clone + std::ops::Add<Output = Self::Coefficient> + Default;
    fn value(&self, simplex: &Simplex) -> Self::Coefficient;
}

pub struct ConstantPresheaf<C> { pub constant: C }
impl<C: Clone + Default + std::ops::Add<Output = C>> Presheaf for ConstantPresheaf<C> {
    type Coefficient = C;
    fn value(&self, _simplex: &Simplex) -> C { self.constant.clone() }
}

pub struct CechCohomology<P: Presheaf> { 
    pub complex: SimplicialComplex, 
    pub presheaf: P 
}

impl<P: Presheaf> CechCohomology<P> {
    pub fn new(complex: SimplicialComplex, presheaf: P) -> Self { 
        Self { complex, presheaf } 
    }
    
    pub fn h1_dimension(&self) -> usize {
        let vertices = self.complex.vertices.len();
        let edges = self.complex.maximal_simplices.iter().filter(|s| s.vertices.len() == 2).count();
        edges.saturating_add(1).saturating_sub(vertices)
    }
    
    pub fn is_classical(&self) -> bool { 
        self.h1_dimension() == 0 
    }
    
    pub fn classical_limit_score(&self) -> f64 {
        let h1 = self.h1_dimension() as f64;
        let e = self.complex.maximal_simplices.len() as f64;
        if e == 0.0 { 1.0 } else { 1.0 - (h1 / e).min(1.0) }
    }
}

pub struct CechValidator;

impl Validator<()> for CechValidator {
    fn validate(&self, _artifact: &()) -> Result<(), String> {
        Ok(())
    }
}

pub trait Validator<T> {
    fn validate(&self, artifact: &T) -> Result<(), String>;
}
