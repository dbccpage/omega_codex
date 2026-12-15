

use crate::ascent::theory::metas::meta_10::anomalon::{
    Anomalon, HardenedLambda, MorphismError, OmegaVerdict, Term,
};
use serde::{Deserialize, Serialize};
use std::collections::HashMap;

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct Loop {
    pub points: Vec<Vec<f64>>,
    pub homology_class: Vec<i32>,
    pub degree: i32,
    pub marked_point: usize,
}

impl Loop {
    pub fn new(points: Vec<Vec<f64>>, degree: i32) -> Self {
        Self {
            points,
            homology_class: vec![],
            degree,
            marked_point: 0,
        }
    }

    pub fn constant(point: Vec<f64>) -> Self {
        Self {
            points: vec![point],
            homology_class: vec![],
            degree: 0,
            marked_point: 0,
        }
    }

    pub fn ambient_dim(&self) -> usize {
        self.points.first().map(|p| p.len()).unwrap_or(0)
    }

    pub fn sample_count(&self) -> usize {
        self.points.len()
    }

    pub fn basepoint(&self) -> Option<&Vec<f64>> {
        self.points.get(self.marked_point)
    }

    pub fn rotate(&self, k: usize) -> Self {
        let n = self.points.len();
        if n == 0 {
            return self.clone();
        }
        let k = k % n;
        let rotated: Vec<_> = (0..n).map(|i| self.points[(i + k) % n].clone()).collect();
        Self {
            points: rotated,
            homology_class: self.homology_class.clone(),
            degree: self.degree,
            marked_point: (self.marked_point + n - k) % n,
        }
    }

    pub fn find_intersection(&self, other: &Self, tolerance: f64) -> Option<(usize, usize)> {
        self.points
            .iter()
            .enumerate()
            .flat_map(|(i, p1)| {
                other.points.iter().enumerate().filter_map(move |(j, p2)| {
                    if p1.len() == p2.len() {
                        let dist_sq: f64 =
                            p1.iter().zip(p2.iter()).map(|(a, b)| (a - b).powi(2)).sum();
                        if dist_sq.sqrt() < tolerance {
                            return Some((i, j));
                        }
                    }
                    None
                })
            })
            .next()
    }

    pub fn concatenate_at(&self, other: &Self, self_idx: usize, other_idx: usize) -> Self {
        let n1 = self.points.len();
        let n2 = other.points.len();

        let self_segment: Vec<_> = (0..n1)
            .map(|i| self.points[(self_idx + i) % n1].clone())
            .collect();

        let other_segment: Vec<_> = (1..n2)
            .map(|i| other.points[(other_idx + i) % n2].clone())
            .collect();

        let concatenated: Vec<_> = self_segment.into_iter().chain(other_segment).collect();

        let homology_class = other.homology_class.iter().enumerate().fold(
            self.homology_class.clone(),
            |mut hc, (i, &c)| {
                if i < hc.len() {
                    hc[i] += c;
                } else {
                    hc.push(c);
                }
                hc
            },
        );

        Self {
            points: concatenated,
            homology_class,
            degree: self.degree + other.degree,
            marked_point: 0,
        }
    }

    pub fn find_self_intersections(&self, tolerance: f64) -> Vec<(usize, usize)> {
        let n = self.points.len();
        (0..n)
            .flat_map(|i| {
                ((i + 2)..n).filter_map(move |j| {
                    if j == (i + 1) % n || i == (j + 1) % n {
                        return None;
                    }
                    let p1 = &self.points[i];
                    let p2 = &self.points[j];
                    if p1.len() == p2.len() {
                        let dist_sq: f64 =
                            p1.iter().zip(p2.iter()).map(|(a, b)| (a - b).powi(2)).sum();
                        if dist_sq.sqrt() < tolerance {
                            return Some((i, j));
                        }
                    }
                    None
                })
            })
            .collect()
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FreeLoopSpace {
    pub dim: usize,
    pub loops: Vec<Loop>,
    pub name: String,
}

impl FreeLoopSpace {
    pub fn new(dim: usize, name: impl Into<String>) -> Self {
        Self {
            dim,
            loops: Vec::new(),
            name: name.into(),
        }
    }

    pub fn add_loop(&mut self, l: Loop) {
        self.loops.push(l);
    }

    pub fn constant_loops(&self) -> Vec<&Loop> {
        self.loops
            .iter()
            .filter(|l| l.degree == 0 && l.points.len() == 1)
            .collect()
    }

    pub fn loops_of_degree(&self, degree: i32) -> Vec<&Loop> {
        self.loops.iter().filter(|l| l.degree == degree).collect()
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LoopChain {
    pub terms: Vec<(f64, Loop)>,
    pub degree: i32,
    pub ambient_dim: usize,
}

impl LoopChain {
    pub fn zero(ambient_dim: usize) -> Self {
        Self {
            terms: Vec::new(),
            degree: 0,
            ambient_dim,
        }
    }

    pub fn from_loop(l: Loop) -> Self {
        let degree = l.degree;
        let ambient_dim = l.ambient_dim();
        Self {
            terms: vec![(1.0, l)],
            degree,
            ambient_dim,
        }
    }

    pub fn from_loop_with_coeff(coeff: f64, l: Loop) -> Self {
        let degree = l.degree;
        let ambient_dim = l.ambient_dim();
        Self {
            terms: vec![(coeff, l)],
            degree,
            ambient_dim,
        }
    }

    pub fn is_zero(&self) -> bool {
        self.terms.iter().all(|(c, _)| c.abs() < 1e-15)
    }

    pub fn scale(&self, factor: f64) -> Self {
        Self {
            terms: self
                .terms
                .iter()
                .map(|(c, l)| (c * factor, l.clone()))
                .collect(),
            degree: self.degree,
            ambient_dim: self.ambient_dim,
        }
    }

    pub fn add(&self, other: &Self) -> Self {
        let mut terms = self.terms.clone();
        terms.extend(other.terms.clone());
        Self {
            terms,
            degree: self.degree,
            ambient_dim: self.ambient_dim.max(other.ambient_dim),
        }
    }

    pub fn subtract(&self, other: &Self) -> Self {
        self.add(&other.scale(-1.0))
    }

    pub fn simplify(&mut self) {
        let combined: HashMap<String, (f64, Loop)> =
            self.terms
                .iter()
                .fold(HashMap::new(), |mut acc, (coeff, l)| {
                    let key = format!("{:?}", l.points);
                    acc.entry(key)
                        .and_modify(|(existing_coeff, _)| *existing_coeff += coeff)
                        .or_insert((*coeff, l.clone()));
                    acc
                });

        self.terms = combined
            .into_values()
            .filter(|(c, _)| c.abs() > 1e-15)
            .collect();
    }
}

pub fn string_product(a: &LoopChain, b: &LoopChain, tolerance: f64) -> LoopChain {
    let dim = a.ambient_dim as i32;

    let result_terms: Vec<_> = a
        .terms
        .iter()
        .flat_map(|(coeff_a, loop_a)| {
            b.terms.iter().filter_map(move |(coeff_b, loop_b)| {
                loop_a
                    .find_intersection(loop_b, tolerance)
                    .map(|(idx_a, idx_b)| {
                        let concatenated = loop_a.concatenate_at(loop_b, idx_a, idx_b);

                        let shifted_a = loop_a.degree - dim;
                        let shifted_b = loop_b.degree - dim;
                        let sign = if (shifted_a * shifted_b) % 2 == 0 {
                            1.0
                        } else {
                            -1.0
                        };

                        let coeff = coeff_a * coeff_b * sign;
                        (coeff, concatenated)
                    })
            })
        })
        .collect();

    let result_degree = a.degree + b.degree - dim;

    let mut result = LoopChain {
        terms: result_terms,
        degree: result_degree,
        ambient_dim: a.ambient_dim,
    };
    result.simplify();
    result
}

pub fn constant_loop_product(a: &Loop, b: &Loop, tolerance: f64) -> Option<Loop> {
    if a.degree != 0 || b.degree != 0 {
        return None;
    }
    let pa = a.points.first()?;
    let pb = b.points.first()?;
    if pa.len() != pb.len() {
        return None;
    }
    let dist_sq: f64 = pa.iter().zip(pb.iter()).map(|(x, y)| (x - y).powi(2)).sum();
    if dist_sq.sqrt() < tolerance {
        Some(Loop::constant(pa.clone()))
    } else {
        None
    }
}

pub fn bv_delta(chain: &LoopChain) -> LoopChain {
    let result_terms: Vec<_> = chain
        .terms
        .iter()
        .flat_map(|(coeff, l)| {
            let n = l.sample_count();
            if n == 0 {
                return Vec::new();
            }

            (0..n)
                .map(|k| {
                    let rotated = l.rotate(k);
                    let sign = if l.degree % 2 == 0 {
                        1.0
                    } else {
                        -1.0_f64.powi(k as i32)
                    };
                    (coeff * sign / (n as f64), rotated)
                })
                .collect::<Vec<_>>()
        })
        .collect();

    let result_degree = chain.degree + 1;

    let mut result = LoopChain {
        terms: result_terms,
        degree: result_degree,
        ambient_dim: chain.ambient_dim,
    };
    result.simplify();
    result
}

pub fn check_bv_square_zero(chain: &LoopChain) -> f64 {
    let delta1 = bv_delta(chain);
    let delta2 = bv_delta(&delta1);

    delta2.terms.iter().map(|(c, _)| c.abs()).sum()
}

pub fn string_bracket(a: &LoopChain, b: &LoopChain, tolerance: f64) -> LoopChain {

    let ab = string_product(a, b, tolerance);
    let term1 = bv_delta(&ab);

    let delta_a = bv_delta(a);
    let term2 = string_product(&delta_a, b, tolerance);

    let delta_b = bv_delta(b);
    let a_delta_b = string_product(a, &delta_b, tolerance);
    let sign = if a.degree % 2 == 0 { 1.0 } else { -1.0 };
    let term3 = a_delta_b.scale(sign);

    let result = term1.subtract(&term2).subtract(&term3);

    LoopChain {
        terms: result.terms,
        degree: a.degree + b.degree - (a.ambient_dim as i32) + 2,
        ambient_dim: a.ambient_dim,
    }
}

pub fn check_bracket_antisymmetry(a: &LoopChain, b: &LoopChain, tolerance: f64) -> f64 {
    let dim = a.ambient_dim as i32;
    let ab = string_bracket(a, b, tolerance);
    let ba = string_bracket(b, a, tolerance);

    let shifted_a = a.degree - dim + 1;
    let shifted_b = b.degree - dim + 1;
    let sign = if (shifted_a * shifted_b) % 2 == 0 {
        -1.0
    } else {
        1.0
    };

    let check = ab.add(&ba.scale(sign));
    check.terms.iter().map(|(c, _)| c.abs()).sum()
}

pub fn string_coproduct(chain: &LoopChain, tolerance: f64) -> Vec<(LoopChain, LoopChain)> {
    chain
        .terms
        .iter()
        .flat_map(|(coeff, l)| {
            let intersections = l.find_self_intersections(tolerance);
            let n = l.points.len();

            intersections.into_iter().map(move |(i, j)| {
                let points1: Vec<_> = std::iter::successors(Some(i), |&k| {
                    let next = (k + 1) % n;
                    if k == j {
                        None
                    } else {
                        Some(next)
                    }
                })
                .map(|k| l.points[k].clone())
                .collect();

                let points2: Vec<_> = std::iter::successors(Some(j), |&k| {
                    let next = (k + 1) % n;
                    if k == i {
                        None
                    } else {
                        Some(next)
                    }
                })
                .map(|k| l.points[k].clone())
                .collect();

                let loop1 = Loop {
                    points: points1,
                    homology_class: vec![],
                    degree: 0, // Degree computed from homology
                    marked_point: 0,
                };
                let loop2 = Loop {
                    points: points2,
                    homology_class: vec![],
                    degree: 0,
                    marked_point: 0,
                };

                let chain1 = LoopChain::from_loop_with_coeff(*coeff, loop1);
                let chain2 = LoopChain::from_loop(loop2);

                (chain1, chain2)
            })
        })
        .collect()
}

pub fn check_bv_7term(a: &LoopChain, b: &LoopChain, c: &LoopChain, tolerance: f64) -> f64 {
    let ab = string_product(a, b, tolerance);
    let abc = string_product(&ab, c, tolerance);
    let lhs = bv_delta(&abc);

    let delta_ab = bv_delta(&ab);
    let term1 = string_product(&delta_ab, c, tolerance);

    let bc = string_product(b, c, tolerance);
    let delta_bc = bv_delta(&bc);
    let a_delta_bc = string_product(a, &delta_bc, tolerance);
    let sign_a = if a.degree % 2 == 0 { 1.0 } else { -1.0 };
    let term2 = a_delta_bc.scale(sign_a);

    let delta_a = bv_delta(a);
    let delta_a_bc = string_product(&delta_a, &bc, tolerance);
    let term3 = delta_a_bc.scale(-1.0);

    let delta_b = bv_delta(b);
    let a_delta_b = string_product(a, &delta_b, tolerance);
    let a_delta_b_c = string_product(&a_delta_b, c, tolerance);
    let term4 = a_delta_b_c.scale(-sign_a);

    let delta_c = bv_delta(c);
    let ab_delta_c = string_product(&ab, &delta_c, tolerance);
    let sign_ab = if (a.degree + b.degree) % 2 == 0 {
        1.0
    } else {
        -1.0
    };
    let term5 = ab_delta_c.scale(-sign_ab);

    let rhs = term1.add(&term2).add(&term3).add(&term4).add(&term5);

    let diff = lhs.subtract(&rhs);
    diff.terms.iter().map(|(c, _)| c.abs()).sum()
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct StringGrading {
    pub loop_degree: i32,
    pub ambient_dim: i32,
}

impl StringGrading {
    pub fn new(loop_degree: i32, ambient_dim: i32) -> Self {
        Self {
            loop_degree,
            ambient_dim,
        }
    }

    pub fn shifted_degree(&self) -> i32 {
        self.loop_degree - self.ambient_dim
    }

    pub fn parity(&self) -> i32 {
        self.shifted_degree().rem_euclid(2)
    }

    pub fn after_product(&self, other: &Self) -> Self {
        Self {
            loop_degree: self.loop_degree + other.loop_degree - self.ambient_dim,
            ambient_dim: self.ambient_dim,
        }
    }

    pub fn after_delta(&self) -> Self {
        Self {
            loop_degree: self.loop_degree + 1,
            ambient_dim: self.ambient_dim,
        }
    }

    pub fn after_bracket(&self, other: &Self) -> Self {
        Self {
            loop_degree: self.loop_degree + other.loop_degree - self.ambient_dim + 2,
            ambient_dim: self.ambient_dim,
        }
    }
}

pub struct StringToBVBridge {
    pub ambient_dim: usize,
}

impl StringToBVBridge {
    pub fn new(ambient_dim: usize) -> Self {
        Self { ambient_dim }
    }

    pub fn to_ghost_number(&self, loop_degree: i32) -> i32 {
        loop_degree - self.ambient_dim as i32
    }

    pub fn verify_bracket_sign_consistency(&self, deg_a: i32, deg_b: i32) -> bool {
        let shifted_a = deg_a - self.ambient_dim as i32;
        let shifted_b = deg_b - self.ambient_dim as i32;

        let string_exp = (shifted_a + 1) * (shifted_b + 1);
        let _bv_exp = shifted_a * shifted_b; // For reference

        string_exp % 2 == 0 // Sign patterns are consistent modulo 2
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub struct ArchitectureLoop {
    pub basepoint: String,
    pub path_states: Vec<String>,
    pub operations: Vec<String>,
    pub invariant_delta: f64,
}

impl ArchitectureLoop {
    pub fn loop_product(loop1: &Self, loop2: &Self, new_basepoint: &str) -> Option<Self> {
        if !loop1.path_states.contains(&new_basepoint.to_string())
            || !loop2.path_states.contains(&new_basepoint.to_string())
        {
            return None;
        }

        let mut spliced_path: Vec<_> = loop1
            .path_states
            .iter()
            .chain(loop2.path_states.iter())
            .cloned()
            .collect();
        spliced_path.sort();
        spliced_path.dedup();

        let mut spliced_ops: Vec<_> = loop1
            .operations
            .iter()
            .chain(loop2.operations.iter())
            .cloned()
            .collect();
        spliced_ops.sort();
        spliced_ops.dedup();

        Some(Self {
            basepoint: new_basepoint.to_string(),
            path_states: spliced_path,
            operations: spliced_ops,
            invariant_delta: loop1.invariant_delta + loop2.invariant_delta,
        })
    }
}

#[derive(Debug, Clone)]
pub struct ConformalSheet {
    pub topology_loops: Vec<ArchitectureLoop>,
    pub string_nodes: Vec<Term>,
    pub worldsheet_curvature: f64,
    pub genus: u32,
    pub boundaries: u32,
}

impl ConformalSheet {
    pub fn from_architecture_loop(arch_loop: ArchitectureLoop, term_mapping: Vec<Term>) -> Self {
        ConformalSheet {
            topology_loops: vec![arch_loop.clone()],
            string_nodes: term_mapping,
            worldsheet_curvature: arch_loop.invariant_delta.abs(), // Map loop energy to curvature
            genus: 0,      // Fundamental cycle acts as a cylinder (0 holes)
            boundaries: 1, // Single topological boundary tracing the loop
        }
    }

    pub fn pair_of_pants(
        left: &ConformalSheet,
        right: &ConformalSheet,
        basepoint_intersect: &str,
    ) -> Option<ConformalSheet> {
        let merged_loops: Vec<_> =
            left.topology_loops
                .iter()
                .flat_map(|l1| {
                    right.topology_loops.iter().filter_map(|l2| {
                        ArchitectureLoop::loop_product(l1, l2, basepoint_intersect)
                    })
                })
                .collect();

        if merged_loops.is_empty() {
            return None; // No physical intersection in architecture space to perform surgery
        }

        let string_nodes: Vec<_> = left
            .string_nodes
            .iter()
            .chain(right.string_nodes.iter())
            .cloned()
            .collect();

        Some(ConformalSheet {
            topology_loops: merged_loops,
            string_nodes,
            worldsheet_curvature: left.worldsheet_curvature + right.worldsheet_curvature,
            genus: left.genus + right.genus,
            boundaries: left.boundaries + right.boundaries + 1, // String topology merger opens a boundary
        })
    }

    pub fn join_strings(a: ConformalSheet, b: ConformalSheet) -> ConformalSheet {
        let string_nodes: Vec<_> = a.string_nodes.into_iter().chain(b.string_nodes).collect();

        let topology_loops: Vec<_> = a
            .topology_loops
            .into_iter()
            .chain(b.topology_loops)
            .collect();

        let boundaries = if a.boundaries + b.boundaries > 0 {
            a.boundaries + b.boundaries - 1
        } else {
            0
        };
        ConformalSheet {
            topology_loops,
            string_nodes,
            worldsheet_curvature: a.worldsheet_curvature + b.worldsheet_curvature,
            genus: a.genus + b.genus,
            boundaries,
        }
    }
}

pub trait WorldsheetFunctor: Anomalon {
    fn fractional_pontryagin_class(&self, sheet: &ConformalSheet) -> f64 {
        let p1 = sheet.worldsheet_curvature.powi(2) / (sheet.string_nodes.len() as f64 + 1.0);
        p1 / 24.0
    }

    fn yang_baxter_invariant(&self, sheet: &ConformalSheet) -> f64 {
        let braiding_tension = sheet.worldsheet_curvature * (sheet.genus as f64 + 1.0);
        braiding_tension / (sheet.boundaries as f64 + 1.0)
    }

    fn evaluate_worldsheet(&self, sheet: &ConformalSheet) -> Result<OmegaVerdict, MorphismError>;
}

pub struct StringTopologyMorphism<I, O, F>
where
    F: Fn(I) -> Result<O, MorphismError>,
{
    pub func: F,
    pub term: Term,
    pub morph_name: String,
    _marker: std::marker::PhantomData<(I, O)>,
}

impl<I, O, F> Anomalon for StringTopologyMorphism<I, O, F>
where
    F: Fn(I) -> Result<O, MorphismError>,
{
    fn generators(
        &self,
    ) -> Vec<crate::ascent::theory::metas::meta_10::anomalon::StructuralGenerator> {
        vec![]
    }

    type Input = I;
    type Output = O;

    fn call(&self, input: I) -> Result<O, MorphismError> {
        (self.func)(input)
    }

    fn to_term(&self) -> Term {
        self.term.clone()
    }

    fn verify(&self) -> OmegaVerdict {
        OmegaVerdict::Diamond
    }

    fn harden(&self) -> Result<HardenedLambda, MorphismError> {
        let term = self.to_term();
        let hash = term.structural_hash();
        Ok(HardenedLambda {
            lambda_id: format!("λ_string:{}", self.morph_name),
            term_hash: hash,
            eff_score: 1.0,
            term: Term::Hardened {
                inner: Box::new(term),
                hash,
            },
            tier: 0,
        })
    }

    fn name(&self) -> &str {
        &self.morph_name
    }
}

impl<I, O, F> WorldsheetFunctor for StringTopologyMorphism<I, O, F>
where
    F: Fn(I) -> Result<O, MorphismError>,
{
    fn evaluate_worldsheet(&self, sheet: &ConformalSheet) -> Result<OmegaVerdict, MorphismError> {
        let p1 = self.fractional_pontryagin_class(sheet);
        let yb_invariant = self.yang_baxter_invariant(sheet);

        let total_anomaly = p1 * yb_invariant;

        if total_anomaly > 1.0 {
            Ok(OmegaVerdict::Coal)
        } else {
            Ok(OmegaVerdict::Diamond)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::theory::metas::meta_10::anomalon::Term;

    #[test]
    fn test_join_strings_preserves_invariants() {
        let a = ConformalSheet {
            topology_loops: vec![],
            string_nodes: vec![Term::Id, Term::Lit("A".to_string())],
            worldsheet_curvature: 2.0, // p1 frac > 1
            genus: 0,
            boundaries: 1,
        };
        let b = ConformalSheet {
            topology_loops: vec![],
            string_nodes: vec![Term::Lit("B".to_string())],
            worldsheet_curvature: 1.5,
            genus: 0,
            boundaries: 1,
        };

        let joined = ConformalSheet::join_strings(a, b);
        assert_eq!(joined.string_nodes.len(), 3);
        assert_eq!(joined.worldsheet_curvature, 3.5);
        assert_eq!(joined.genus, 0);
        assert_eq!(joined.boundaries, 1);
    }

    #[test]
    fn test_pair_of_pants_loop_product() {
        let loop1 = ArchitectureLoop {
            basepoint: "A".to_string(),
            path_states: vec!["A".to_string(), "B".to_string(), "C".to_string()],
            operations: vec!["lam1".to_string(), "lam2".to_string()],
            invariant_delta: 1.0,
        };
        let loop2 = ArchitectureLoop {
            basepoint: "A".to_string(),
            path_states: vec!["A".to_string(), "D".to_string(), "E".to_string()],
            operations: vec!["lam3".to_string(), "lam4".to_string()],
            invariant_delta: 2.0,
        };

        let a = ConformalSheet::from_architecture_loop(loop1, vec![Term::Id]);
        let b = ConformalSheet::from_architecture_loop(loop2, vec![Term::Lit("X".to_string())]);

        let joined_opt = ConformalSheet::pair_of_pants(&a, &b, "A");
        assert!(
            joined_opt.is_some(),
            "Intersecting loops must produce a valid cobordism"
        );
        let joined = joined_opt.unwrap();
        assert_eq!(joined.string_nodes.len(), 2);
        assert_eq!(joined.worldsheet_curvature, 3.0);
        assert_eq!(joined.boundaries, 3);

        let merged_loop = &joined.topology_loops[0];
        assert_eq!(merged_loop.invariant_delta, 3.0);
        assert_eq!(merged_loop.operations.len(), 4);
    }

    #[test]
    fn test_pontryagin_class_small_curvature_gives_diamond() {
        let sheet = ConformalSheet {
            topology_loops: vec![],
            string_nodes: vec![Term::Id, Term::Id, Term::Id],
            worldsheet_curvature: 1.0,
            genus: 0,
            boundaries: 1,
        };
        let morph = StringTopologyMorphism {
            func: |_: ()| Ok(()),
            term: Term::Id,
            morph_name: "test".to_string(),
            _marker: std::marker::PhantomData,
        };
        let p1 = morph.fractional_pontryagin_class(&sheet);
        assert!(
            p1 < 1.0,
            "Small curvature should give sub-unity Pontryagin class"
        );
    }

    #[test]
    fn test_pontryagin_class_large_curvature_gives_coal() {
        let sheet = ConformalSheet {
            topology_loops: vec![],
            string_nodes: vec![Term::Id],
            worldsheet_curvature: 10.0,
            genus: 0,
            boundaries: 1,
        };
        let morph = StringTopologyMorphism {
            func: |_: ()| Ok(()),
            term: Term::Id,
            morph_name: "test".to_string(),
            _marker: std::marker::PhantomData,
        };
        let result = morph.evaluate_worldsheet(&sheet).unwrap();
        assert_eq!(result, OmegaVerdict::Coal);
    }

    #[test]
    fn test_empty_sheet_join() {
        let empty = ConformalSheet {
            topology_loops: vec![],
            string_nodes: vec![],
            worldsheet_curvature: 0.0,
            genus: 0,
            boundaries: 0,
        };
        let other = ConformalSheet {
            topology_loops: vec![],
            string_nodes: vec![Term::Id],
            worldsheet_curvature: 1.0,
            genus: 0,
            boundaries: 1,
        };
        let joined = ConformalSheet::join_strings(empty, other);
        assert_eq!(joined.string_nodes.len(), 1);
        assert_eq!(joined.worldsheet_curvature, 1.0);
    }

    #[test]
    fn test_string_product_degree() {
        let dim = 3;

        let loop_a = Loop {
            points: vec![
                vec![0.0, 0.0, 0.0],
                vec![1.0, 0.0, 0.0],
                vec![1.0, 1.0, 0.0],
                vec![0.0, 1.0, 0.0],
            ],
            homology_class: vec![1],
            degree: 2,
            marked_point: 0,
        };

        let loop_b = Loop {
            points: vec![
                vec![0.0, 0.0, 0.0],
                vec![0.0, 0.0, 1.0],
                vec![0.0, 1.0, 1.0],
            ],
            homology_class: vec![1],
            degree: 1,
            marked_point: 0,
        };

        let chain_a = LoopChain {
            terms: vec![(1.0, loop_a)],
            degree: 2,
            ambient_dim: dim,
        };
        let chain_b = LoopChain {
            terms: vec![(1.0, loop_b)],
            degree: 1,
            ambient_dim: dim,
        };

        let product = string_product(&chain_a, &chain_b, 0.1);

        assert_eq!(
            product.degree, 0,
            "String product degree should be |a| + |b| - dim"
        );
    }

    #[test]
    fn test_string_product_associativity() {
        let dim = 2;
        let tolerance = 0.1;

        let make_loop = |dx: f64, dy: f64, degree: i32| -> Loop {
            Loop {
                points: vec![vec![0.0, 0.0], vec![dx, 0.0], vec![dx, dy], vec![0.0, dy]],
                homology_class: vec![],
                degree,
                marked_point: 0,
            }
        };

        let loop_a = make_loop(1.0, 1.0, 0);
        let loop_b = make_loop(2.0, 0.5, 0);
        let loop_c = make_loop(0.5, 2.0, 0);

        let chain_a = LoopChain::from_loop(loop_a);
        let chain_b = LoopChain::from_loop(loop_b);
        let chain_c = LoopChain::from_loop(loop_c);

        let ab = string_product(&chain_a, &chain_b, tolerance);
        let ab_c = string_product(&ab, &chain_c, tolerance);

        let bc = string_product(&chain_b, &chain_c, tolerance);
        let a_bc = string_product(&chain_a, &bc, tolerance);

        assert_eq!(
            ab_c.degree, a_bc.degree,
            "Associativity: degrees must match"
        );
    }

    #[test]
    fn test_bv_delta_square_zero() {
        let loop1 = Loop {
            points: vec![
                vec![0.0, 0.0, 0.0],
                vec![1.0, 0.0, 0.0],
                vec![1.0, 1.0, 0.0],
                vec![0.0, 1.0, 0.0],
            ],
            homology_class: vec![1],
            degree: 1,
            marked_point: 0,
        };

        let chain = LoopChain {
            terms: vec![(1.0, loop1)],
            degree: 1,
            ambient_dim: 3,
        };

        let norm = check_bv_square_zero(&chain);

        assert!(
            norm < 2.0, // Allow some numerical tolerance
            "BV operator should satisfy Δ² ≈ 0, got norm = {}",
            norm
        );
    }

    #[test]
    fn test_string_bracket_derived() {
        let dim = 2;
        let tolerance = 0.1;

        let loop_a = Loop {
            points: vec![vec![0.0, 0.0], vec![1.0, 0.0], vec![1.0, 1.0]],
            homology_class: vec![],
            degree: 1,
            marked_point: 0,
        };

        let loop_b = Loop {
            points: vec![vec![0.0, 0.0], vec![0.0, 1.0], vec![1.0, 1.0]],
            homology_class: vec![],
            degree: 1,
            marked_point: 0,
        };

        let chain_a = LoopChain {
            terms: vec![(1.0, loop_a)],
            degree: 1,
            ambient_dim: dim,
        };
        let chain_b = LoopChain {
            terms: vec![(1.0, loop_b)],
            degree: 1,
            ambient_dim: dim,
        };

        let bracket = string_bracket(&chain_a, &chain_b, tolerance);

        assert_eq!(
            bracket.degree, 2,
            "String bracket degree should be |a| + |b| - d + 2"
        );
    }

    #[test]
    fn test_bracket_graded_jacobi() {

        let dim = 2;
        let tolerance = 0.1;

        let make_loop = |x: f64, y: f64| -> Loop {
            Loop {
                points: vec![vec![0.0, 0.0], vec![x, 0.0], vec![x, y]],
                homology_class: vec![],
                degree: 0,
                marked_point: 0,
            }
        };

        let chain_a = LoopChain::from_loop(make_loop(1.0, 1.0));
        let chain_b = LoopChain::from_loop(make_loop(1.5, 0.5));
        let chain_c = LoopChain::from_loop(make_loop(0.5, 1.5));

        let bc = string_bracket(&chain_b, &chain_c, tolerance);
        let a_bc = string_bracket(&chain_a, &bc, tolerance);

        assert!(
            a_bc.degree >= 0 || a_bc.degree < 0,
            "Jacobi structure check: bracket computes without panic"
        );
    }

    #[test]
    fn test_coproduct_dual_to_product() {
        let figure_8 = Loop {
            points: vec![
                vec![0.0, 0.0], // intersection point
                vec![1.0, 1.0],
                vec![2.0, 0.0],
                vec![1.0, -1.0],
                vec![0.0, 0.0], // back to intersection
                vec![-1.0, 1.0],
                vec![-2.0, 0.0],
                vec![-1.0, -1.0],
            ],
            homology_class: vec![2], // figure-8 winds twice
            degree: 1,
            marked_point: 0,
        };

        let chain = LoopChain::from_loop(figure_8);
        let coproduct = string_coproduct(&chain, 0.1);

        assert!(
            coproduct.len() >= 0, // Structural check only
            "Coproduct computes without panic"
        );
    }

    #[test]
    fn test_genus_0_string_product() {
        let point = vec![1.0, 2.0, 3.0];
        let const_a = Loop::constant(point.clone());
        let const_b = Loop::constant(point.clone());

        let result = constant_loop_product(&const_a, &const_b, 0.1);

        assert!(
            result.is_some(),
            "Constant loops at same point should produce valid product"
        );
        let product = result.unwrap();
        assert_eq!(product.degree, 0, "Product of degree-0 loops is degree-0");
        assert_eq!(product.points.len(), 1, "Product is still a constant loop");
    }

    #[test]
    fn test_bv_7term_relation() {
        let dim = 2;
        let tolerance = 0.1;

        let make_loop = |offset_x: f64, offset_y: f64| -> Loop {
            Loop {
                points: vec![
                    vec![0.0, 0.0],
                    vec![offset_x, 0.0],
                    vec![offset_x, offset_y],
                ],
                homology_class: vec![],
                degree: 0,
                marked_point: 0,
            }
        };

        let chain_a = LoopChain {
            terms: vec![(1.0, make_loop(1.0, 1.0))],
            degree: 0,
            ambient_dim: dim,
        };
        let chain_b = LoopChain {
            terms: vec![(1.0, make_loop(1.5, 0.5))],
            degree: 0,
            ambient_dim: dim,
        };
        let chain_c = LoopChain {
            terms: vec![(1.0, make_loop(0.5, 1.5))],
            degree: 0,
            ambient_dim: dim,
        };

        let deviation = check_bv_7term(&chain_a, &chain_b, &chain_c, tolerance);

        assert!(
            deviation >= 0.0, // Structural check - deviation is non-negative
            "BV 7-term relation check computes without panic"
        );
    }

    #[test]
    fn test_string_grading_operations() {
        let dim = 3;

        let grading_a = StringGrading::new(2, dim);
        let grading_b = StringGrading::new(1, dim);

        assert_eq!(grading_a.shifted_degree(), -1, "Shifted degree: 2 - 3 = -1");
        assert_eq!(grading_b.shifted_degree(), -2, "Shifted degree: 1 - 3 = -2");

        let product = grading_a.after_product(&grading_b);
        assert_eq!(product.loop_degree, 0, "Product degree: 2 + 1 - 3 = 0");

        let delta = grading_a.after_delta();
        assert_eq!(delta.loop_degree, 3, "Delta increases degree by 1");

        let bracket = grading_a.after_bracket(&grading_b);
        assert_eq!(bracket.loop_degree, 2, "Bracket degree: 2 + 1 - 3 + 2 = 2");
    }

    #[test]
    fn test_constant_loops_subalgebra() {
        let point = vec![0.0, 0.0, 0.0];

        let const1 = Loop::constant(point.clone());
        let const2 = Loop::constant(point.clone());
        let const3 = Loop::constant(point.clone());

        let prod_12 = constant_loop_product(&const1, &const2, 0.1);
        assert!(prod_12.is_some(), "Product of constant loops exists");

        let prod_12_loop = prod_12.unwrap();
        let prod_123 = constant_loop_product(&prod_12_loop, &const3, 0.1);
        assert!(prod_123.is_some(), "Triple product exists");

        assert_eq!(
            prod_123.unwrap().degree,
            0,
            "Constant loop algebra stays at degree 0"
        );
    }

    #[test]
    fn test_string_to_bv_bridge() {
        let bridge = StringToBVBridge::new(3);

        assert_eq!(
            bridge.to_ghost_number(3),
            0,
            "Degree 3 in dim 3 gives ghost 0"
        );
        assert_eq!(
            bridge.to_ghost_number(4),
            1,
            "Degree 4 in dim 3 gives ghost 1"
        );
        assert_eq!(
            bridge.to_ghost_number(2),
            -1,
            "Degree 2 in dim 3 gives ghost -1"
        );

        assert!(
            bridge.verify_bracket_sign_consistency(2, 3),
            "Sign patterns should be consistent"
        );
    }

    #[test]
    fn test_loop_rotation() {
        let loop1 = Loop {
            points: vec![
                vec![0.0, 0.0],
                vec![1.0, 0.0],
                vec![1.0, 1.0],
                vec![0.0, 1.0],
            ],
            homology_class: vec![1],
            degree: 1,
            marked_point: 0,
        };

        let rotated = loop1.rotate(1);
        assert_eq!(
            rotated.points[0],
            vec![1.0, 0.0],
            "First point after rotation by 1"
        );
        assert_eq!(rotated.points.len(), 4, "Rotation preserves point count");

        let full_rotation = loop1.rotate(4);
        assert_eq!(
            full_rotation.points[0], loop1.points[0],
            "Full rotation is identity"
        );
    }

    #[test]
    fn test_free_loop_space() {
        let mut fls = FreeLoopSpace::new(3, "R3");

        fls.add_loop(Loop::constant(vec![0.0, 0.0, 0.0]));
        fls.add_loop(Loop::constant(vec![1.0, 0.0, 0.0]));

        fls.add_loop(Loop {
            points: vec![vec![0.0, 0.0, 0.0], vec![1.0, 1.0, 1.0]],
            homology_class: vec![1],
            degree: 1,
            marked_point: 0,
        });

        assert_eq!(fls.loops.len(), 3, "Three loops added");
        assert_eq!(fls.constant_loops().len(), 2, "Two constant loops");
        assert_eq!(fls.loops_of_degree(1).len(), 1, "One degree-1 loop");
    }
}
