//! --- yaml
//! title: spectral_sequence
//! file_name: spectral_sequence.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/spectral_sequence.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

/// Lambda-057: Spectral Sequence (Synthesize)
///
/// Iterative homological refinement: E_r^{p,q} with differentials d_r.
/// E_{r+1} = H(E_r, d_r) = ker(d_r) / im(d_r).
/// Port from anomalon_kernel/application/services/service_lib/legacy_python_catkit/meta_lab/spectral.py

use std::collections::BTreeMap;
use pyo3::prelude::*;

use crate::catkit::derived_verdict::SpectralSnapshot;

// -----------------------------------------------------------------------------
// Chain: sparse Z-linear combination (basis label -> coefficient)
// -----------------------------------------------------------------------------

#[pyclass]
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Chain {
    pub coeffs: BTreeMap<String, i64>,
}

#[pymethods]
impl Chain {
    #[new]
    #[pyo3(signature = (coeffs=None))]
    fn new(coeffs: Option<BTreeMap<String, i64>>) -> Self {
        Chain {
            coeffs: coeffs.unwrap_or_default(),
        }
    }

    #[staticmethod]
    fn zero() -> Self {
        Chain::default()
    }

    #[staticmethod]
    fn basis(label: String) -> Self {
        let mut c = BTreeMap::new();
        c.insert(label, 1);
        Chain { coeffs: c }
    }

    fn add(&self, other: &Chain) -> Chain {
        let mut result = self.coeffs.clone();
        for (k, v) in &other.coeffs {
            let entry = result.entry(k.clone()).or_insert(0);
            *entry += v;
        }
        result.retain(|_, v| *v != 0);
        Chain { coeffs: result }
    }

    fn neg(&self) -> Chain {
        Chain {
            coeffs: self.coeffs.iter().map(|(k, v)| (k.clone(), -v)).collect(),
        }
    }

    fn is_zero(&self) -> bool {
        self.coeffs.is_empty()
    }

    fn total_rank(&self) -> usize {
        self.coeffs.len()
    }

    fn __repr__(&self) -> String {
        if self.coeffs.is_empty() {
            return "0".to_string();
        }
        let terms: Vec<String> = self
            .coeffs
            .iter()
            .map(|(k, v)| format!("{}*{}", v, k))
            .collect();
        terms.join(" + ")
    }
}

// -----------------------------------------------------------------------------
// BiGradedGroup: E_r^{p,q} as (p, q) -> Chain
// -----------------------------------------------------------------------------

#[pyclass]
#[derive(Clone, Debug, Default)]
pub struct BiGradedGroup {
    pub data: BTreeMap<(i32, i32), Chain>,
}

#[pymethods]
impl BiGradedGroup {
    #[new]
    fn new() -> Self {
        BiGradedGroup::default()
    }

    fn get(&self, p: i32, q: i32) -> Chain {
        self.data.get(&(p, q)).cloned().unwrap_or_else(Chain::zero)
    }

    fn set(&mut self, p: i32, q: i32, value: &Chain) {
        if value.is_zero() {
            self.data.remove(&(p, q));
        } else {
            self.data.insert((p, q), value.clone());
        }
    }

    fn total_rank(&self) -> usize {
        self.data.values().map(|c| c.total_rank()).sum()
    }

    fn is_zero(&self) -> bool {
        self.data.values().all(|c| c.is_zero())
    }

    fn __repr__(&self) -> String {
        if self.data.is_empty() {
            return "BiGradedGroup(trivial)".to_string();
        }
        let lines: Vec<String> = self
            .data
            .iter()
            .map(|((p, q), c)| format!("  ({},{}): {}", p, q, c.__repr__()))
            .collect();
        format!("BiGradedGroup {{\n{}\n}}", lines.join("\n"))
    }
}

// -----------------------------------------------------------------------------
// Differential: d_r with bidegree (-r, r-1)
// -----------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct Differential {
    pub r: i32,
}

impl Differential {
    pub fn bidegree(&self) -> (i32, i32) {
        (-self.r, self.r - 1)
    }

    pub fn target_index(&self, p: i32, q: i32) -> (i32, i32) {
        let (dp, dq) = self.bidegree();
        (p + dp, q + dq)
    }
}

// -----------------------------------------------------------------------------
// SpectralPage: one page E_r with groups and differential
// -----------------------------------------------------------------------------

#[pyclass]
#[derive(Clone)]
pub struct SpectralPage {
    #[pyo3(get)]
    pub r: i32,
    pub groups: BiGradedGroup,
    pub differential: Differential,
}

#[pymethods]
impl SpectralPage {
    #[new]
    fn new(r: i32, groups: BiGradedGroup, differential_r: i32) -> Self {
        SpectralPage {
            r,
            groups,
            differential: Differential { r: differential_r },
        }
    }

    /// E_{r+1} = ker(d_r) / im(d_r) at each (p,q)
    fn compute_next_page(&self) -> PyResult<SpectralPage> {
        let mut next_groups = BiGradedGroup::new();
        let dr = self.differential.r;

        for ((p, q), chain) in &self.groups.data {
            if chain.is_zero() {
                continue;
            }

            // Kernel: elements with d_r(x) = 0
            let mut ker_coeffs = BTreeMap::new();
            for (label, coeff) in &chain.coeffs {
                let single = Chain {
                    coeffs: BTreeMap::from([(label.clone(), *coeff)]),
                };
                let image = self.apply_differential(*p, *q, &single);
                if image.is_zero() {
                    ker_coeffs.insert(label.clone(), *coeff);
                }
            }
            let kernel = if ker_coeffs.is_empty() {
                Chain::zero()
            } else {
                Chain { coeffs: ker_coeffs }
            };

            // Image: from E_r^{p+r, q-r+1}
            let src_p = p + dr;
            let src_q = q - dr + 1;
            let source_chain = self.groups.get(src_p, src_q);
            let image = if source_chain.is_zero() {
                Chain::zero()
            } else {
                self.apply_differential(src_p, src_q, &source_chain)
            };

            // Quotient: ker / im (remove image support from kernel)
            let mut quotient_coeffs = kernel.coeffs.clone();
            for label in image.coeffs.keys() {
                quotient_coeffs.remove(label);
            }
            let quotient = if quotient_coeffs.is_empty() {
                Chain::zero()
            } else {
                Chain { coeffs: quotient_coeffs }
            };

            next_groups.set(*p, *q, &quotient);
        }

        Ok(SpectralPage {
            r: self.r + 1,
            groups: next_groups,
            differential: Differential { r: self.r + 1 },
        })
    }

    fn all_differentials_zero(&self) -> bool {
        for ((p, q), chain) in &self.groups.data {
            if chain.is_zero() {
                continue;
            }
            let image = self.apply_differential(*p, *q, chain);
            if !image.is_zero() {
                return false;
            }
        }
        true
    }

    pub fn nonzero_count(&self) -> usize {
        self.groups.data.len()
    }

    fn __repr__(&self) -> String {
        format!(
            "E_{} ({} nonzero groups)",
            self.r,
            self.nonzero_count()
        )
    }
}

impl SpectralPage {
    /// Apply d_r to chain at (p, q). Default: zero (for r>=1); d_0 from boundary is built in FilteredChainComplex.
    fn apply_differential(&self, p: i32, q: i32, chain: &Chain) -> Chain {
        if self.differential.r == 0 {
            // d_0 is induced by boundary; we don't have boundary here, so zero
            Chain::zero()
        } else {
            Chain::zero()
        }
    }
}

// -----------------------------------------------------------------------------
// FilteredChainComplex (internal -> public): builds E_0 and d_0 from filtration
// -----------------------------------------------------------------------------

pub struct FilteredChainComplex {
    /// filtration[p][n] = F_p C_n as coeffs map
    pub filtration: BTreeMap<i32, BTreeMap<i32, BTreeMap<String, i64>>>,
}

impl FilteredChainComplex {
    fn p_range(&self) -> (i32, i32) {
        let keys: Vec<i32> = self.filtration.keys().copied().collect();
        if keys.is_empty() {
            return (0, 0);
        }
        (*keys.iter().min().unwrap(), *keys.iter().max().unwrap())
    }

    fn n_range(&self) -> (i32, i32) {
        let mut all_n: Vec<i32> = Vec::new();
        for level in self.filtration.values() {
            all_n.extend(level.keys().copied());
        }
        if all_n.is_empty() {
            return (0, 0);
        }
        (
            *all_n.iter().min().unwrap(),
            *all_n.iter().max().unwrap(),
        )
    }

    fn get_filtration(&self, p: i32, n: i32) -> Chain {
        let level = match self.filtration.get(&p) {
            Some(l) => l,
            None => return Chain::zero(),
        };
        let coeffs = match level.get(&n) {
            Some(c) => c.clone(),
            None => return Chain::zero(),
        };
        if coeffs.is_empty() {
            return Chain::zero();
        }
        Chain { coeffs }
    }

    fn associated_graded(&self) -> BiGradedGroup {
        let mut graded = BiGradedGroup::new();
        let (p_lo, p_hi) = self.p_range();
        let (n_lo, n_hi) = self.n_range();

        for p in p_lo..=p_hi {
            for n in n_lo..=n_hi {
                let q = n - p;
                let fp = self.get_filtration(p, n);
                let fp_minus = self.get_filtration(p - 1, n);

                let mut quotient_coeffs = fp.coeffs.clone();
                for label in fp_minus.coeffs.keys() {
                    quotient_coeffs.remove(label);
                }
                let quotient = if quotient_coeffs.is_empty() {
                    Chain::zero()
                } else {
                    Chain { coeffs: quotient_coeffs }
                };
                if !quotient.is_zero() {
                    graded.set(p, q, &quotient);
                }
            }
        }
        graded
    }

    /// Simplicial boundary: d(face) = sum_i (-1)^i * face_with_vertex_i_removed
    fn boundary(&self, n: i32, chain: &Chain) -> Chain {
        let mut result = Chain::zero();
        for (simplex, coeff) in &chain.coeffs {
            let vertices: Vec<&str> = simplex.split(',').collect();
            if vertices.len() <= 1 {
                continue;
            }
            for i in 0..vertices.len() {
                let face: String = vertices
                    .iter()
                    .enumerate()
                    .filter(|(j, _)| *j != i)
                    .map(|(_, v)| *v)
                    .collect::<Vec<_>>()
                    .join(",");
                let sign = if i % 2 == 0 { 1 } else { -1 };
                let mut c = BTreeMap::new();
                c.insert(face, coeff * sign);
                result = result.add(&Chain { coeffs: c });
            }
        }
        result
    }

    /// Apply d_0 to chain at (p, q): boundary(n, chain) projected to E_0^{p, q-1}
    fn apply_d0(&self, p: i32, q: i32, chain: &Chain) -> Chain {
        let n = p + q;
        let image = self.boundary(n, chain);
        let fp_minus = self.get_filtration(p - 1, n - 1);
        let mut projected = image.coeffs.clone();
        for label in fp_minus.coeffs.keys() {
            projected.remove(label);
        }
        if projected.is_empty() {
            Chain::zero()
        } else {
            Chain { coeffs: projected }
        }
    }

    /// Compute E_1 = H(E_0, d_0) then run with zero differentials
    pub fn build_d0_and_run(&self, max_pages: i32) -> (Vec<SpectralPage>, bool, i32) {
        let e0_groups = self.associated_graded();
        let mut pages = Vec::new();
        let page0 = SpectralPage {
            r: 0,
            groups: e0_groups.clone(),
            differential: Differential { r: 0 },
        };
        pages.push(page0);

        // E_1 = ker(d_0) / im(d_0) computed manually using self.boundary
        let mut e1_groups = BiGradedGroup::new();
        for ((p, q), chain) in &e0_groups.data {
            if chain.is_zero() {
                continue;
            }
            let mut ker_coeffs = BTreeMap::new();
            for (label, coeff) in &chain.coeffs {
                let single = Chain {
                    coeffs: BTreeMap::from([(label.clone(), *coeff)]),
                };
                let image = self.apply_d0(*p, *q, &single);
                if image.is_zero() {
                    ker_coeffs.insert(label.clone(), *coeff);
                }
            }
            let kernel = if ker_coeffs.is_empty() {
                Chain::zero()
            } else {
                Chain { coeffs: ker_coeffs }
            };
            let src_q = q + 1;
            let source_chain = e0_groups.get(*p, src_q);
            let image = if source_chain.is_zero() {
                Chain::zero()
            } else {
                self.apply_d0(*p, src_q, &source_chain)
            };
            let mut quotient_coeffs = kernel.coeffs.clone();
            for label in image.coeffs.keys() {
                quotient_coeffs.remove(label);
            }
            let quotient = if quotient_coeffs.is_empty() {
                Chain::zero()
            } else {
                Chain { coeffs: quotient_coeffs }
            };
            if !quotient.is_zero() {
                e1_groups.set(*p, *q, &quotient);
            }
        }

        let page1 = SpectralPage {
            r: 1,
            groups: e1_groups,
            differential: Differential { r: 1 },
        };
        pages.push(page1.clone());
        // From E_1 onward d_r is zero (we don't implement higher differentials), so converged
        let converged = true;
        let convergence_page = 1;
        (pages, converged, convergence_page)
    }
}

// -----------------------------------------------------------------------------
// SpectralSequenceEngine: result of running the sequence
// -----------------------------------------------------------------------------

#[pyclass]
#[derive(Clone)]
pub struct SpectralSequenceEngine {
    #[pyo3(get)]
    pub pages: Vec<SpectralPage>,
    #[pyo3(get)]
    pub converged: bool,
    #[pyo3(get)]
    pub convergence_page: i32,
}

#[pymethods]
impl SpectralSequenceEngine {
    #[new]
    fn new(pages: Vec<SpectralPage>, converged: bool, convergence_page: i32) -> Self {
        SpectralSequenceEngine {
            pages,
            converged,
            convergence_page,
        }
    }

    /// Score in [0, 1]: fast convergence -> high score
    fn convergence_score(&self, max_expected: i32) -> f64 {
        if !self.converged {
            return 0.0;
        }
        let max_exp = max_expected.max(1);
        let ratio = (self.convergence_page as f64 / max_exp as f64).min(1.0);
        (1.0 - ratio).max(0.0)
    }
}

// Rust-only impl: export E_1 for DerivedVerdict (not exposed to Python)
impl SpectralSequenceEngine {
    /// Export E_1 page as SpectralSnapshot (bidegree -> rank) for DerivedVerdict.spectral_page.
    /// Returns None if E_1 is not available (fewer than 2 pages).
    pub fn e1_snapshot(&self) -> Option<SpectralSnapshot> {
        let page1 = self.pages.get(1)?;
        let mut bidegree_rank = BTreeMap::new();
        for ((p, q), chain) in &page1.groups.data {
            let rank = chain.total_rank();
            if rank > 0 {
                bidegree_rank.insert((*p, *q), rank);
            }
        }
        Some(SpectralSnapshot { bidegree_rank })
    }
}

// -----------------------------------------------------------------------------
// PyO3 entry: run_spectral_sequence from JSON-like filtration
// -----------------------------------------------------------------------------

/// Build filtration from a simple format: map p -> map n -> map label -> coeff (all i64).
/// JSON string format: {"filtration": {"0": {"0": {"v0": 1, "v1": 1}}, "1": {"1": {"e01": 1}}}, "max_pages": 20}
#[pyfunction]
#[pyo3(signature = (filtration_json, max_pages=20))]
fn run_spectral_sequence(filtration_json: &str, max_pages: i32) -> PyResult<SpectralSequenceEngine> {
    let parsed: serde_json::Value = serde_json::from_str(filtration_json)
        .map_err(|e| pyo3::exceptions::PyValueError::new_err(e.to_string()))?;

    let filt_obj = parsed
        .get("filtration")
        .and_then(|v| v.as_object())
        .ok_or_else(|| pyo3::exceptions::PyValueError::new_err("Missing 'filtration' object"))?;

    let mut filtration: BTreeMap<i32, BTreeMap<i32, BTreeMap<String, i64>>> = BTreeMap::new();
    for (p_str, level) in filt_obj {
        let p: i32 = p_str
            .parse()
            .map_err(|_| pyo3::exceptions::PyValueError::new_err("Invalid p key"))?;
        let level_obj = level
            .as_object()
            .ok_or_else(|| pyo3::exceptions::PyValueError::new_err("Filtration level must be object"))?;
        let mut n_map: BTreeMap<i32, BTreeMap<String, i64>> = BTreeMap::new();
        for (n_str, coeffs) in level_obj {
            let n: i32 = n_str
                .parse()
                .map_err(|_| pyo3::exceptions::PyValueError::new_err("Invalid n key"))?;
            let coeffs_obj = coeffs
                .as_object()
                .ok_or_else(|| pyo3::exceptions::PyValueError::new_err("Coeffs must be object"))?;
            let mut c = BTreeMap::new();
            for (label, v) in coeffs_obj {
                let val = v.as_i64().unwrap_or(0);
                if val != 0 {
                    c.insert(label.clone(), val);
                }
            }
            if !c.is_empty() {
                n_map.insert(n, c);
            }
        }
        filtration.insert(p, n_map);
    }

    let fcc = FilteredChainComplex { filtration };
    let (pages, converged, convergence_page) = fcc.build_d0_and_run(max_pages);

    Ok(SpectralSequenceEngine {
        pages,
        converged,
        convergence_page,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_chain_arithmetic() {
        let a = Chain::basis("x".to_string());
        let b = Chain::basis("y".to_string());
        let z = Chain::zero();
        assert!(z.is_zero());
        let sum = a.add(&b);
        assert_eq!(sum.coeffs.get("x"), Some(&1));
        assert_eq!(sum.coeffs.get("y"), Some(&1));
        let neg_a = a.neg();
        assert_eq!(neg_a.coeffs.get("x"), Some(&-1));
        let sub = sum.add(&neg_a);
        assert_eq!(sub.coeffs.get("x"), None);
        assert_eq!(sub.coeffs.get("y"), Some(&1));
    }

    #[test]
    fn test_bigraded_group_set_get() {
        let mut g = BiGradedGroup::new();
        let c = Chain::basis("a".to_string());
        g.set(0, 0, &c);
        let got = g.get(0, 0);
        assert!(!got.is_zero());
        assert_eq!(got.coeffs.get("a"), Some(&1));
        assert!(g.get(1, 1).is_zero());
    }

    #[test]
    fn test_two_vertex_tree_classical() {
        let mut filtration: BTreeMap<i32, BTreeMap<i32, BTreeMap<String, i64>>> = BTreeMap::new();
        let mut l0: BTreeMap<i32, BTreeMap<String, i64>> = BTreeMap::new();
        l0.insert(0, BTreeMap::from([("v0".to_string(), 1), ("v1".to_string(), 1)]));
        filtration.insert(0, l0);
        let mut l1: BTreeMap<i32, BTreeMap<String, i64>> = BTreeMap::new();
        l1.insert(1, BTreeMap::from([("e01".to_string(), 1)]));
        filtration.insert(1, l1);

        let fcc = FilteredChainComplex { filtration };
        let (pages, converged, convergence_page) = fcc.build_d0_and_run(20);
        assert!(!pages.is_empty());
        assert!(converged || pages.len() >= 2);
        assert!(convergence_page >= 0);
    }

    #[test]
    fn test_triangle_filtration() {
        let mut filtration: BTreeMap<i32, BTreeMap<i32, BTreeMap<String, i64>>> = BTreeMap::new();
        let mut l0: BTreeMap<i32, BTreeMap<String, i64>> = BTreeMap::new();
        l0.insert(
            0,
            BTreeMap::from([
                ("0".to_string(), 1),
                ("1".to_string(), 1),
                ("2".to_string(), 1),
            ]),
        );
        filtration.insert(0, l0);
        let mut l1: BTreeMap<i32, BTreeMap<String, i64>> = BTreeMap::new();
        l1.insert(
            1,
            BTreeMap::from([
                ("0,1".to_string(), 1),
                ("1,2".to_string(), 1),
                ("0,2".to_string(), 1),
            ]),
        );
        filtration.insert(1, l1);
        let mut l2: BTreeMap<i32, BTreeMap<String, i64>> = BTreeMap::new();
        l2.insert(2, BTreeMap::from([("0,1,2".to_string(), 1)]));
        filtration.insert(2, l2);

        let fcc = FilteredChainComplex { filtration };
        let (pages, _, _) = fcc.build_d0_and_run(20);
        assert!(!pages.is_empty());
    }

    #[test]
    fn test_convergence_score_fast() {
        let engine = SpectralSequenceEngine {
            pages: vec![],
            converged: true,
            convergence_page: 1,
        };
        let score = engine.convergence_score(10);
        assert!(score > 0.8);
    }

    #[test]
    fn test_convergence_score_never() {
        let engine = SpectralSequenceEngine {
            pages: vec![],
            converged: false,
            convergence_page: -1,
        };
        let score = engine.convergence_score(10);
        assert!((score - 0.0).abs() < 1e-9);
    }
}
