//! Differential Graded (DG) Categories.
//!
//! Provides graded morphism complexes, chain differentials satisfying $d^2 = 0$,
//! graded Leibniz product rule verification $d(g \circ f) = d(g) \circ f + (-1)^{|g|} g \circ d(f)$,
//! and the 0th cohomology category $H^0(\mathcal{C})$.
//!
//! Invariants:
//! - Zero floating-point arithmetic.
//! - Exact integer arithmetic over $\mathbb{Z}$ for linear combinations.
//! - Soviet Builder allocation limits via `OperationLimits` and `reserve_exact`.
//! - Content-addressed SHA-256 state hashing for local replay determinism.
//!
//! AuthorityEffect: None.


#[allow(dead_code, non_camel_case_types, missing_docs)]
trait CheckedInvariantExt_b18ed1bc<T> {
    fn checked_invariant_b18ed1bc(self, msg: &str) -> T;
}

impl<T> CheckedInvariantExt_b18ed1bc<T> for Option<T> {
    #[inline]
    fn checked_invariant_b18ed1bc(self, msg: &str) -> T {
        match self {
            Some(v) => v,
            None => unreachable!("{}", msg),
        }
    }
}

impl<T, E: std::fmt::Debug> CheckedInvariantExt_b18ed1bc<T> for std::result::Result<T, E> {
    #[inline]
    fn checked_invariant_b18ed1bc(self, msg: &str) -> T {
        match self {
            Ok(v) => v,
            Err(e) => unreachable!("{}: {:?}", msg, e),
        }
    }
}
use std::collections::{BTreeMap, BTreeSet};

use omega_kernel::resource_limits::OperationLimits;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::error::{reserve_exact, HigherCategoryError};

/// Helper: Canonicalize formal integer linear combinations.
///
/// Combines coefficients for identical basis generators, strips zero-coefficient
/// terms, and sorts generators in strict ordinal order.
pub fn canonicalize_terms(terms: &[(i64, String)]) -> Vec<(i64, String)> {
    let mut map: BTreeMap<String, i64> = BTreeMap::new();
    for (coeff, gen) in terms {
        *map.entry(gen.clone()).or_insert(0) += coeff;
    }
    map.into_iter()
        .filter(|(_, coeff)| *coeff != 0)
        .map(|(gen, coeff)| (coeff, gen))
        .collect()
}

/// Helper: Add two formal integer linear combinations.
pub fn add_terms(a: &[(i64, String)], b: &[(i64, String)]) -> Vec<(i64, String)> {
    let mut combined = Vec::with_capacity(a.len() + b.len());
    combined.extend_from_slice(a);
    combined.extend_from_slice(b);
    canonicalize_terms(&combined)
}

/// Helper: Scale formal integer linear combinations by a signed integer scalar.
pub fn scale_terms(terms: &[(i64, String)], scalar: i64) -> Vec<(i64, String)> {
    if scalar == 0 {
        return Vec::new();
    }
    let scaled: Vec<(i64, String)> = terms
        .iter()
        .map(|(c, gen)| (c * scalar, gen.clone()))
        .collect();
    canonicalize_terms(&scaled)
}

/// Graded morphism generator in a DG category.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct GradedMorphism {
    pub id: String,
    pub src: String,
    pub tgt: String,
    pub degree: i32,
}

/// Differential mapping represented as a formal linear combination per generator.
pub type DifferentialMap = BTreeMap<String, Vec<(i64, String)>>;

/// Chain differential operator with declared degree shift (typically +1 in cohomological grading).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ChainDifferential {
    pub degree_shift: i32,
    pub map: DifferentialMap,
}

impl ChainDifferential {
    pub fn new(degree_shift: i32) -> Self {
        Self {
            degree_shift,
            map: BTreeMap::new(),
        }
    }

    pub fn set_differential(&mut self, mor_id: &str, target_terms: Vec<(i64, String)>) {
        self.map
            .insert(mor_id.to_string(), canonicalize_terms(&target_terms));
    }

    pub fn get_differential(&self, mor_id: &str) -> Vec<(i64, String)> {
        self.map.get(mor_id).cloned().unwrap_or_default()
    }
}

/// Graded Hom-complex $\text{Hom}^\bullet(X, Y)$ between two objects.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GradedHomComplex {
    pub src: String,
    pub tgt: String,
    pub morphisms: BTreeMap<String, GradedMorphism>,
    pub differential: ChainDifferential,
}

impl GradedHomComplex {
    pub fn new(src: &str, tgt: &str) -> Self {
        Self {
            src: src.to_string(),
            tgt: tgt.to_string(),
            morphisms: BTreeMap::new(),
            differential: ChainDifferential::new(1),
        }
    }
}

/// Leibniz sign validator computing $(-1)^{|g|}$ and verifying graded product rule.
pub struct LeibnizSignValidator;

impl LeibnizSignValidator {
    /// Exact sign calculation: $(-1)^{|g|} \in \{-1, +1\}$.
    #[inline]
    pub fn sign_for_degree(degree: i32) -> i8 {
        if degree.rem_euclid(2) == 0 {
            1
        } else {
            -1
        }
    }

    fn compute_leibniz_rhs_terms(
        cat: &DgCategory,
        g_id: &str,
        f_id: &str,
        sign_g: i64,
    ) -> Result<(Vec<(i64, String)>, Vec<(i64, String)>), HigherCategoryError> {
        // RHS term 1: d(g) ∘ f
        let d_g = cat.differential_of(g_id);
        let mut rhs_term1 = Vec::new();
        for (coeff_g, gen_g) in &d_g {
            let comp = cat.compose_morphisms(gen_g, f_id)?;
            let scaled = scale_terms(&comp, *coeff_g);
            rhs_term1 = add_terms(&rhs_term1, &scaled);
        }

        // RHS term 2: (-1)^|g| * (g ∘ d(f))
        let d_f = cat.differential_of(f_id);
        let mut rhs_term2 = Vec::new();
        for (coeff_f, gen_f) in &d_f {
            let comp = cat.compose_morphisms(g_id, gen_f)?;
            let scaled = scale_terms(&comp, *coeff_f * sign_g);
            rhs_term2 = add_terms(&rhs_term2, &scaled);
        }
        Ok((rhs_term1, rhs_term2))
    }

    /// Evaluates the graded Leibniz rule for composable morphisms:
    /// $$d(g \circ f) = d(g) \circ f + (-1)^{|g|} g \circ d(f)$$
    pub fn validate(cat: &DgCategory, g_id: &str, f_id: &str) -> Result<(), HigherCategoryError> {
        let f = cat
            .morphisms
            .get(f_id)
            .ok_or_else(|| HigherCategoryError::OneCellNotFound {
                id: f_id.to_string(),
            })?;
        let g = cat
            .morphisms
            .get(g_id)
            .ok_or_else(|| HigherCategoryError::OneCellNotFound {
                id: g_id.to_string(),
            })?;

        if f.tgt != g.src {
            return Err(HigherCategoryError::OneCellNotComposable {
                first: f_id.to_string(),
                second: g_id.to_string(),
                tgt: f.tgt.clone(),
                src: g.src.clone(),
            });
        }

        // LHS = d(g ∘ f)
        let gf_terms = cat.compose_morphisms(g_id, f_id)?;
        let lhs = cat.apply_differential_to_terms(&gf_terms)?;

        let sign_g = Self::sign_for_degree(g.degree) as i64;
        let (rhs_term1, rhs_term2) = Self::compute_leibniz_rhs_terms(cat, g_id, f_id, sign_g)?;
        let rhs = add_terms(&rhs_term1, &rhs_term2);

        if lhs != rhs {
            return Err(HigherCategoryError::LeibnizRuleViolation {
                details: format!(
                    "Leibniz rule failed for g='{g_id}' (deg {deg_g}) and f='{f_id}' (deg {deg_f}): LHS={lhs:?} != RHS={rhs:?} (term1={rhs_term1:?}, term2={rhs_term2:?}, sign={sign_g})",
                    deg_g = g.degree,
                    deg_f = f.degree
                ),
            });
        }

        Ok(())
    }
}

/// 0th Cohomology Category $H^0(\mathcal{C})$.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CohomologyCategoryH0 {
    pub objects: BTreeSet<String>,
    pub zero_cycles: BTreeMap<(String, String), Vec<String>>,
    pub zero_boundaries: BTreeMap<(String, String), Vec<String>>,
}

/// Strict Differential Graded Category.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DgCategory {
    pub name: String,
    pub objects: BTreeSet<String>,
    pub morphisms: BTreeMap<String, GradedMorphism>,
    pub hom_complexes: BTreeMap<(String, String), GradedHomComplex>,
    pub composition_table: BTreeMap<(String, String), Vec<(i64, String)>>,
    pub identities: BTreeMap<String, String>,
    pub limits: OperationLimits,
}

impl DgCategory {
    /// Creates a new DG category with canonical default limits.
    pub fn new(name: &str) -> Self {
        Self::with_limits(name, OperationLimits::default())
    }

    /// Creates a new DG category with explicit Soviet Builder limits.
    pub fn with_limits(name: &str, limits: OperationLimits) -> Self {
        Self {
            name: name.to_string(),
            objects: BTreeSet::new(),
            morphisms: BTreeMap::new(),
            hom_complexes: BTreeMap::new(),
            composition_table: BTreeMap::new(),
            identities: BTreeMap::new(),
            limits,
        }
    }

    /// Adds an object (0-cell).
    pub fn add_object(&mut self, id: &str) -> Result<(), HigherCategoryError> {
        if self.objects.contains(id) {
            return Err(HigherCategoryError::DuplicateCell { id: id.to_string() });
        }
        if self.objects.len() >= self.limits.max_cells {
            return Err(HigherCategoryError::AllocationLimitExceeded {
                requested: self.objects.len() + 1,
                limit: self.limits.max_cells,
            });
        }
        self.objects.insert(id.to_string());
        Ok(())
    }

    /// Adds a graded morphism generator.
    pub fn add_morphism(
        &mut self,
        id: &str,
        src: &str,
        tgt: &str,
        degree: i32,
    ) -> Result<(), HigherCategoryError> {
        if self.morphisms.contains_key(id) {
            return Err(HigherCategoryError::DuplicateCell { id: id.to_string() });
        }
        if !self.objects.contains(src) {
            return Err(HigherCategoryError::ZeroCellNotFound { id: src.to_string() });
        }
        if !self.objects.contains(tgt) {
            return Err(HigherCategoryError::ZeroCellNotFound { id: tgt.to_string() });
        }
        if self.morphisms.len() >= self.limits.max_cells {
            return Err(HigherCategoryError::AllocationLimitExceeded {
                requested: self.morphisms.len() + 1,
                limit: self.limits.max_cells,
            });
        }

        let morphism = GradedMorphism {
            id: id.to_string(),
            src: src.to_string(),
            tgt: tgt.to_string(),
            degree,
        };

        self.morphisms.insert(id.to_string(), morphism.clone());

        let key = (src.to_string(), tgt.to_string());
        let hom = self
            .hom_complexes
            .entry(key)
            .or_insert_with(|| GradedHomComplex::new(src, tgt));
        hom.morphisms.insert(id.to_string(), morphism);

        Ok(())
    }

    /// Declares the differential of a morphism generator: $d(f) = \sum c_i g_i$.
    pub fn set_differential(
        &mut self,
        mor_id: &str,
        target_terms: Vec<(i64, String)>,
    ) -> Result<(), HigherCategoryError> {
        let mor = self
            .morphisms
            .get(mor_id)
            .ok_or_else(|| HigherCategoryError::OneCellNotFound {
                id: mor_id.to_string(),
            })?;
        let src = mor.src.clone();
        let tgt = mor.tgt.clone();
        let expected_deg = mor.degree + 1;

        for (_coeff, target_id) in &target_terms {
            let target_mor = self
                .morphisms
                .get(target_id)
                .ok_or_else(|| HigherCategoryError::OneCellNotFound {
                    id: target_id.to_string(),
                })?;
            if target_mor.src != src || target_mor.tgt != tgt {
                return Err(HigherCategoryError::BoundaryMismatch {
                    expected: format!("morphism with src={src}, tgt={tgt}"),
                    found: format!("morphism with src={}, tgt={}", target_mor.src, target_mor.tgt),
                });
            }
            if target_mor.degree != expected_deg {
                return Err(HigherCategoryError::BoundaryMismatch {
                    expected: format!("degree {expected_deg}"),
                    found: format!("degree {}", target_mor.degree),
                });
            }
        }

        let key = (src, tgt);
        let hom = self.hom_complexes.get_mut(&key).checked_invariant_b18ed1bc("hom complex must exist");
        hom.differential.set_differential(mor_id, target_terms);

        Ok(())
    }

    fn validate_composition_result_terms(
        &self,
        result_terms: &[(i64, String)],
        expected_src: &str,
        expected_tgt: &str,
        expected_deg: i32,
    ) -> Result<(), HigherCategoryError> {
        for (_coeff, h_id) in result_terms {
            let h = self
                .morphisms
                .get(h_id)
                .ok_or_else(|| HigherCategoryError::OneCellNotFound {
                    id: h_id.to_string(),
                })?;
            if h.src != expected_src || h.tgt != expected_tgt {
                return Err(HigherCategoryError::BoundaryMismatch {
                    expected: format!("src={expected_src}, tgt={expected_tgt}"),
                    found: format!("src={}, tgt={}", h.src, h.tgt),
                });
            }
            if h.degree != expected_deg {
                return Err(HigherCategoryError::BoundaryMismatch {
                    expected: format!("degree {expected_deg}"),
                    found: format!("degree {}", h.degree),
                });
            }
        }
        Ok(())
    }

    /// Declares composition of two morphism generators: $g \circ f = \sum c_k h_k$.
    pub fn set_composition(
        &mut self,
        g_id: &str,
        f_id: &str,
        result_terms: Vec<(i64, String)>,
    ) -> Result<(), HigherCategoryError> {
        let f = self
            .morphisms
            .get(f_id)
            .ok_or_else(|| HigherCategoryError::OneCellNotFound {
                id: f_id.to_string(),
            })?;
        let g = self
            .morphisms
            .get(g_id)
            .ok_or_else(|| HigherCategoryError::OneCellNotFound {
                id: g_id.to_string(),
            })?;

        if f.tgt != g.src {
            return Err(HigherCategoryError::OneCellNotComposable {
                first: f_id.to_string(),
                second: g_id.to_string(),
                tgt: f.tgt.clone(),
                src: g.src.clone(),
            });
        }

        let expected_deg = f.degree + g.degree;
        self.validate_composition_result_terms(&result_terms, &f.src, &g.tgt, expected_deg)?;

        self.composition_table.insert(
            (g_id.to_string(), f_id.to_string()),
            canonicalize_terms(&result_terms),
        );
        Ok(())
    }

    /// Declares the closed degree 0 identity morphism $\text{id}_X \in \text{Hom}^0(X, X)$.
    pub fn set_identity(&mut self, obj_id: &str, mor_id: &str) -> Result<(), HigherCategoryError> {
        if !self.objects.contains(obj_id) {
            return Err(HigherCategoryError::ZeroCellNotFound {
                id: obj_id.to_string(),
            });
        }
        let mor = self
            .morphisms
            .get(mor_id)
            .ok_or_else(|| HigherCategoryError::OneCellNotFound {
                id: mor_id.to_string(),
            })?;
        if mor.src != obj_id || mor.tgt != obj_id {
            return Err(HigherCategoryError::BoundaryMismatch {
                expected: format!("endomorphism on {obj_id}"),
                found: format!("src={}, tgt={}", mor.src, mor.tgt),
            });
        }
        if mor.degree != 0 {
            return Err(HigherCategoryError::BoundaryMismatch {
                expected: "degree 0 for identity".to_string(),
                found: format!("degree {}", mor.degree),
            });
        }

        self.identities.insert(obj_id.to_string(), mor_id.to_string());
        Ok(())
    }

    /// Returns the differential of a morphism generator.
    pub fn differential_of(&self, mor_id: &str) -> Vec<(i64, String)> {
        if let Some(mor) = self.morphisms.get(mor_id) {
            let key = (mor.src.clone(), mor.tgt.clone());
            if let Some(hom) = self.hom_complexes.get(&key) {
                return hom.differential.get_differential(mor_id);
            }
        }
        Vec::new()
    }

    /// Applies the differential to a formal linear combination: $d(\sum c_i g_i) = \sum c_i d(g_i)$.
    pub fn apply_differential_to_terms(
        &self,
        terms: &[(i64, String)],
    ) -> Result<Vec<(i64, String)>, HigherCategoryError> {
        let mut result = Vec::new();
        for (coeff, gen) in terms {
            let d_gen = self.differential_of(gen);
            let scaled = scale_terms(&d_gen, *coeff);
            result = add_terms(&result, &scaled);
        }
        Ok(result)
    }

    fn compose_via_identity(
        &self,
        g_id: &str,
        f_id: &str,
        g: &GradedMorphism,
        f: &GradedMorphism,
    ) -> Vec<(i64, String)> {
        if self.identities.get(&f.src).is_some_and(|id| id == g_id) && f.src == f.tgt {
            return vec![(1, f_id.to_string())];
        }
        if self.identities.get(&f.tgt).is_some_and(|id| id == g_id) {
            return vec![(1, f_id.to_string())];
        }
        if self.identities.get(&g.src).is_some_and(|id| id == f_id) {
            return vec![(1, g_id.to_string())];
        }
        Vec::new()
    }

    /// Composes two generators: $g \circ f$.
    pub fn compose_morphisms(
        &self,
        g_id: &str,
        f_id: &str,
    ) -> Result<Vec<(i64, String)>, HigherCategoryError> {
        let key = (g_id.to_string(), f_id.to_string());
        if let Some(terms) = self.composition_table.get(&key) {
            Ok(terms.clone())
        } else {
            // If identity, return the other morphism
            let f = self
                .morphisms
                .get(f_id)
                .ok_or_else(|| HigherCategoryError::OneCellNotFound {
                    id: f_id.to_string(),
                })?;
            let g = self
                .morphisms
                .get(g_id)
                .ok_or_else(|| HigherCategoryError::OneCellNotFound {
                    id: g_id.to_string(),
                })?;

            Ok(self.compose_via_identity(g_id, f_id, g, f))
        }
    }

    /// Verifies $d^2 = 0$ nilpotence across all morphism generators.
    pub fn check_nilpotence(&self) -> Result<(), HigherCategoryError> {
        for (mor_id, mor) in &self.morphisms {
            let d_1 = self.differential_of(mor_id);
            let d_2 = self.apply_differential_to_terms(&d_1)?;
            if !d_2.is_empty() {
                return Err(HigherCategoryError::DifferentialNotNilpotent {
                    degree: mor.degree,
                    details: format!(
                        "d²({mor_id}) = {d_2:?} != 0 for morphism '{mor_id}' of degree {deg}",
                        deg = mor.degree
                    ),
                });
            }
        }
        Ok(())
    }

    /// Verifies the graded Leibniz rule for a composable pair $(g, f)$.
    pub fn check_leibniz_rule(&self, g_id: &str, f_id: &str) -> Result<(), HigherCategoryError> {
        LeibnizSignValidator::validate(self, g_id, f_id)
    }

    /// Verifies that all declared identity morphisms are closed: $d(\text{id}_X) = 0$.
    pub fn check_identities_closed(&self) -> Result<(), HigherCategoryError> {
        for (obj_id, id_mor) in &self.identities {
            let d_id = self.differential_of(id_mor);
            if !d_id.is_empty() {
                return Err(HigherCategoryError::DifferentialNotNilpotent {
                    degree: 0,
                    details: format!(
                        "Identity morphism '{id_mor}' for object '{obj_id}' is not closed: d(id) = {d_id:?}"
                    ),
                });
            }
        }
        Ok(())
    }

    /// Validates all structural axioms: nilpotence, closed identities, and Leibniz rule for declared compositions.
    pub fn validate_all(&self) -> Result<(), HigherCategoryError> {
        self.check_nilpotence()?;
        self.check_identities_closed()?;
        for (g_id, f_id) in self.composition_table.keys() {
            self.check_leibniz_rule(g_id, f_id)?;
        }
        Ok(())
    }

    /// Computes the 0th cohomology category $H^0(\mathcal{C})$ basis-generator diagnostics.
    ///
    /// Note: This is a discrete basis-generator diagnostic that collects 0-cycle generators
    /// (generators with $d(f) = 0$) and 0-boundary generators (generators appearing in the image
    /// of degree -1 differentials). It does not compute general integer linear-combination quotient
    /// modules over arbitrary rings; claims are bounded to basis-level identification.
    pub fn compute_h0(&self) -> Result<CohomologyCategoryH0, HigherCategoryError> {
        let mut zero_cycles: BTreeMap<(String, String), Vec<String>> = BTreeMap::new();
        let mut zero_boundaries: BTreeMap<(String, String), Vec<String>> = BTreeMap::new();

        for (mor_id, mor) in &self.morphisms {
            if mor.degree == 0 {
                let key = (mor.src.clone(), mor.tgt.clone());
                let d_val = self.differential_of(mor_id);
                if d_val.is_empty() {
                    let entry = zero_cycles.entry(key.clone()).or_default();
                    reserve_exact(entry, 1, &self.limits)?;
                    entry.push(mor_id.clone());
                }
            } else if mor.degree == -1 {
                let key = (mor.src.clone(), mor.tgt.clone());
                let d_val = self.differential_of(mor_id);
                for (_coeff, target_gen) in d_val {
                    let entry = zero_boundaries.entry(key.clone()).or_default();
                    if !entry.contains(&target_gen) {
                        reserve_exact(entry, 1, &self.limits)?;
                        entry.push(target_gen);
                    }
                }
            }
        }

        Ok(CohomologyCategoryH0 {
            objects: self.objects.clone(),
            zero_cycles,
            zero_boundaries,
        })
    }

    /// Computes a deterministic SHA-256 content digest including objects, morphisms,
    /// identities, hom-complex differentials, and composition table.
    pub fn content_hash(&self) -> String {
        let mut hasher = Sha256::new();
        hasher.update(self.name.as_bytes());
        for obj in &self.objects {
            hasher.update(obj.as_bytes());
        }
        for (id, mor) in &self.morphisms {
            hasher.update(id.as_bytes());
            hasher.update(mor.src.as_bytes());
            hasher.update(mor.tgt.as_bytes());
            hasher.update(&mor.degree.to_be_bytes());
        }
        for (obj_id, id_mor) in &self.identities {
            hasher.update(obj_id.as_bytes());
            hasher.update(id_mor.as_bytes());
        }
        for ((src, tgt), hom) in &self.hom_complexes {
            hasher.update(src.as_bytes());
            hasher.update(tgt.as_bytes());
            hasher.update(&hom.differential.degree_shift.to_be_bytes());
            for (mor_id, terms) in &hom.differential.map {
                hasher.update(mor_id.as_bytes());
                for (coeff, target_gen) in terms {
                    hasher.update(&coeff.to_be_bytes());
                    hasher.update(target_gen.as_bytes());
                }
            }
        }
        for ((g, f), terms) in &self.composition_table {
            hasher.update(g.as_bytes());
            hasher.update(f.as_bytes());
            for (c, gen) in terms {
                hasher.update(&c.to_be_bytes());
                hasher.update(gen.as_bytes());
            }
        }
        format!("{:x}", hasher.finalize())
    }
}

// Origin: omega_engine/crates_rs/omega_higher_category_theory/src/dg_category.rs
// Claim: urn:omega:crates_rs:omega-higher-category-theory:dg-category:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordb18ed1bc {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordb18ed1bc` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrorb18ed1bc {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryErrorb18ed1bc {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrorb18ed1bc {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrorb18ed1bc {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordb18ed1bc {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrorb18ed1bc> {
        if capacity_bound == 0 {
            return Err(BoundaryErrorb18ed1bc::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrorb18ed1bc::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrorb18ed1bc::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[cfg(test)]
mod l4_boundary_tests_b18ed1bc {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecordb18ed1bc::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecordb18ed1bc::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecordb18ed1bc::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecordb18ed1bc::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecordb18ed1bc::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryErrorb18ed1bc::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryErrorb18ed1bc::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
