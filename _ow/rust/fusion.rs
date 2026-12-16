// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l105__fusion.rs bytes=18271 sha256=335a2c54a389bf00212f72d577719b371d26adf9455bf2fe62cdf679ba592240
//! --- yaml
//! title: fusion
//! file_name: fusion.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/fusion.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: ffc702ad62a1b60338c009199d7add799041ae2ea9f175be2bc244fdd5d961bc
//! version: 1
//! ---
//! # Fusion Categories — Semisimple Categories with Braiding and Duals
//!
//! A fusion category is a finite semisimple monoidal category with:
//! - Finitely many simple objects (irreducible sectors)
//! - Duals for all objects
//! - Optional braiding (for modular tensor categories)
//!
//! These encode the algebraic data of:
//! - Topological quantum field theories (2D TQFTs)
//! - Anyonic statistics (Ising, Fibonacci, etc.)
//! - Conformal field theory fusion rules
//!
//! For the sign problem: fusion categories provide exact, algebraic
//! representations where fermionic signs are structural constants
//! (R-matrix entries), not stochastic quantities.

use num_complex::Complex64;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::fmt;

use crate::ascent::lambdas::l097::linear::Parity;

// ---------------------------------------------------------------------------
// 1. Simple Objects
// ---------------------------------------------------------------------------

/// A simple (irreducible) object in the fusion category.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct SimpleObject {
    pub label: String,
    /// Frobenius-Schur indicator: +1 (real self-dual), -1 (pseudoreal), 0 (not self-dual).
    pub frobenius_schur: i8,
    /// Z₂ parity for super-fusion categories.
    pub parity: Parity,
}

impl SimpleObject {
    pub fn new(label: &str) -> Self {
        Self {
            label: label.to_string(),
            frobenius_schur: 0,
            parity: Parity::Even,
        }
    }

    pub fn identity() -> Self {
        Self {
            label: "1".to_string(),
            frobenius_schur: 1,
            parity: Parity::Even,
        }
    }

    pub fn fermionic(mut self) -> Self {
        self.parity = Parity::Odd;
        self
    }

    pub fn self_dual(mut self) -> Self {
        self.frobenius_schur = 1;
        self
    }

    pub fn is_identity(&self) -> bool {
        self.label == "1"
    }
}

impl fmt::Display for SimpleObject {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.label)?;
        if self.parity == Parity::Odd {
            write!(f, "ᶠ")?;
        }
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// 2. Fusion Rules
// ---------------------------------------------------------------------------

/// Fusion rules: `a ⊗ b = ⊕_c N_{ab}^c × c`.
///
/// `N_{ab}^c` is the fusion coefficient (multiplicity of c in a ⊗ b).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FusionRules {
    pub objects: Vec<SimpleObject>,
    /// Quantum dimensions indexed by object label.
    pub quantum_dims: HashMap<String, f64>,
    /// Fusion coefficients: N[a][b][c].
    coefficients: HashMap<String, HashMap<String, HashMap<String, usize>>>,
}

impl FusionRules {
    pub fn new() -> Self {
        Self {
            objects: Vec::new(),
            quantum_dims: HashMap::new(),
            coefficients: HashMap::new(),
        }
    }

    pub fn add_object(&mut self, obj: SimpleObject, quantum_dim: f64) {
        self.quantum_dims.insert(obj.label.clone(), quantum_dim);
        self.objects.push(obj);
    }

    pub fn set_coefficient(&mut self, a: &str, b: &str, c: &str, n: usize) {
        self.coefficients
            .entry(a.to_string())
            .or_default()
            .entry(b.to_string())
            .or_default()
            .insert(c.to_string(), n);
    }

    pub fn get_coefficient(&self, a: &str, b: &str, c: &str) -> usize {
        self.coefficients
            .get(a)
            .and_then(|m| m.get(b))
            .and_then(|m| m.get(c))
            .copied()
            .unwrap_or(0)
    }

    /// Compute a ⊗ b as a formal sum.
    pub fn fuse(&self, a: &str, b: &str) -> Vec<(String, usize)> {
        self.coefficients
            .get(a)
            .and_then(|m| m.get(b))
            .map(|m| {
                m.iter()
                    .filter(|(_, &n)| n > 0)
                    .map(|(c, &n)| (c.clone(), n))
                    .collect()
            })
            .unwrap_or_default()
    }

    /// Total quantum dimension: D² = Σ_a d_a².
    pub fn total_quantum_dimension_squared(&self) -> f64 {
        self.quantum_dims.values().map(|d| d * d).sum()
    }

    /// Verify associativity: Σ_e N_{ab}^e N_{ec}^d = Σ_f N_{bc}^f N_{af}^d.
    pub fn verify_associativity(&self) -> Result<(), String> {
        let labels: Vec<&str> = self.objects.iter().map(|o| o.label.as_str()).collect();

        for &a in &labels {
            for &b in &labels {
                for &c in &labels {
                    for &d in &labels {
                        let lhs: usize = labels
                            .iter()
                            .map(|&e| self.get_coefficient(a, b, e) * self.get_coefficient(e, c, d))
                            .sum();
                        let rhs: usize = labels
                            .iter()
                            .map(|&f| self.get_coefficient(b, c, f) * self.get_coefficient(a, f, d))
                            .sum();

                        if lhs != rhs {
                            return Err(format!(
                                "Associativity violation: ({}⊗{})⊗{} vs {}⊗({}⊗{}) targeting {}: {} != {}",
                                a, b, c, a, b, c, d, lhs, rhs
                            ));
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// Number of simple objects (rank of the category).
    pub fn rank(&self) -> usize {
        self.objects.len()
    }
}

impl Default for FusionRules {
    fn default() -> Self {
        Self::new()
    }
}

// ---------------------------------------------------------------------------
// 3. R-Matrices (Braiding)
// ---------------------------------------------------------------------------

/// R-matrix data for a braided fusion category.
///
/// `R^{ab}_c` encodes the braiding: `a ⊗ b → b ⊗ a` in the c-sector.
/// For fermions: `R^{ψψ}_1 = -1` (exchange gives minus sign).
#[derive(Debug, Clone)]
pub struct RMatrices {
    data: HashMap<(String, String, String), Complex64>,
}

impl RMatrices {
    pub fn new() -> Self {
        Self {
            data: HashMap::new(),
        }
    }

    pub fn set(&mut self, a: &str, b: &str, c: &str, value: Complex64) {
        self.data
            .insert((a.to_string(), b.to_string(), c.to_string()), value);
    }

    pub fn get(&self, a: &str, b: &str, c: &str) -> Complex64 {
        self.data
            .get(&(a.to_string(), b.to_string(), c.to_string()))
            .copied()
            .unwrap_or(Complex64::new(1.0, 0.0))
    }

    /// Check if exchanging a, b gives fermionic statistics (R·R = -1).
    pub fn is_fermionic(&self, a: &str, b: &str) -> bool {
        let r_ab = self.get(a, b, "1");
        let r_ba = self.get(b, a, "1");
        let product = r_ab * r_ba;
        (product.re + 1.0).abs() < 1e-10 && product.im.abs() < 1e-10
    }

    /// The topological twist θ_a = Σ_c d_c R^{aa}_c / d_a.
    /// For simple cases: θ = R^{aa}_1.
    pub fn twist(&self, a: &str) -> Complex64 {
        self.get(a, a, "1")
    }
}

impl Default for RMatrices {
    fn default() -> Self {
        Self::new()
    }
}

// ---------------------------------------------------------------------------
// 4. Modular S-Matrix
// ---------------------------------------------------------------------------

/// The modular S-matrix for a modular tensor category.
///
/// S_{ab} encodes the mutual braiding statistics of anyons a and b.
/// The Verlinde formula uses S to compute conformal block dimensions.
#[derive(Debug, Clone)]
pub struct SMatrix {
    /// Indexed by (label_a, label_b) → S_{ab}.
    data: HashMap<(String, String), Complex64>,
    /// Labels in canonical order.
    pub labels: Vec<String>,
}

impl SMatrix {
    pub fn new(labels: Vec<String>) -> Self {
        Self {
            data: HashMap::new(),
            labels,
        }
    }

    pub fn set(&mut self, a: &str, b: &str, value: Complex64) {
        self.data.insert((a.to_string(), b.to_string()), value);
    }

    pub fn get(&self, a: &str, b: &str) -> Complex64 {
        self.data
            .get(&(a.to_string(), b.to_string()))
            .copied()
            .unwrap_or(Complex64::new(0.0, 0.0))
    }

    /// Verlinde formula: dimension of space of conformal blocks on genus-g surface.
    ///
    /// `dim V_k(Σ_g) = Σ_i (S_{0i} / S_{00})^{2-2g}`
    ///
    /// This is **exact** and **polynomial-time** — no sign problem.
    pub fn verlinde(&self, genus: usize) -> Vec<(String, f64)> {
        let s00 = self.get("1", "1");
        if s00.norm() < 1e-15 {
            return Vec::new();
        }

        let chi = 2i64 - 2 * genus as i64;

        self.labels
            .iter()
            .map(|label| {
                let s0i = self.get("1", label);
                let ratio = s0i / s00;
                let dim = ratio.powf(chi as f64).re;
                (label.clone(), dim)
            })
            .collect()
    }
}

// ---------------------------------------------------------------------------
// 5. FusionCategory — complete structure
// ---------------------------------------------------------------------------

/// A complete fusion category with all algebraic data.
#[derive(Debug, Clone)]
pub struct FusionCategory {
    pub name: String,
    pub rules: FusionRules,
    pub r_matrices: Option<RMatrices>,
    pub s_matrix: Option<SMatrix>,
    pub is_graded: bool,
}

impl FusionCategory {
    pub fn new(name: &str) -> Self {
        Self {
            name: name.to_string(),
            rules: FusionRules::new(),
            r_matrices: None,
            s_matrix: None,
            is_graded: false,
        }
    }

    pub fn with_braiding(mut self, r: RMatrices) -> Self {
        self.r_matrices = Some(r);
        self
    }

    pub fn with_s_matrix(mut self, s: SMatrix) -> Self {
        self.s_matrix = Some(s);
        self
    }

    pub fn with_rules(mut self, rules: FusionRules) -> Self {
        self.rules = rules;
        self
    }

    pub fn with_grading(mut self) -> Self {
        self.is_graded = true;
        self
    }

    pub fn is_modular(&self) -> bool {
        self.r_matrices.is_some() && self.s_matrix.is_some()
    }

    /// Verify all coherence conditions.
    pub fn verify_coherence(&self) -> Vec<String> {
        let mut errors = Vec::new();
        if let Err(e) = self.rules.verify_associativity() {
            errors.push(e);
        }
        errors
    }

    /// Verlinde dimensions (requires modular data).
    pub fn verlinde(&self, genus: usize) -> Option<Vec<(String, f64)>> {
        self.s_matrix.as_ref().map(|s| s.verlinde(genus))
    }
}

impl fmt::Display for FusionCategory {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "FusionCategory({}, rank={}",
            self.name,
            self.rules.rank()
        )?;
        if self.is_graded {
            write!(f, ", graded")?;
        }
        if self.is_modular() {
            write!(f, ", modular")?;
        }
        write!(f, ")")
    }
}

// ---------------------------------------------------------------------------
// 6. Standard examples
// ---------------------------------------------------------------------------

/// The Ising fusion category (Ising anyons / Majorana fermions).
///
/// Objects: 1 (vacuum), ψ (fermion), σ (non-abelian anyon).
/// Fusion: ψ ⊗ ψ = 1, σ ⊗ σ = 1 ⊕ ψ, ψ ⊗ σ = σ.
pub fn ising_category() -> FusionCategory {
    let mut rules = FusionRules::new();

    rules.add_object(SimpleObject::identity().self_dual(), 1.0);
    rules.add_object(SimpleObject::new("ψ").fermionic().self_dual(), 1.0);
    rules.add_object(SimpleObject::new("σ").self_dual(), 2.0_f64.sqrt());

    // Fusion rules.
    for x in ["1", "ψ", "σ"] {
        rules.set_coefficient("1", x, x, 1);
        rules.set_coefficient(x, "1", x, 1);
    }
    rules.set_coefficient("ψ", "ψ", "1", 1); // fermion × fermion = vacuum
    rules.set_coefficient("ψ", "σ", "σ", 1);
    rules.set_coefficient("σ", "ψ", "σ", 1);
    rules.set_coefficient("σ", "σ", "1", 1); // σ × σ = 1 ⊕ ψ
    rules.set_coefficient("σ", "σ", "ψ", 1);

    // R-matrices.
    let mut r = RMatrices::new();
    r.set("ψ", "ψ", "1", Complex64::new(0.0, 1.0)); // Fermionic: R²_{ψψ} = i² = -1
    r.set("σ", "σ", "1", Complex64::new(0.0, -1.0_f64.sqrt()).exp()); // Phase

    // S-matrix (Ising MTC).
    let inv_2 = 1.0 / 2.0;
    let inv_sqrt2 = 1.0 / 2.0_f64.sqrt();
    let mut s = SMatrix::new(vec!["1".into(), "ψ".into(), "σ".into()]);
    s.set("1", "1", Complex64::new(inv_2, 0.0));
    s.set("1", "ψ", Complex64::new(inv_2, 0.0));
    s.set("1", "σ", Complex64::new(inv_sqrt2, 0.0));
    s.set("ψ", "1", Complex64::new(inv_2, 0.0));
    s.set("ψ", "ψ", Complex64::new(inv_2, 0.0));
    s.set("ψ", "σ", Complex64::new(-inv_sqrt2, 0.0));
    s.set("σ", "1", Complex64::new(inv_sqrt2, 0.0));
    s.set("σ", "ψ", Complex64::new(-inv_sqrt2, 0.0));
    s.set("σ", "σ", Complex64::new(0.0, 0.0));

    FusionCategory::new("Ising")
        .with_rules(rules)
        .with_grading()
        .with_braiding(r)
        .with_s_matrix(s)
}

/// The Fibonacci fusion category (universal for topological quantum computation).
///
/// Objects: 1 (vacuum), τ (Fibonacci anyon).
/// Fusion: τ ⊗ τ = 1 ⊕ τ.
pub fn fibonacci_category() -> FusionCategory {
    let phi = (1.0 + 5.0_f64.sqrt()) / 2.0; // Golden ratio.

    let mut rules = FusionRules::new();
    rules.add_object(SimpleObject::identity().self_dual(), 1.0);
    rules.add_object(SimpleObject::new("τ").self_dual(), phi);

    rules.set_coefficient("1", "1", "1", 1);
    rules.set_coefficient("1", "τ", "τ", 1);
    rules.set_coefficient("τ", "1", "τ", 1);
    rules.set_coefficient("τ", "τ", "1", 1);
    rules.set_coefficient("τ", "τ", "τ", 1);

    // S-matrix.
    let d_sq = 1.0 + phi * phi; // D² = 1 + φ²
    let d = d_sq.sqrt();
    let mut s = SMatrix::new(vec!["1".into(), "τ".into()]);
    s.set("1", "1", Complex64::new(1.0 / d, 0.0));
    s.set("1", "τ", Complex64::new(phi / d, 0.0));
    s.set("τ", "1", Complex64::new(phi / d, 0.0));
    s.set("τ", "τ", Complex64::new(-1.0 / d, 0.0));

    FusionCategory::new("Fibonacci")
        .with_rules(rules)
        .with_s_matrix(s)
}

/// The Z₂ fusion category (representations of Z₂).
///
/// Objects: 1, g. Fusion: g ⊗ g = 1.
pub fn z2_category() -> FusionCategory {
    let mut rules = FusionRules::new();
    rules.add_object(SimpleObject::identity().self_dual(), 1.0);
    rules.add_object(SimpleObject::new("g").self_dual(), 1.0);

    rules.set_coefficient("1", "1", "1", 1);
    rules.set_coefficient("1", "g", "g", 1);
    rules.set_coefficient("g", "1", "g", 1);
    rules.set_coefficient("g", "g", "1", 1);

    FusionCategory::new("Rep(Z₂)").with_rules(rules)
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_ising_associativity() {
        let cat = ising_category();
        assert!(cat.rules.verify_associativity().is_ok());
    }

    #[test]
    fn test_fibonacci_associativity() {
        let cat = fibonacci_category();
        assert!(cat.rules.verify_associativity().is_ok());
    }

    #[test]
    fn test_z2_associativity() {
        let cat = z2_category();
        assert!(cat.rules.verify_associativity().is_ok());
    }

    #[test]
    fn test_ising_fermionic_statistics() {
        let cat = ising_category();
        let r = cat.r_matrices.as_ref().unwrap();
        assert!(
            r.is_fermionic("ψ", "ψ"),
            "ψ should have fermionic statistics"
        );
    }

    #[test]
    fn test_fibonacci_fusion() {
        let cat = fibonacci_category();
        let fused = cat.rules.fuse("τ", "τ");
        assert_eq!(fused.len(), 2); // τ ⊗ τ = 1 ⊕ τ
        assert!(fused.iter().any(|(c, n)| c == "1" && *n == 1));
        assert!(fused.iter().any(|(c, n)| c == "τ" && *n == 1));
    }

    #[test]
    fn test_ising_quantum_dimensions() {
        let cat = ising_category();
        let d2 = cat.rules.total_quantum_dimension_squared();
        // D² = 1² + 1² + (√2)² = 1 + 1 + 2 = 4
        assert!((d2 - 4.0).abs() < 1e-10);
    }

    #[test]
    fn test_fibonacci_quantum_dimensions() {
        let cat = fibonacci_category();
        let phi = (1.0 + 5.0_f64.sqrt()) / 2.0;
        let expected = 1.0 + phi * phi; // D² = 1 + φ²
        let actual = cat.rules.total_quantum_dimension_squared();
        assert!((actual - expected).abs() < 1e-10);
    }

    #[test]
    fn test_verlinde_genus0() {
        let cat = fibonacci_category();
        let dims = cat.verlinde(0).unwrap();
        // On genus 0 (sphere), each dim should be (S_{0i}/S_{00})^2
        assert!(!dims.is_empty());
    }

    #[test]
    fn test_ising_is_modular() {
        let cat = ising_category();
        assert!(cat.is_modular());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l105__fusion.rs
// --- begin source: omega_engine_v0/fusion.rs bytes=17539 sha256=13f630c0760ac404d9e20ac24c7314627bcf241ddbc599f7c8f8adff9670db41
//! --- yaml
//! title: fusion
//! file_name: fusion.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/fusion.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//! # Fusion Categories — Semisimple Categories with Braiding and Duals
//!
//! A fusion category is a finite semisimple monoidal category with:
//! - Finitely many simple objects (irreducible sectors)
//! - Duals for all objects
//! - Optional braiding (for modular tensor categories)
//!
//! These encode the algebraic data of:
//! - Topological quantum field theories (2D TQFTs)
//! - Anyonic statistics (Ising, Fibonacci, etc.)
//! - Conformal field theory fusion rules
//!
//! For the sign problem: fusion categories provide exact, algebraic
//! representations where fermionic signs are structural constants
//! (R-matrix entries), not stochastic quantities.

use std::collections::HashMap;
use std::fmt;
use num_complex::Complex64;
use serde::{Serialize, Deserialize};

use super::grassmann::Parity;

// ---------------------------------------------------------------------------
// 1. Simple Objects
// ---------------------------------------------------------------------------

/// A simple (irreducible) object in the fusion category.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct SimpleObject {
    pub label: String,
    /// Frobenius-Schur indicator: +1 (real self-dual), -1 (pseudoreal), 0 (not self-dual).
    pub frobenius_schur: i8,
    /// Z₂ parity for super-fusion categories.
    pub parity: Parity,
}

impl SimpleObject {
    pub fn new(label: &str) -> Self {
        Self { label: label.to_string(), frobenius_schur: 0, parity: Parity::Even }
    }

    pub fn identity() -> Self {
        Self { label: "1".to_string(), frobenius_schur: 1, parity: Parity::Even }
    }

    pub fn fermionic(mut self) -> Self {
        self.parity = Parity::Odd;
        self
    }

    pub fn self_dual(mut self) -> Self {
        self.frobenius_schur = 1;
        self
    }

    pub fn is_identity(&self) -> bool {
        self.label == "1"
    }
}

impl fmt::Display for SimpleObject {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.label)?;
        if self.parity == Parity::Odd {
            write!(f, "ᶠ")?;
        }
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// 2. Fusion Rules
// ---------------------------------------------------------------------------

/// Fusion rules: `a ⊗ b = ⊕_c N_{ab}^c × c`.
///
/// `N_{ab}^c` is the fusion coefficient (multiplicity of c in a ⊗ b).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FusionRules {
    pub objects: Vec<SimpleObject>,
    /// Quantum dimensions indexed by object label.
    pub quantum_dims: HashMap<String, f64>,
    /// Fusion coefficients: N[a][b][c].
    coefficients: HashMap<String, HashMap<String, HashMap<String, usize>>>,
}

impl FusionRules {
    pub fn new() -> Self {
        Self {
            objects: Vec::new(),
            quantum_dims: HashMap::new(),
            coefficients: HashMap::new(),
        }
    }

    pub fn add_object(&mut self, obj: SimpleObject, quantum_dim: f64) {
        self.quantum_dims.insert(obj.label.clone(), quantum_dim);
        self.objects.push(obj);
    }

    pub fn set_coefficient(&mut self, a: &str, b: &str, c: &str, n: usize) {
        self.coefficients
            .entry(a.to_string()).or_default()
            .entry(b.to_string()).or_default()
            .insert(c.to_string(), n);
    }

    pub fn get_coefficient(&self, a: &str, b: &str, c: &str) -> usize {
        self.coefficients
            .get(a).and_then(|m| m.get(b)).and_then(|m| m.get(c))
            .copied().unwrap_or(0)
    }

    /// Compute a ⊗ b as a formal sum.
    pub fn fuse(&self, a: &str, b: &str) -> Vec<(String, usize)> {
        self.coefficients
            .get(a).and_then(|m| m.get(b))
            .map(|m| m.iter().filter(|(_, &n)| n > 0).map(|(c, &n)| (c.clone(), n)).collect())
            .unwrap_or_default()
    }

    /// Total quantum dimension: D² = Σ_a d_a².
    pub fn total_quantum_dimension_squared(&self) -> f64 {
        self.quantum_dims.values().map(|d| d * d).sum()
    }

    /// Verify associativity: Σ_e N_{ab}^e N_{ec}^d = Σ_f N_{bc}^f N_{af}^d.
    pub fn verify_associativity(&self) -> Result<(), String> {
        let labels: Vec<&str> = self.objects.iter().map(|o| o.label.as_str()).collect();

        for &a in &labels {
            for &b in &labels {
                for &c in &labels {
                    for &d in &labels {
                        let lhs: usize = labels.iter()
                            .map(|&e| self.get_coefficient(a, b, e) * self.get_coefficient(e, c, d))
                            .sum();
                        let rhs: usize = labels.iter()
                            .map(|&f| self.get_coefficient(b, c, f) * self.get_coefficient(a, f, d))
                            .sum();

                        if lhs != rhs {
                            return Err(format!(
                                "Associativity violation: ({}⊗{})⊗{} vs {}⊗({}⊗{}) targeting {}: {} != {}",
                                a, b, c, a, b, c, d, lhs, rhs
                            ));
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// Number of simple objects (rank of the category).
    pub fn rank(&self) -> usize {
        self.objects.len()
    }
}

impl Default for FusionRules {
    fn default() -> Self {
        Self::new()
    }
}

// ---------------------------------------------------------------------------
// 3. R-Matrices (Braiding)
// ---------------------------------------------------------------------------

/// R-matrix data for a braided fusion category.
///
/// `R^{ab}_c` encodes the braiding: `a ⊗ b → b ⊗ a` in the c-sector.
/// For fermions: `R^{ψψ}_1 = -1` (exchange gives minus sign).
#[derive(Debug, Clone)]
pub struct RMatrices {
    data: HashMap<(String, String, String), Complex64>,
}

impl RMatrices {
    pub fn new() -> Self {
        Self { data: HashMap::new() }
    }

    pub fn set(&mut self, a: &str, b: &str, c: &str, value: Complex64) {
        self.data.insert((a.to_string(), b.to_string(), c.to_string()), value);
    }

    pub fn get(&self, a: &str, b: &str, c: &str) -> Complex64 {
        self.data
            .get(&(a.to_string(), b.to_string(), c.to_string()))
            .copied()
            .unwrap_or(Complex64::new(1.0, 0.0))
    }

    /// Check if exchanging a, b gives fermionic statistics (R·R = -1).
    pub fn is_fermionic(&self, a: &str, b: &str) -> bool {
        let r_ab = self.get(a, b, "1");
        let r_ba = self.get(b, a, "1");
        let product = r_ab * r_ba;
        (product.re + 1.0).abs() < 1e-10 && product.im.abs() < 1e-10
    }

    /// The topological twist θ_a = Σ_c d_c R^{aa}_c / d_a.
    /// For simple cases: θ = R^{aa}_1.
    pub fn twist(&self, a: &str) -> Complex64 {
        self.get(a, a, "1")
    }
}

impl Default for RMatrices {
    fn default() -> Self {
        Self::new()
    }
}

// ---------------------------------------------------------------------------
// 4. Modular S-Matrix
// ---------------------------------------------------------------------------

/// The modular S-matrix for a modular tensor category.
///
/// S_{ab} encodes the mutual braiding statistics of anyons a and b.
/// The Verlinde formula uses S to compute conformal block dimensions.
#[derive(Debug, Clone)]
pub struct SMatrix {
    /// Indexed by (label_a, label_b) → S_{ab}.
    data: HashMap<(String, String), Complex64>,
    /// Labels in canonical order.
    pub labels: Vec<String>,
}

impl SMatrix {
    pub fn new(labels: Vec<String>) -> Self {
        Self { data: HashMap::new(), labels }
    }

    pub fn set(&mut self, a: &str, b: &str, value: Complex64) {
        self.data.insert((a.to_string(), b.to_string()), value);
    }

    pub fn get(&self, a: &str, b: &str) -> Complex64 {
        self.data
            .get(&(a.to_string(), b.to_string()))
            .copied()
            .unwrap_or(Complex64::new(0.0, 0.0))
    }

    /// Verlinde formula: dimension of space of conformal blocks on genus-g surface.
    ///
    /// `dim V_k(Σ_g) = Σ_i (S_{0i} / S_{00})^{2-2g}`
    ///
    /// This is **exact** and **polynomial-time** — no sign problem.
    pub fn verlinde(&self, genus: usize) -> Vec<(String, f64)> {
        let s00 = self.get("1", "1");
        if s00.norm() < 1e-15 {
            return Vec::new();
        }

        let chi = 2i64 - 2 * genus as i64;

        self.labels.iter().map(|label| {
            let s0i = self.get("1", label);
            let ratio = s0i / s00;
            let dim = ratio.powf(chi as f64).re;
            (label.clone(), dim)
        }).collect()
    }
}

// ---------------------------------------------------------------------------
// 5. FusionCategory — complete structure
// ---------------------------------------------------------------------------

/// A complete fusion category with all algebraic data.
#[derive(Debug, Clone)]
pub struct FusionCategory {
    pub name: String,
    pub rules: FusionRules,
    pub r_matrices: Option<RMatrices>,
    pub s_matrix: Option<SMatrix>,
    pub is_graded: bool,
}

impl FusionCategory {
    pub fn new(name: &str) -> Self {
        Self {
            name: name.to_string(),
            rules: FusionRules::new(),
            r_matrices: None,
            s_matrix: None,
            is_graded: false,
        }
    }

    pub fn with_braiding(mut self, r: RMatrices) -> Self {
        self.r_matrices = Some(r);
        self
    }

    pub fn with_s_matrix(mut self, s: SMatrix) -> Self {
        self.s_matrix = Some(s);
        self
    }

    pub fn with_rules(mut self, rules: FusionRules) -> Self {
        self.rules = rules;
        self
    }

    pub fn with_grading(mut self) -> Self {
        self.is_graded = true;
        self
    }

    pub fn is_modular(&self) -> bool {
        self.r_matrices.is_some() && self.s_matrix.is_some()
    }

    /// Verify all coherence conditions.
    pub fn verify_coherence(&self) -> Vec<String> {
        let mut errors = Vec::new();
        if let Err(e) = self.rules.verify_associativity() {
            errors.push(e);
        }
        errors
    }

    /// Verlinde dimensions (requires modular data).
    pub fn verlinde(&self, genus: usize) -> Option<Vec<(String, f64)>> {
        self.s_matrix.as_ref().map(|s| s.verlinde(genus))
    }
}

impl fmt::Display for FusionCategory {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "FusionCategory({}, rank={}", self.name, self.rules.rank())?;
        if self.is_graded { write!(f, ", graded")?; }
        if self.is_modular() { write!(f, ", modular")?; }
        write!(f, ")")
    }
}

// ---------------------------------------------------------------------------
// 6. Standard examples
// ---------------------------------------------------------------------------

/// The Ising fusion category (Ising anyons / Majorana fermions).
///
/// Objects: 1 (vacuum), ψ (fermion), σ (non-abelian anyon).
/// Fusion: ψ ⊗ ψ = 1, σ ⊗ σ = 1 ⊕ ψ, ψ ⊗ σ = σ.
pub fn ising_category() -> FusionCategory {
    let mut rules = FusionRules::new();

    rules.add_object(SimpleObject::identity().self_dual(), 1.0);
    rules.add_object(SimpleObject::new("ψ").fermionic().self_dual(), 1.0);
    rules.add_object(SimpleObject::new("σ").self_dual(), 2.0_f64.sqrt());

    // Fusion rules.
    for x in ["1", "ψ", "σ"] {
        rules.set_coefficient("1", x, x, 1);
        rules.set_coefficient(x, "1", x, 1);
    }
    rules.set_coefficient("ψ", "ψ", "1", 1); // fermion × fermion = vacuum
    rules.set_coefficient("ψ", "σ", "σ", 1);
    rules.set_coefficient("σ", "ψ", "σ", 1);
    rules.set_coefficient("σ", "σ", "1", 1); // σ × σ = 1 ⊕ ψ
    rules.set_coefficient("σ", "σ", "ψ", 1);

    // R-matrices.
    let mut r = RMatrices::new();
    r.set("ψ", "ψ", "1", Complex64::new(0.0, 1.0)); // Fermionic: R²_{ψψ} = i² = -1
    r.set("σ", "σ", "1", Complex64::new(0.0, -1.0_f64.sqrt()).exp()); // Phase

    // S-matrix (Ising MTC).
    let inv_2 = 1.0 / 2.0;
    let inv_sqrt2 = 1.0 / 2.0_f64.sqrt();
    let mut s = SMatrix::new(vec!["1".into(), "ψ".into(), "σ".into()]);
    s.set("1", "1", Complex64::new(inv_2, 0.0));
    s.set("1", "ψ", Complex64::new(inv_2, 0.0));
    s.set("1", "σ", Complex64::new(inv_sqrt2, 0.0));
    s.set("ψ", "1", Complex64::new(inv_2, 0.0));
    s.set("ψ", "ψ", Complex64::new(inv_2, 0.0));
    s.set("ψ", "σ", Complex64::new(-inv_sqrt2, 0.0));
    s.set("σ", "1", Complex64::new(inv_sqrt2, 0.0));
    s.set("σ", "ψ", Complex64::new(-inv_sqrt2, 0.0));
    s.set("σ", "σ", Complex64::new(0.0, 0.0));

    FusionCategory::new("Ising")
        .with_rules(rules)
        .with_grading()
        .with_braiding(r)
        .with_s_matrix(s)
}

/// The Fibonacci fusion category (universal for topological quantum computation).
///
/// Objects: 1 (vacuum), τ (Fibonacci anyon).
/// Fusion: τ ⊗ τ = 1 ⊕ τ.
pub fn fibonacci_category() -> FusionCategory {
    let phi = (1.0 + 5.0_f64.sqrt()) / 2.0; // Golden ratio.

    let mut rules = FusionRules::new();
    rules.add_object(SimpleObject::identity().self_dual(), 1.0);
    rules.add_object(SimpleObject::new("τ").self_dual(), phi);

    rules.set_coefficient("1", "1", "1", 1);
    rules.set_coefficient("1", "τ", "τ", 1);
    rules.set_coefficient("τ", "1", "τ", 1);
    rules.set_coefficient("τ", "τ", "1", 1);
    rules.set_coefficient("τ", "τ", "τ", 1);

    // S-matrix.
    let d_sq = 1.0 + phi * phi; // D² = 1 + φ²
    let d = d_sq.sqrt();
    let mut s = SMatrix::new(vec!["1".into(), "τ".into()]);
    s.set("1", "1", Complex64::new(1.0 / d, 0.0));
    s.set("1", "τ", Complex64::new(phi / d, 0.0));
    s.set("τ", "1", Complex64::new(phi / d, 0.0));
    s.set("τ", "τ", Complex64::new(-1.0 / d, 0.0));

    FusionCategory::new("Fibonacci")
        .with_rules(rules)
        .with_s_matrix(s)
}

/// The Z₂ fusion category (representations of Z₂).
///
/// Objects: 1, g. Fusion: g ⊗ g = 1.
pub fn z2_category() -> FusionCategory {
    let mut rules = FusionRules::new();
    rules.add_object(SimpleObject::identity().self_dual(), 1.0);
    rules.add_object(SimpleObject::new("g").self_dual(), 1.0);

    rules.set_coefficient("1", "1", "1", 1);
    rules.set_coefficient("1", "g", "g", 1);
    rules.set_coefficient("g", "1", "g", 1);
    rules.set_coefficient("g", "g", "1", 1);

    FusionCategory::new("Rep(Z₂)")
        .with_rules(rules)
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_ising_associativity() {
        let cat = ising_category();
        assert!(cat.rules.verify_associativity().is_ok());
    }

    #[test]
    fn test_fibonacci_associativity() {
        let cat = fibonacci_category();
        assert!(cat.rules.verify_associativity().is_ok());
    }

    #[test]
    fn test_z2_associativity() {
        let cat = z2_category();
        assert!(cat.rules.verify_associativity().is_ok());
    }

    #[test]
    fn test_ising_fermionic_statistics() {
        let cat = ising_category();
        let r = cat.r_matrices.as_ref().unwrap();
        assert!(r.is_fermionic("ψ", "ψ"), "ψ should have fermionic statistics");
    }

    #[test]
    fn test_fibonacci_fusion() {
        let cat = fibonacci_category();
        let fused = cat.rules.fuse("τ", "τ");
        assert_eq!(fused.len(), 2); // τ ⊗ τ = 1 ⊕ τ
        assert!(fused.iter().any(|(c, n)| c == "1" && *n == 1));
        assert!(fused.iter().any(|(c, n)| c == "τ" && *n == 1));
    }

    #[test]
    fn test_ising_quantum_dimensions() {
        let cat = ising_category();
        let d2 = cat.rules.total_quantum_dimension_squared();
        // D² = 1² + 1² + (√2)² = 1 + 1 + 2 = 4
        assert!((d2 - 4.0).abs() < 1e-10);
    }

    #[test]
    fn test_fibonacci_quantum_dimensions() {
        let cat = fibonacci_category();
        let phi = (1.0 + 5.0_f64.sqrt()) / 2.0;
        let expected = 1.0 + phi * phi; // D² = 1 + φ²
        let actual = cat.rules.total_quantum_dimension_squared();
        assert!((actual - expected).abs() < 1e-10);
    }

    #[test]
    fn test_verlinde_genus0() {
        let cat = fibonacci_category();
        let dims = cat.verlinde(0).unwrap();
        // On genus 0 (sphere), each dim should be (S_{0i}/S_{00})^2
        assert!(!dims.is_empty());
    }

    #[test]
    fn test_ising_is_modular() {
        let cat = ising_category();
        assert!(cat.is_modular());
    }
}
// --- end source: omega_engine_v0/fusion.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__fusion.rs bytes=13513 sha256=b131e19f1aaec4bae8d89dc39237ac2b6a62c1d9bdf74520e6e40416bc5e3556

use num_complex::Complex64;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::fmt;

use crate::ascent::lambdas::l097::linear::Parity;

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct SimpleObject {
    pub label: String,
    pub frobenius_schur: i8,
    pub parity: Parity,
}

impl SimpleObject {
    pub fn new(label: &str) -> Self {
        Self {
            label: label.to_string(),
            frobenius_schur: 0,
            parity: Parity::Even,
        }
    }

    pub fn identity() -> Self {
        Self {
            label: "1".to_string(),
            frobenius_schur: 1,
            parity: Parity::Even,
        }
    }

    pub fn fermionic(mut self) -> Self {
        self.parity = Parity::Odd;
        self
    }

    pub fn self_dual(mut self) -> Self {
        self.frobenius_schur = 1;
        self
    }

    pub fn is_identity(&self) -> bool {
        self.label == "1"
    }
}

impl fmt::Display for SimpleObject {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.label)?;
        if self.parity == Parity::Odd {
            write!(f, "ᶠ")?;
        }
        Ok(())
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FusionRules {
    pub objects: Vec<SimpleObject>,
    pub quantum_dims: HashMap<String, f64>,
    coefficients: HashMap<String, HashMap<String, HashMap<String, usize>>>,
}

impl FusionRules {
    pub fn new() -> Self {
        Self {
            objects: Vec::new(),
            quantum_dims: HashMap::new(),
            coefficients: HashMap::new(),
        }
    }

    pub fn add_object(&mut self, obj: SimpleObject, quantum_dim: f64) {
        self.quantum_dims.insert(obj.label.clone(), quantum_dim);
        self.objects.push(obj);
    }

    pub fn set_coefficient(&mut self, a: &str, b: &str, c: &str, n: usize) {
        self.coefficients
            .entry(a.to_string())
            .or_default()
            .entry(b.to_string())
            .or_default()
            .insert(c.to_string(), n);
    }

    pub fn get_coefficient(&self, a: &str, b: &str, c: &str) -> usize {
        self.coefficients
            .get(a)
            .and_then(|m| m.get(b))
            .and_then(|m| m.get(c))
            .copied()
            .unwrap_or(0)
    }

    pub fn fuse(&self, a: &str, b: &str) -> Vec<(String, usize)> {
        self.coefficients
            .get(a)
            .and_then(|m| m.get(b))
            .map(|m| {
                m.iter()
                    .filter(|(_, &n)| n > 0)
                    .map(|(c, &n)| (c.clone(), n))
                    .collect()
            })
            .unwrap_or_default()
    }

    pub fn total_quantum_dimension_squared(&self) -> f64 {
        self.quantum_dims.values().map(|d| d * d).sum()
    }

    pub fn verify_associativity(&self) -> Result<(), String> {
        let labels: Vec<&str> = self.objects.iter().map(|o| o.label.as_str()).collect();

        for &a in &labels {
            for &b in &labels {
                for &c in &labels {
                    for &d in &labels {
                        let lhs: usize = labels
                            .iter()
                            .map(|&e| self.get_coefficient(a, b, e) * self.get_coefficient(e, c, d))
                            .sum();
                        let rhs: usize = labels
                            .iter()
                            .map(|&f| self.get_coefficient(b, c, f) * self.get_coefficient(a, f, d))
                            .sum();

                        if lhs != rhs {
                            return Err(format!(
                                "Associativity violation: ({}⊗{})⊗{} vs {}⊗({}⊗{}) targeting {}: {} != {}",
                                a, b, c, a, b, c, d, lhs, rhs
                            ));
                        }
                    }
                }
            }
        }
        Ok(())
    }

    pub fn rank(&self) -> usize {
        self.objects.len()
    }
}

impl Default for FusionRules {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(Debug, Clone)]
pub struct RMatrices {
    data: HashMap<(String, String, String), Complex64>,
}

impl RMatrices {
    pub fn new() -> Self {
        Self {
            data: HashMap::new(),
        }
    }

    pub fn set(&mut self, a: &str, b: &str, c: &str, value: Complex64) {
        self.data
            .insert((a.to_string(), b.to_string(), c.to_string()), value);
    }

    pub fn get(&self, a: &str, b: &str, c: &str) -> Complex64 {
        self.data
            .get(&(a.to_string(), b.to_string(), c.to_string()))
            .copied()
            .unwrap_or(Complex64::new(1.0, 0.0))
    }

    pub fn is_fermionic(&self, a: &str, b: &str) -> bool {
        let r_ab = self.get(a, b, "1");
        let r_ba = self.get(b, a, "1");
        let product = r_ab * r_ba;
        (product.re + 1.0).abs() < 1e-10 && product.im.abs() < 1e-10
    }

    pub fn twist(&self, a: &str) -> Complex64 {
        self.get(a, a, "1")
    }
}

impl Default for RMatrices {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(Debug, Clone)]
pub struct SMatrix {
    data: HashMap<(String, String), Complex64>,
    pub labels: Vec<String>,
}

impl SMatrix {
    pub fn new(labels: Vec<String>) -> Self {
        Self {
            data: HashMap::new(),
            labels,
        }
    }

    pub fn set(&mut self, a: &str, b: &str, value: Complex64) {
        self.data.insert((a.to_string(), b.to_string()), value);
    }

    pub fn get(&self, a: &str, b: &str) -> Complex64 {
        self.data
            .get(&(a.to_string(), b.to_string()))
            .copied()
            .unwrap_or(Complex64::new(0.0, 0.0))
    }

    pub fn verlinde(&self, genus: usize) -> Vec<(String, f64)> {
        let s00 = self.get("1", "1");
        if s00.norm() < 1e-15 {
            return Vec::new();
        }

        let chi = 2i64 - 2 * genus as i64;

        self.labels
            .iter()
            .map(|label| {
                let s0i = self.get("1", label);
                let ratio = s0i / s00;
                let dim = ratio.powf(chi as f64).re;
                (label.clone(), dim)
            })
            .collect()
    }
}

#[derive(Debug, Clone)]
pub struct FusionCategory {
    pub name: String,
    pub rules: FusionRules,
    pub r_matrices: Option<RMatrices>,
    pub s_matrix: Option<SMatrix>,
    pub is_graded: bool,
}

impl FusionCategory {
    pub fn new(name: &str) -> Self {
        Self {
            name: name.to_string(),
            rules: FusionRules::new(),
            r_matrices: None,
            s_matrix: None,
            is_graded: false,
        }
    }

    pub fn with_braiding(mut self, r: RMatrices) -> Self {
        self.r_matrices = Some(r);
        self
    }

    pub fn with_s_matrix(mut self, s: SMatrix) -> Self {
        self.s_matrix = Some(s);
        self
    }

    pub fn with_rules(mut self, rules: FusionRules) -> Self {
        self.rules = rules;
        self
    }

    pub fn with_grading(mut self) -> Self {
        self.is_graded = true;
        self
    }

    pub fn is_modular(&self) -> bool {
        self.r_matrices.is_some() && self.s_matrix.is_some()
    }

    pub fn verify_coherence(&self) -> Vec<String> {
        let mut errors = Vec::new();
        if let Err(e) = self.rules.verify_associativity() {
            errors.push(e);
        }
        errors
    }

    pub fn verlinde(&self, genus: usize) -> Option<Vec<(String, f64)>> {
        self.s_matrix.as_ref().map(|s| s.verlinde(genus))
    }
}

impl fmt::Display for FusionCategory {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "FusionCategory({}, rank={}",
            self.name,
            self.rules.rank()
        )?;
        if self.is_graded {
            write!(f, ", graded")?;
        }
        if self.is_modular() {
            write!(f, ", modular")?;
        }
        write!(f, ")")
    }
}

pub fn ising_category() -> FusionCategory {
    let mut rules = FusionRules::new();

    rules.add_object(SimpleObject::identity().self_dual(), 1.0);
    rules.add_object(SimpleObject::new("ψ").fermionic().self_dual(), 1.0);
    rules.add_object(SimpleObject::new("σ").self_dual(), 2.0_f64.sqrt());

    for x in ["1", "ψ", "σ"] {
        rules.set_coefficient("1", x, x, 1);
        rules.set_coefficient(x, "1", x, 1);
    }
    rules.set_coefficient("ψ", "ψ", "1", 1); // fermion × fermion = vacuum
    rules.set_coefficient("ψ", "σ", "σ", 1);
    rules.set_coefficient("σ", "ψ", "σ", 1);
    rules.set_coefficient("σ", "σ", "1", 1); // σ × σ = 1 ⊕ ψ
    rules.set_coefficient("σ", "σ", "ψ", 1);

    let mut r = RMatrices::new();
    r.set("ψ", "ψ", "1", Complex64::new(0.0, 1.0)); // Fermionic: R²_{ψψ} = i² = -1
    r.set("σ", "σ", "1", Complex64::new(0.0, -1.0_f64.sqrt()).exp()); // Phase

    let inv_2 = 1.0 / 2.0;
    let inv_sqrt2 = 1.0 / 2.0_f64.sqrt();
    let mut s = SMatrix::new(vec!["1".into(), "ψ".into(), "σ".into()]);
    s.set("1", "1", Complex64::new(inv_2, 0.0));
    s.set("1", "ψ", Complex64::new(inv_2, 0.0));
    s.set("1", "σ", Complex64::new(inv_sqrt2, 0.0));
    s.set("ψ", "1", Complex64::new(inv_2, 0.0));
    s.set("ψ", "ψ", Complex64::new(inv_2, 0.0));
    s.set("ψ", "σ", Complex64::new(-inv_sqrt2, 0.0));
    s.set("σ", "1", Complex64::new(inv_sqrt2, 0.0));
    s.set("σ", "ψ", Complex64::new(-inv_sqrt2, 0.0));
    s.set("σ", "σ", Complex64::new(0.0, 0.0));

    FusionCategory::new("Ising")
        .with_rules(rules)
        .with_grading()
        .with_braiding(r)
        .with_s_matrix(s)
}

pub fn fibonacci_category() -> FusionCategory {
    let phi = (1.0 + 5.0_f64.sqrt()) / 2.0; // Golden ratio.

    let mut rules = FusionRules::new();
    rules.add_object(SimpleObject::identity().self_dual(), 1.0);
    rules.add_object(SimpleObject::new("τ").self_dual(), phi);

    rules.set_coefficient("1", "1", "1", 1);
    rules.set_coefficient("1", "τ", "τ", 1);
    rules.set_coefficient("τ", "1", "τ", 1);
    rules.set_coefficient("τ", "τ", "1", 1);
    rules.set_coefficient("τ", "τ", "τ", 1);

    let d_sq = 1.0 + phi * phi; // D² = 1 + φ²
    let d = d_sq.sqrt();
    let mut s = SMatrix::new(vec!["1".into(), "τ".into()]);
    s.set("1", "1", Complex64::new(1.0 / d, 0.0));
    s.set("1", "τ", Complex64::new(phi / d, 0.0));
    s.set("τ", "1", Complex64::new(phi / d, 0.0));
    s.set("τ", "τ", Complex64::new(-1.0 / d, 0.0));

    FusionCategory::new("Fibonacci")
        .with_rules(rules)
        .with_s_matrix(s)
}

pub fn z2_category() -> FusionCategory {
    let mut rules = FusionRules::new();
    rules.add_object(SimpleObject::identity().self_dual(), 1.0);
    rules.add_object(SimpleObject::new("g").self_dual(), 1.0);

    rules.set_coefficient("1", "1", "1", 1);
    rules.set_coefficient("1", "g", "g", 1);
    rules.set_coefficient("g", "1", "g", 1);
    rules.set_coefficient("g", "g", "1", 1);

    FusionCategory::new("Rep(Z₂)").with_rules(rules)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_ising_associativity() {
        let cat = ising_category();
        assert!(cat.rules.verify_associativity().is_ok());
    }

    #[test]
    fn test_fibonacci_associativity() {
        let cat = fibonacci_category();
        assert!(cat.rules.verify_associativity().is_ok());
    }

    #[test]
    fn test_z2_associativity() {
        let cat = z2_category();
        assert!(cat.rules.verify_associativity().is_ok());
    }

    #[test]
    fn test_ising_fermionic_statistics() {
        let cat = ising_category();
        let r = cat.r_matrices.as_ref().unwrap();
        assert!(
            r.is_fermionic("ψ", "ψ"),
            "ψ should have fermionic statistics"
        );
    }

    #[test]
    fn test_fibonacci_fusion() {
        let cat = fibonacci_category();
        let fused = cat.rules.fuse("τ", "τ");
        assert_eq!(fused.len(), 2); // τ ⊗ τ = 1 ⊕ τ
        assert!(fused.iter().any(|(c, n)| c == "1" && *n == 1));
        assert!(fused.iter().any(|(c, n)| c == "τ" && *n == 1));
    }

    #[test]
    fn test_ising_quantum_dimensions() {
        let cat = ising_category();
        let d2 = cat.rules.total_quantum_dimension_squared();
        assert!((d2 - 4.0).abs() < 1e-10);
    }

    #[test]
    fn test_fibonacci_quantum_dimensions() {
        let cat = fibonacci_category();
        let phi = (1.0 + 5.0_f64.sqrt()) / 2.0;
        let expected = 1.0 + phi * phi; // D² = 1 + φ²
        let actual = cat.rules.total_quantum_dimension_squared();
        assert!((actual - expected).abs() < 1e-10);
    }

    #[test]
    fn test_verlinde_genus0() {
        let cat = fibonacci_category();
        let dims = cat.verlinde(0).unwrap();
        assert!(!dims.is_empty());
    }

    #[test]
    fn test_ising_is_modular() {
        let cat = ising_category();
        assert!(cat.is_modular());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__fusion.rs
