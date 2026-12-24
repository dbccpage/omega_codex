//! --- yaml
//! title: hott_kernel
//! file_name: hott_kernel.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/hott_kernel.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

// =============================================================================
// HoTT Kernel — Rust Implementation with PyO3 Bindings
// =============================================================================
//
// Translated from Python hardened lambda: hott_kernel.py
// Origin: Diamond Press Pipeline → Rust Self-Evolution v2
//
// Implements:
//   - Path types with composition, inversion, and action-on-paths
//   - S1 as a Higher Inductive Type
//   - Universal cover of S1
//   - Proof of π₁(S¹) = ℤ via encode/decode
//
// This module is self-contained — no deps on other omega_core modules.
// =============================================================================

use pyo3::prelude::*;
use pyo3::exceptions::PyValueError;

// =============================================================================
// PATH TAG — enum for path construction method
// =============================================================================

/// How a path was constructed. This is the computational content.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
#[pyclass]
pub enum PathTag {
    Refl,
    Loop,
    Concat,
    Inv,
    Ap,
}

// =============================================================================
// PATH — the fundamental object of HoTT
// =============================================================================

/// A path p : a =_A b.
///
/// Paths carry a tag describing how they were constructed.
/// This tag gives them computational content — without it,
/// transport is impossible.
#[derive(Debug, Clone)]
#[pyclass]
pub struct HottPath {
    #[pyo3(get)]
    pub src: String,       // left endpoint (string representation)
    #[pyo3(get)]
    pub tgt: String,       // right endpoint
    #[pyo3(get)]
    pub tag: PathTag,      // construction method
    pub sub_paths: Vec<HottPath>,  // children (for Concat, Inv, Ap)
}

#[pymethods]
impl HottPath {
    #[new]
    pub fn new(src: String, tgt: String, tag: PathTag) -> Self {
        HottPath {
            src,
            tgt,
            tag,
            sub_paths: Vec::new(),
        }
    }

    fn __repr__(&self) -> String {
        match &self.tag {
            PathTag::Refl => format!("refl({})", self.src),
            PathTag::Loop => "loop".to_string(),
            PathTag::Concat => {
                if self.sub_paths.len() == 2 {
                    format!("({} · {})", self.sub_paths[0].__repr__(), self.sub_paths[1].__repr__())
                } else {
                    "Concat(?)".to_string()
                }
            }
            PathTag::Inv => {
                if let Some(p) = self.sub_paths.first() {
                    format!("({})⁻¹", p.__repr__())
                } else {
                    "Inv(?)".to_string()
                }
            }
            PathTag::Ap => {
                if let Some(p) = self.sub_paths.first() {
                    format!("ap(f, {})", p.__repr__())
                } else {
                    "Ap(?)".to_string()
                }
            }
        }
    }
}

// =============================================================================
// PATH OPERATIONS — refl, concat, inv, ap
// =============================================================================

/// refl_a : a = a
#[pyfunction]
pub fn refl(a: String) -> HottPath {
    HottPath {
        src: a.clone(),
        tgt: a,
        tag: PathTag::Refl,
        sub_paths: Vec::new(),
    }
}

/// Path composition: p · q.
/// Given p : a = b and q : b = c, produces (p · q) : a = c.
#[pyfunction]
pub fn concat(p: &HottPath, q: &HottPath) -> PyResult<HottPath> {
    if p.tgt != q.src {
        return Err(PyValueError::new_err(
            format!("Cannot compose: {} ≠ {}", p.tgt, q.src)
        ));
    }

    // Normalize: refl is identity
    if p.tag == PathTag::Refl {
        return Ok(q.clone());
    }
    if q.tag == PathTag::Refl {
        return Ok(p.clone());
    }

    Ok(HottPath {
        src: p.src.clone(),
        tgt: q.tgt.clone(),
        tag: PathTag::Concat,
        sub_paths: vec![p.clone(), q.clone()],
    })
}

/// Path inversion: p⁻¹.
/// Given p : a = b, produces p⁻¹ : b = a.
#[pyfunction]
pub fn inv(p: &HottPath) -> HottPath {
    if p.tag == PathTag::Refl {
        return refl(p.src.clone());
    }
    // (p⁻¹)⁻¹ = p
    if p.tag == PathTag::Inv {
        if let Some(inner) = p.sub_paths.first() {
            return inner.clone();
        }
    }

    HottPath {
        src: p.tgt.clone(),
        tgt: p.src.clone(),
        tag: PathTag::Inv,
        sub_paths: vec![p.clone()],
    }
}

// =============================================================================
// LOOP POWER: loop^n
// =============================================================================

/// Construct loop^n : base = base.
///
/// loop^0  = refl(base)
/// loop^n  = loop · loop · ... · loop  (n times)
/// loop^-n = loop⁻¹ · ... · loop⁻¹    (|n| times)
#[pyfunction]
pub fn loop_power(n: i64, base_pt: String, loop_path: &HottPath) -> HottPath {
    if n == 0 {
        return refl(base_pt);
    }

    if n > 0 {
        let mut result = loop_path.clone();
        for _ in 1..n {
            result = concat(&result, loop_path).unwrap();
        }
        result
    } else {
        let l_inv = inv(loop_path);
        let mut result = l_inv.clone();
        for _ in 1..(-n) {
            result = concat(&result, &l_inv).unwrap();
        }
        result
    }
}

// =============================================================================
// THE CIRCLE S¹ AS A HIGHER INDUCTIVE TYPE
// =============================================================================

const BASE: &str = "base";

/// Create the base point of S¹
#[pyfunction]
pub fn s1_base() -> String {
    BASE.to_string()
}

/// Create the loop path of S¹ (base = base)
#[pyfunction]
pub fn s1_loop() -> HottPath {
    HottPath {
        src: BASE.to_string(),
        tgt: BASE.to_string(),
        tag: PathTag::Loop,
        sub_paths: Vec::new(),
    }
}

// =============================================================================
// THE UNIVERSAL COVER: transport along cover
// =============================================================================

/// Transport along the universal cover of S¹.
///
/// cover(base) = ℤ
/// transport(cover, loop) = succ
/// transport(cover, loop⁻¹) = pred
/// transport(cover, refl) = id
/// transport(cover, p · q) = transport(q) ∘ transport(p)
///
/// This IS the winding number computation.
#[pyfunction]
pub fn transport_cover(p: &HottPath, n: i64) -> PyResult<i64> {
    match &p.tag {
        PathTag::Refl => Ok(n),
        PathTag::Loop => Ok(n + 1),
        PathTag::Inv => {
            if let Some(inner) = p.sub_paths.first() {
                if inner.tag == PathTag::Loop {
                    Ok(n - 1)
                } else {
                    transport_inv(inner, n)
                }
            } else {
                Err(PyValueError::new_err("Inv path has no inner path"))
            }
        }
        PathTag::Concat => {
            if p.sub_paths.len() == 2 {
                let intermediate = transport_cover(&p.sub_paths[0], n)?;
                transport_cover(&p.sub_paths[1], intermediate)
            } else {
                Err(PyValueError::new_err("Concat path needs exactly 2 sub-paths"))
            }
        }
        PathTag::Ap => Err(PyValueError::new_err(
            "ap paths not directly transportable on cover"
        )),
    }
}

/// Transport backwards: find m such that transport(p, m) = n.
fn transport_inv(p: &HottPath, n: i64) -> PyResult<i64> {
    match &p.tag {
        PathTag::Refl => Ok(n),
        PathTag::Loop => Ok(n - 1),  // succ⁻¹ = pred
        PathTag::Inv => {
            if let Some(inner) = p.sub_paths.first() {
                transport_cover(inner, n)  // (p⁻¹)⁻¹ = p
            } else {
                Err(PyValueError::new_err("Inv path has no inner path"))
            }
        }
        PathTag::Concat => {
            if p.sub_paths.len() == 2 {
                let intermediate = transport_inv(&p.sub_paths[1], n)?;
                transport_inv(&p.sub_paths[0], intermediate)
            } else {
                Err(PyValueError::new_err("Concat path needs exactly 2 sub-paths"))
            }
        }
        PathTag::Ap => Err(PyValueError::new_err(
            "Cannot invert transport for ap paths"
        )),
    }
}

// =============================================================================
// ENCODE / DECODE: The proof of π₁(S¹) = ℤ
// =============================================================================

/// encode : Ω(S¹) → ℤ
///
/// Maps a loop (path base = base) to its winding number.
/// Computes by transporting along the universal cover.
#[pyfunction]
pub fn encode(p: &HottPath) -> PyResult<i64> {
    if p.src != BASE || p.tgt != BASE {
        return Err(PyValueError::new_err("encode requires a loop at base"));
    }
    transport_cover(p, 0)
}

/// decode : ℤ → Ω(S¹)
///
/// Maps an integer to the corresponding power of loop.
#[pyfunction]
pub fn decode(n: i64) -> HottPath {
    let base = BASE.to_string();
    let loop_path = s1_loop();
    loop_power(n, base, &loop_path)
}

/// Verify encode(decode(n)) = n.
///
/// This is half of the proof that π₁(S¹) = ℤ.
#[pyfunction]
pub fn verify_encode_decode_roundtrip(n: i64) -> bool {
    match encode(&decode(n)) {
        Ok(result) => result == n,
        Err(_) => false,
    }
}

/// Verify decode(encode(p)) has the same winding number as p.
#[pyfunction]
pub fn verify_decode_encode_roundtrip(p: &HottPath) -> bool {
    match encode(p) {
        Ok(n) => {
            let q = decode(n);
            match encode(&q) {
                Ok(m) => m == n,
                Err(_) => false,
            }
        }
        Err(_) => false,
    }
}

// =============================================================================
// PyO3 MODULE REGISTRATION
// =============================================================================

#[pymodule]
pub fn hott_kernel(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<PathTag>()?;
    m.add_class::<HottPath>()?;
    m.add_function(wrap_pyfunction!(refl, m)?)?;
    m.add_function(wrap_pyfunction!(concat, m)?)?;
    m.add_function(wrap_pyfunction!(inv, m)?)?;
    m.add_function(wrap_pyfunction!(loop_power, m)?)?;
    m.add_function(wrap_pyfunction!(s1_base, m)?)?;
    m.add_function(wrap_pyfunction!(s1_loop, m)?)?;
    m.add_function(wrap_pyfunction!(transport_cover, m)?)?;
    m.add_function(wrap_pyfunction!(encode, m)?)?;
    m.add_function(wrap_pyfunction!(decode, m)?)?;
    m.add_function(wrap_pyfunction!(verify_encode_decode_roundtrip, m)?)?;
    m.add_function(wrap_pyfunction!(verify_decode_encode_roundtrip, m)?)?;
    Ok(())
}

// =============================================================================
// TESTS — Pure Rust, no Python needed
// =============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_refl_roundtrip() {
        let p = refl("x".to_string());
        assert_eq!(p.src, "x");
        assert_eq!(p.tgt, "x");
        assert_eq!(p.tag, PathTag::Refl);
    }

    #[test]
    fn test_refl_is_identity_for_concat() {
        let r = refl("base".to_string());
        let l = s1_loop();
        let result = concat(&r, &l).unwrap();
        assert_eq!(result.tag, PathTag::Loop);
    }

    #[test]
    fn test_inv_refl_is_refl() {
        let r = refl("a".to_string());
        let p = inv(&r);
        assert_eq!(p.tag, PathTag::Refl);
    }

    #[test]
    fn test_double_inv_is_identity() {
        let l = s1_loop();
        let l_inv = inv(&l);
        let l_inv_inv = inv(&l_inv);
        assert_eq!(l_inv_inv.tag, PathTag::Loop);
    }

    #[test]
    fn test_encode_refl_is_zero() {
        let r = refl("base".to_string());
        assert_eq!(encode(&r).unwrap(), 0);
    }

    #[test]
    fn test_encode_loop_is_one() {
        let l = s1_loop();
        assert_eq!(encode(&l).unwrap(), 1);
    }

    #[test]
    fn test_encode_loop_inv_is_neg_one() {
        let l = s1_loop();
        let li = inv(&l);
        assert_eq!(encode(&li).unwrap(), -1);
    }

    #[test]
    fn test_encode_decode_roundtrip_positive() {
        for n in 0..10 {
            assert!(verify_encode_decode_roundtrip(n),
                    "Failed for n={}", n);
        }
    }

    #[test]
    fn test_encode_decode_roundtrip_negative() {
        for n in -10..0 {
            assert!(verify_encode_decode_roundtrip(n),
                    "Failed for n={}", n);
        }
    }

    #[test]
    fn test_loop_power_3() {
        let l = s1_loop();
        let p = loop_power(3, "base".to_string(), &l);
        assert_eq!(encode(&p).unwrap(), 3);
    }

    #[test]
    fn test_loop_power_neg_5() {
        let l = s1_loop();
        let p = loop_power(-5, "base".to_string(), &l);
        assert_eq!(encode(&p).unwrap(), -5);
    }

    #[test]
    fn test_concat_endpoint_mismatch() {
        let p = HottPath::new("a".to_string(), "b".to_string(), PathTag::Refl);
        let q = HottPath::new("c".to_string(), "d".to_string(), PathTag::Refl);
        assert!(concat(&p, &q).is_err());
    }

    #[test]
    fn test_repr() {
        let l = s1_loop();
        assert_eq!(l.__repr__(), "loop");
        let r = refl("base".to_string());
        assert_eq!(r.__repr__(), "refl(base)");
    }
}