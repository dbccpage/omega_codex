// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l106__idempotent_completion.rs bytes=8388 sha256=5281725caec7c7bd5cd00521d98447c98ee84c1b21b8e5e7d97da45ba92b85e3
//! L106 — Idempotent Completion / Karoubi Envelope (M006)
//!
//! An idempotent e: A → A satisfies e ∘ e = e.
//!
//! The **Karoubi envelope** Split(C) of a category C is the universal
//! category where every idempotent splits:
//! - Objects: (A, e) where e: A → A is idempotent
//! - Morphisms: (A,e) → (B,f) are g: A → B with f ∘ g ∘ e = g
//!
//! Splitting an idempotent e means finding (r, s) with:
//!   r ∘ s = e    (retraction ∘ section = idempotent)
//!   s ∘ r = id   (section ∘ retraction = identity on image)

use nalgebra::DMatrix;
use serde::{Deserialize, Serialize};

/// An idempotent endomorphism represented as a matrix.
#[derive(Debug, Clone)]
pub struct Idempotent {
    pub label: String,
    pub matrix: DMatrix<f64>,
}

/// Result of idempotent verification.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct IdempotentVerdict {
    /// Is e² = e (up to tolerance)?
    pub is_idempotent: bool,
    /// ‖e² - e‖_F
    pub defect: f64,
    /// Rank of the idempotent (dimension of image).
    pub rank: usize,
}

/// A morphism in the Karoubi envelope: (A,e) → (B,f).
#[derive(Debug, Clone)]
pub struct KaroubiMorphism {
    /// The morphism g: A → B.
    pub g: DMatrix<f64>,
    /// Source idempotent e: A → A.
    pub e: DMatrix<f64>,
    /// Target idempotent f: B → B.
    pub f: DMatrix<f64>,
}

/// Result of Karoubi morphism verification.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct KaroubiMorphismVerdict {
    /// Is f ∘ g ∘ e = g?
    pub is_valid: bool,
    /// ‖f·g·e - g‖_F
    pub defect: f64,
}

/// The splitting of an idempotent: r (retraction) and s (section).
#[derive(Debug, Clone)]
pub struct IdempotentSplitting {
    /// Section s: Im(e) → A (inclusion of image).
    pub section: DMatrix<f64>,
    /// Retraction r: A → Im(e) (projection onto image).
    pub retraction: DMatrix<f64>,
    /// Dimension of the image.
    pub image_dim: usize,
}

/// Frobenius norm.
fn frob_norm(m: &DMatrix<f64>) -> f64 {
    m.iter().map(|x| x * x).sum::<f64>().sqrt()
}

/// Verify that a matrix is idempotent: e² = e.
pub fn verify_idempotent(e: &DMatrix<f64>, tolerance: f64) -> IdempotentVerdict {
    assert_eq!(e.nrows(), e.ncols(), "Idempotent must be square");
    let e_squared = e * e;
    let diff = &e_squared - e;
    let defect = frob_norm(&diff);

    // Rank via SVD: count singular values > tolerance
    let svd = e.clone().svd(false, false);
    let rank = svd
        .singular_values
        .iter()
        .filter(|&&s| s > tolerance)
        .count();

    IdempotentVerdict {
        is_idempotent: defect <= tolerance,
        defect,
        rank,
    }
}

/// Verify that g is a valid Karoubi morphism: f ∘ g ∘ e = g.
pub fn verify_karoubi_morphism(morph: &KaroubiMorphism, tolerance: f64) -> KaroubiMorphismVerdict {
    let fge = &morph.f * &morph.g * &morph.e;
    let diff = &fge - &morph.g;
    let defect = frob_norm(&diff);
    KaroubiMorphismVerdict {
        is_valid: defect <= tolerance,
        defect,
    }
}

/// Split an idempotent matrix into retraction and section.
///
/// Given e with e² = e, compute the splitting:
///   s: ℝ^rank → ℝ^n  (section, columns of e's image basis)
///   r: ℝ^n → ℝ^rank  (retraction, rows of e's image basis)
///
/// such that r · s = Id_{rank} and s · r = e.
pub fn split_idempotent(e: &DMatrix<f64>, tolerance: f64) -> IdempotentSplitting {
    let n = e.nrows();
    assert_eq!(n, e.ncols(), "Idempotent must be square");

    // SVD: e = U Σ V^T. For an idempotent, singular values are 0 or 1.
    let svd = e.clone().svd(true, true);
    let u = svd.u.as_ref().expect("SVD U matrix");
    let vt = svd.v_t.as_ref().expect("SVD V^T matrix");
    let sigmas = &svd.singular_values;

    // Find columns corresponding to singular value ≈ 1
    let rank_indices: Vec<usize> = (0..sigmas.len())
        .filter(|&i| (sigmas[i] - 1.0).abs() < tolerance.max(0.1))
        .collect();
    let rank = rank_indices.len();

    if rank == 0 {
        return IdempotentSplitting {
            section: DMatrix::zeros(n, 0),
            retraction: DMatrix::zeros(0, n),
            image_dim: 0,
        };
    }

    // Section s: rank×1 columns of U corresponding to nonzero singular values
    // s is n×rank: columns of U for the image
    let mut section = DMatrix::zeros(n, rank);
    for (j, &idx) in rank_indices.iter().enumerate() {
        for i in 0..n {
            section[(i, j)] = u[(i, idx)];
        }
    }

    // Retraction r: rank×n: rows of V^T for the image
    let mut retraction = DMatrix::zeros(rank, n);
    for (i, &idx) in rank_indices.iter().enumerate() {
        for j in 0..n {
            retraction[(i, j)] = vt[(idx, j)];
        }
    }

    IdempotentSplitting {
        section,
        retraction,
        image_dim: rank,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_projection_is_idempotent() {
        // P = diag(1, 1, 0): projection onto first two coordinates.
        let p = DMatrix::from_row_slice(3, 3, &[1.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0]);
        let v = verify_idempotent(&p, 1e-10);
        assert!(
            v.is_idempotent,
            "Diagonal projection must be idempotent. Defect: {}",
            v.defect
        );
        assert_eq!(v.rank, 2, "Rank of diag(1,1,0) is 2");
    }

    #[test]
    fn test_identity_is_idempotent() {
        let id = DMatrix::identity(4, 4);
        let v = verify_idempotent(&id, 1e-10);
        assert!(v.is_idempotent);
        assert_eq!(v.rank, 4);
    }

    #[test]
    fn test_zero_is_idempotent() {
        let z = DMatrix::zeros(3, 3);
        let v = verify_idempotent(&z, 1e-10);
        assert!(v.is_idempotent, "Zero matrix is idempotent (0² = 0)");
        assert_eq!(v.rank, 0);
    }

    #[test]
    fn test_non_idempotent_detected() {
        // [[2, 0], [0, 0]]: 2² = 4 ≠ 2.
        let m = DMatrix::from_row_slice(2, 2, &[2.0, 0.0, 0.0, 0.0]);
        let v = verify_idempotent(&m, 1e-10);
        assert!(!v.is_idempotent);
    }

    #[test]
    fn test_split_diagonal_projection() {
        // P = diag(1, 1, 0): splits into s: R² ↪ R³ and r: R³ ↠ R².
        let p = DMatrix::from_row_slice(3, 3, &[1.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0]);
        let split = split_idempotent(&p, 1e-10);
        assert_eq!(split.image_dim, 2, "Image dimension should be 2");

        // Check r · s = Id_2
        let rs = &split.retraction * &split.section;
        let id2 = DMatrix::identity(2, 2);
        let rs_defect = frob_norm(&(&rs - &id2));
        assert!(
            rs_defect < 1e-8,
            "r·s must be identity on image. Defect: {}",
            rs_defect
        );

        // Check s · r = e (approximately — SVD basis may differ)
        let sr = &split.section * &split.retraction;
        let sr_defect = frob_norm(&(&sr - &p));
        assert!(
            sr_defect < 1e-8,
            "s·r must equal the idempotent. Defect: {}",
            sr_defect
        );
    }

    #[test]
    fn test_karoubi_morphism_valid() {
        // e = f = diag(1,0), g = diag(1,0). Then f·g·e = diag(1,0) = g. ✓
        let e = DMatrix::from_row_slice(2, 2, &[1.0, 0.0, 0.0, 0.0]);
        let f = DMatrix::from_row_slice(2, 2, &[1.0, 0.0, 0.0, 0.0]);
        let g = DMatrix::from_row_slice(2, 2, &[1.0, 0.0, 0.0, 0.0]);
        let morph = KaroubiMorphism { g, e, f };
        let v = verify_karoubi_morphism(&morph, 1e-10);
        assert!(v.is_valid, "f·g·e = g must hold. Defect: {}", v.defect);
    }

    #[test]
    fn test_karoubi_morphism_invalid() {
        // e = diag(1,0), f = diag(0,1), g = Id.
        // f·g·e = diag(0,1)·Id·diag(1,0) = diag(0,0) ≠ Id.
        let e = DMatrix::from_row_slice(2, 2, &[1.0, 0.0, 0.0, 0.0]);
        let f = DMatrix::from_row_slice(2, 2, &[0.0, 0.0, 0.0, 1.0]);
        let g = DMatrix::identity(2, 2);
        let morph = KaroubiMorphism { g, e, f };
        let v = verify_karoubi_morphism(&morph, 1e-10);
        assert!(!v.is_valid, "Incompatible idempotents should fail");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l106__idempotent_completion.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__idempotent_completion.rs bytes=5810 sha256=e1435ebe46f8e14881cd0da644a8e2c83e62b36c21546d35a902147e27325da8

use nalgebra::DMatrix;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct Idempotent {
    pub label: String,
    pub matrix: DMatrix<f64>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct IdempotentVerdict {
    pub is_idempotent: bool,
    pub defect: f64,
    pub rank: usize,
}

#[derive(Debug, Clone)]
pub struct KaroubiMorphism {
    pub g: DMatrix<f64>,
    pub e: DMatrix<f64>,
    pub f: DMatrix<f64>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct KaroubiMorphismVerdict {
    pub is_valid: bool,
    pub defect: f64,
}

#[derive(Debug, Clone)]
pub struct IdempotentSplitting {
    pub section: DMatrix<f64>,
    pub retraction: DMatrix<f64>,
    pub image_dim: usize,
}

fn frob_norm(m: &DMatrix<f64>) -> f64 {
    m.iter().map(|x| x * x).sum::<f64>().sqrt()
}

pub fn verify_idempotent(e: &DMatrix<f64>, tolerance: f64) -> IdempotentVerdict {
    assert_eq!(e.nrows(), e.ncols(), "Idempotent must be square");
    let e_squared = e * e;
    let diff = &e_squared - e;
    let defect = frob_norm(&diff);

    let svd = e.clone().svd(false, false);
    let rank = svd
        .singular_values
        .iter()
        .filter(|&&s| s > tolerance)
        .count();

    IdempotentVerdict {
        is_idempotent: defect <= tolerance,
        defect,
        rank,
    }
}

pub fn verify_karoubi_morphism(morph: &KaroubiMorphism, tolerance: f64) -> KaroubiMorphismVerdict {
    let fge = &morph.f * &morph.g * &morph.e;
    let diff = &fge - &morph.g;
    let defect = frob_norm(&diff);
    KaroubiMorphismVerdict {
        is_valid: defect <= tolerance,
        defect,
    }
}

pub fn split_idempotent(e: &DMatrix<f64>, tolerance: f64) -> IdempotentSplitting {
    let n = e.nrows();
    assert_eq!(n, e.ncols(), "Idempotent must be square");

    let svd = e.clone().svd(true, true);
    let u = svd.u.as_ref().expect("SVD U matrix");
    let vt = svd.v_t.as_ref().expect("SVD V^T matrix");
    let sigmas = &svd.singular_values;

    let rank_indices: Vec<usize> = (0..sigmas.len())
        .filter(|&i| (sigmas[i] - 1.0).abs() < tolerance.max(0.1))
        .collect();
    let rank = rank_indices.len();

    if rank == 0 {
        return IdempotentSplitting {
            section: DMatrix::zeros(n, 0),
            retraction: DMatrix::zeros(0, n),
            image_dim: 0,
        };
    }

    let mut section = DMatrix::zeros(n, rank);
    for (j, &idx) in rank_indices.iter().enumerate() {
        for i in 0..n {
            section[(i, j)] = u[(i, idx)];
        }
    }

    let mut retraction = DMatrix::zeros(rank, n);
    for (i, &idx) in rank_indices.iter().enumerate() {
        for j in 0..n {
            retraction[(i, j)] = vt[(idx, j)];
        }
    }

    IdempotentSplitting {
        section,
        retraction,
        image_dim: rank,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_projection_is_idempotent() {
        let p = DMatrix::from_row_slice(3, 3, &[1.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0]);
        let v = verify_idempotent(&p, 1e-10);
        assert!(
            v.is_idempotent,
            "Diagonal projection must be idempotent. Defect: {}",
            v.defect
        );
        assert_eq!(v.rank, 2, "Rank of diag(1,1,0) is 2");
    }

    #[test]
    fn test_identity_is_idempotent() {
        let id = DMatrix::identity(4, 4);
        let v = verify_idempotent(&id, 1e-10);
        assert!(v.is_idempotent);
        assert_eq!(v.rank, 4);
    }

    #[test]
    fn test_zero_is_idempotent() {
        let z = DMatrix::zeros(3, 3);
        let v = verify_idempotent(&z, 1e-10);
        assert!(v.is_idempotent, "Zero matrix is idempotent (0² = 0)");
        assert_eq!(v.rank, 0);
    }

    #[test]
    fn test_non_idempotent_detected() {
        let m = DMatrix::from_row_slice(2, 2, &[2.0, 0.0, 0.0, 0.0]);
        let v = verify_idempotent(&m, 1e-10);
        assert!(!v.is_idempotent);
    }

    #[test]
    fn test_split_diagonal_projection() {
        let p = DMatrix::from_row_slice(3, 3, &[1.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0]);
        let split = split_idempotent(&p, 1e-10);
        assert_eq!(split.image_dim, 2, "Image dimension should be 2");

        let rs = &split.retraction * &split.section;
        let id2 = DMatrix::identity(2, 2);
        let rs_defect = frob_norm(&(&rs - &id2));
        assert!(
            rs_defect < 1e-8,
            "r·s must be identity on image. Defect: {}",
            rs_defect
        );

        let sr = &split.section * &split.retraction;
        let sr_defect = frob_norm(&(&sr - &p));
        assert!(
            sr_defect < 1e-8,
            "s·r must equal the idempotent. Defect: {}",
            sr_defect
        );
    }

    #[test]
    fn test_karoubi_morphism_valid() {
        let e = DMatrix::from_row_slice(2, 2, &[1.0, 0.0, 0.0, 0.0]);
        let f = DMatrix::from_row_slice(2, 2, &[1.0, 0.0, 0.0, 0.0]);
        let g = DMatrix::from_row_slice(2, 2, &[1.0, 0.0, 0.0, 0.0]);
        let morph = KaroubiMorphism { g, e, f };
        let v = verify_karoubi_morphism(&morph, 1e-10);
        assert!(v.is_valid, "f·g·e = g must hold. Defect: {}", v.defect);
    }

    #[test]
    fn test_karoubi_morphism_invalid() {
        let e = DMatrix::from_row_slice(2, 2, &[1.0, 0.0, 0.0, 0.0]);
        let f = DMatrix::from_row_slice(2, 2, &[0.0, 0.0, 0.0, 1.0]);
        let g = DMatrix::identity(2, 2);
        let morph = KaroubiMorphism { g, e, f };
        let v = verify_karoubi_morphism(&morph, 1e-10);
        assert!(!v.is_valid, "Incompatible idempotents should fail");
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__idempotent_completion.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l365__idempotent_completion.rs bytes=1909 sha256=33d227a776e11b6d56b3a7896790cff2a52e55ff1bc1dcfc381064279029d7ef
//! L365 — Idempotent Completion Judge
//!
//! **Operator:** Karoubi envelope — tests if all idempotents split.
//!
//! An additive category is idempotent-complete if every idempotent
//! e: X → X (e² = e) has an image: X ≅ im(e) ⊕ ker(e).

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct IdempotentProfile {
    /// Total idempotent morphisms found.
    pub total_idempotents: usize,
    /// Number that split (have image decomposition).
    pub split_count: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct IdempotentVerdict {
    pub split_ratio: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_idempotent_completion(profile: &IdempotentProfile) -> IdempotentVerdict {
    let ratio = if profile.total_idempotents > 0 {
        profile.split_count as f64 / profile.total_idempotents as f64
    } else {
        1.0
    };

    let verdict = if (ratio - 1.0).abs() < 1e-10 {
        GovernanceVerdict::Pass
    } else if ratio >= 0.8 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    IdempotentVerdict {
        split_ratio: ratio,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_all_split() {
        let p = IdempotentProfile {
            total_idempotents: 10,
            split_count: 10,
        };
        assert_eq!(
            judge_idempotent_completion(&p).verdict,
            GovernanceVerdict::Pass
        );
    }

    #[test]
    fn test_unsplit() {
        let p = IdempotentProfile {
            total_idempotents: 10,
            split_count: 5,
        };
        assert_eq!(
            judge_idempotent_completion(&p).verdict,
            GovernanceVerdict::Halt
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l365__idempotent_completion.rs
