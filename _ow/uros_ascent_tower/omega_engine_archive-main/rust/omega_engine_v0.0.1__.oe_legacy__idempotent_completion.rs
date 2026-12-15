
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
