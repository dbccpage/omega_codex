use nalgebra::DMatrix;

use crate::obstruction_engine::solvers::solver_resolution_free_sheaf_cohomology::{
    nullspace, resolution_free_sheaf_cohomology, SheafCochainComplex,
};

/// Degree-wise restriction pair `C^k(U), C^k(V) -> C^k(U ∩ V)`.
#[derive(Debug, Clone)]
pub struct MayerVietorisRestriction {
    pub degree: usize,
    pub u_to_intersection: DMatrix<f64>,
    pub v_to_intersection: DMatrix<f64>,
}

/// Mayer-Vietoris gluing witness.
#[derive(Debug, Clone)]
pub struct MayerVietorisOutput {
    pub cohomology_dimensions_u: Vec<usize>,
    pub cohomology_dimensions_v: Vec<usize>,
    pub cohomology_dimensions_intersection: Vec<usize>,
    pub difference_maps: Vec<DMatrix<f64>>,
    pub gluing_kernels: Vec<DMatrix<f64>>,
}

/// Computes the degree-wise Mayer-Vietoris difference maps
/// `(z_U, z_V) -> r_U(z_U) - r_V(z_V)` and their gluing kernels.
///
/// This is a pure local-to-global algebraic witness. It returns the maps and
/// kernels; it does not select a preferred patch or score consistency.
pub fn compute_mayer_vietoris_gluing_witness(
    cochains_u: &SheafCochainComplex,
    cochains_v: &SheafCochainComplex,
    cochains_intersection: &SheafCochainComplex,
    restrictions: &[MayerVietorisRestriction],
    tolerance: f64,
) -> Result<MayerVietorisOutput, String> {
    let h_u = resolution_free_sheaf_cohomology(cochains_u, tolerance)?;
    let h_v = resolution_free_sheaf_cohomology(cochains_v, tolerance)?;
    let h_i = resolution_free_sheaf_cohomology(cochains_intersection, tolerance)?;

    let mut difference_maps = Vec::with_capacity(restrictions.len());
    let mut gluing_kernels = Vec::with_capacity(restrictions.len());

    for restriction in restrictions {
        let degree = restriction.degree;
        let u_dim = *cochains_u
            .cochain_dimensions
            .get(degree)
            .ok_or_else(|| format!("missing U cochain degree {degree}"))?;
        let v_dim = *cochains_v
            .cochain_dimensions
            .get(degree)
            .ok_or_else(|| format!("missing V cochain degree {degree}"))?;
        let i_dim = *cochains_intersection
            .cochain_dimensions
            .get(degree)
            .ok_or_else(|| format!("missing intersection cochain degree {degree}"))?;

        if restriction.u_to_intersection.nrows() != i_dim
            || restriction.u_to_intersection.ncols() != u_dim
        {
            return Err(format!(
                "U restriction has incompatible dimensions in degree {degree}"
            ));
        }
        if restriction.v_to_intersection.nrows() != i_dim
            || restriction.v_to_intersection.ncols() != v_dim
        {
            return Err(format!(
                "V restriction has incompatible dimensions in degree {degree}"
            ));
        }

        let mut difference = DMatrix::zeros(i_dim, u_dim + v_dim);
        difference
            .view_mut((0, 0), (i_dim, u_dim))
            .copy_from(&restriction.u_to_intersection);
        difference
            .view_mut((0, u_dim), (i_dim, v_dim))
            .copy_from(&(-&restriction.v_to_intersection));

        let kernel = nullspace(&difference, tolerance);
        difference_maps.push(difference);
        gluing_kernels.push(kernel);
    }

    Ok(MayerVietorisOutput {
        cohomology_dimensions_u: h_u.cohomology_dimensions,
        cohomology_dimensions_v: h_v.cohomology_dimensions,
        cohomology_dimensions_intersection: h_i.cohomology_dimensions,
        difference_maps,
        gluing_kernels,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn computes_kernel_of_equal_restrictions() {
        let point = SheafCochainComplex {
            cochain_dimensions: vec![1],
            coboundaries: vec![],
        };
        let r = MayerVietorisRestriction {
            degree: 0,
            u_to_intersection: DMatrix::identity(1, 1),
            v_to_intersection: DMatrix::identity(1, 1),
        };

        let output =
            compute_mayer_vietoris_gluing_witness(&point, &point, &point, &[r], 1e-10).unwrap();

        assert_eq!(output.gluing_kernels[0].ncols(), 1);
    }
}
