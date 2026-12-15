use crate::obstruction_engine::types::TwoCellComplex;

pub fn apply_d1(complex: &TwoCellComplex, h1: &[f64]) -> Result<Vec<f64>, String> {
    let edge_count = complex.graph.edges().len();

    if h1.len() != edge_count {
        return Err(format!(
            "h1 length mismatch: got {}, expected {}",
            h1.len(),
            edge_count
        ));
    }

    let mut out = Vec::with_capacity(complex.two_cells.len());

    for cell in &complex.two_cells {
        let mut sum = 0.0;

        for &(edge_idx, sign) in &cell.boundary {
            if edge_idx >= edge_count {
                return Err(format!(
                    "two-cell references invalid edge index {}",
                    edge_idx
                ));
            }

            if sign != 1 && sign != -1 {
                return Err(format!("invalid boundary sign {}", sign));
            }

            sum += (sign as f64) * h1[edge_idx];
        }

        out.push(sum);
    }

    Ok(out)
}

pub fn gamma2(complex: &TwoCellComplex, h1: &[f64]) -> Result<f64, String> {
    let closure = apply_d1(complex, h1)?;
    Ok(closure.iter().map(|x| x.abs()).sum())
}

pub fn r_cl(phi1: f64, gamma2: f64, eps: f64) -> Result<f64, String> {
    if !phi1.is_finite() || !gamma2.is_finite() {
        return Err("non-finite Phi1 or Gamma2".into());
    }

    if !eps.is_finite() || eps <= 0.0 {
        return Err("eps must be positive and finite".into());
    }

    if phi1 > eps {
        Ok(gamma2 / phi1)
    } else if gamma2 <= eps {
        Ok(0.0)
    } else {
        Ok(f64::INFINITY)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::types::{FinitePosetGraph, TwoCell};

    fn make_test_complex() -> TwoCellComplex {
        let graph = FinitePosetGraph::from_pairs(&[(0, 1), (1, 2), (2, 0)]);
        TwoCellComplex {
            graph,
            two_cells: vec![TwoCell {
                boundary: vec![(0, 1), (1, 1), (2, 1)],
            }],
        }
    }

    #[test]
    fn test_apply_d1_invalid_edge_index() {
        let mut complex = make_test_complex();
        complex.two_cells[0].boundary = vec![(99, 1)];
        let h1 = vec![1.0, 1.0, 1.0];
        assert!(apply_d1(&complex, &h1).is_err());
    }

    #[test]
    fn test_apply_d1_invalid_sign() {
        let mut complex = make_test_complex();
        complex.two_cells[0].boundary = vec![(0, 2)];
        let h1 = vec![1.0, 1.0, 1.0];
        assert!(apply_d1(&complex, &h1).is_err());
    }

    #[test]
    fn test_apply_d1_h1_len_mismatch() {
        let complex = make_test_complex();
        let h1 = vec![1.0, 1.0]; // Should be 3
        assert!(apply_d1(&complex, &h1).is_err());
    }

    #[test]
    fn test_r_cl_phi1_zero_gamma_positive() {
        let r = r_cl(0.0, 1.0, 1e-9).unwrap();
        assert_eq!(r, std::f64::INFINITY);
    }

    #[test]
    fn test_r_cl_phi1_zero_gamma_zero() {
        let r = r_cl(0.0, 0.0, 1e-9).unwrap();
        assert_eq!(r, 0.0);
    }
}
