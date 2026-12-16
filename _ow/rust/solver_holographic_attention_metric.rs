use nalgebra::DMatrix;

/// Boundary metric witness derived from an attention matrix.
///
/// This is a pure transform from nonnegative boundary affinities to edge costs,
/// directed geodesic distances, and region boundary cut areas. It does not
/// classify contradictions, rank summaries, or acceptance decisions.
#[derive(Debug, Clone)]
pub struct HolographicAttentionMetric {
    pub edge_costs: DMatrix<f64>,
    pub geodesic_distances: DMatrix<f64>,
    pub region_boundary_areas: Vec<f64>,
}

/// Computes a boundary metric from attention affinities using `cost = -ln(a)`.
///
/// Zero attention means no directed edge. Diagonal distances are zero. The
/// region boundary areas are the directed cut costs from each region to its
/// complement; they are observable witnesses, not Ryu-Takayanagi theorem
/// claims and not policy scores.
pub fn holographic_attention_metric(
    attention: &DMatrix<f64>,
    regions: &[Vec<usize>],
) -> Result<HolographicAttentionMetric, String> {
    if attention.nrows() != attention.ncols() {
        return Err("attention matrix must be square".to_string());
    }
    if attention
        .iter()
        .any(|x| !x.is_finite() || *x <= 0.0 || *x > 1.0)
    {
        return Err("attention entries must be finite probabilities in (0, 1]".to_string());
    }

    let edge_costs = attention_to_costs(attention);
    let geodesic_distances = floyd_warshall(&edge_costs);
    let region_boundary_areas = regions
        .iter()
        .map(|region| directed_boundary_area(&edge_costs, region))
        .collect::<Result<Vec<_>, _>>()?;

    Ok(HolographicAttentionMetric {
        edge_costs,
        geodesic_distances,
        region_boundary_areas,
    })
}

pub fn attention_to_costs(attention: &DMatrix<f64>) -> DMatrix<f64> {
    let n = attention.nrows();
    let mut costs = DMatrix::from_element(n, n, f64::INFINITY);
    for i in 0..n {
        costs[(i, i)] = 0.0;
        for j in 0..n {
            if i != j && attention[(i, j)] > 0.0 {
                costs[(i, j)] = -attention[(i, j)].ln();
            }
        }
    }
    costs
}

pub fn floyd_warshall(costs: &DMatrix<f64>) -> DMatrix<f64> {
    let n = costs.nrows();
    let mut dist = costs.clone();
    for k in 0..n {
        for i in 0..n {
            for j in 0..n {
                let via_k = dist[(i, k)] + dist[(k, j)];
                if via_k < dist[(i, j)] {
                    dist[(i, j)] = via_k;
                }
            }
        }
    }
    dist
}

pub fn directed_boundary_area(costs: &DMatrix<f64>, region: &[usize]) -> Result<f64, String> {
    let n = costs.nrows();
    if region.iter().any(|i| *i >= n) {
        return Err("region index out of bounds".to_string());
    }

    let mut in_region = vec![false; n];
    for &i in region {
        in_region[i] = true;
    }

    let mut area = 0.0;
    for i in 0..n {
        if !in_region[i] {
            continue;
        }
        for j in 0..n {
            if !in_region[j] && costs[(i, j)].is_finite() {
                area += costs[(i, j)];
            }
        }
    }
    Ok(area)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn computes_directed_attention_metric() {
        let attention = DMatrix::from_row_slice(2, 2, &[1.0, 0.5, 0.25, 1.0]);

        let metric = holographic_attention_metric(&attention, &[vec![0]]).unwrap();

        assert_eq!(metric.edge_costs[(0, 0)], 0.0);
        assert!((metric.edge_costs[(0, 1)] - std::f64::consts::LN_2).abs() < 1e-12);
        assert!((metric.region_boundary_areas[0] - std::f64::consts::LN_2).abs() < 1e-12);
    }
}
