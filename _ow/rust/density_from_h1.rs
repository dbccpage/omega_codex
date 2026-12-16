//! Pure bridge from L1 Hodge residuals to density matrices.
//!
//! This module only computes algebraic carriers derived from h1:
//! sector weights, normalized probabilities, optional witnessed phases,
//! and the corresponding density matrix. It does not rank, select, accept,
//! tune, or compare candidates.

use crate::obstruction_engine::algebra::scalars::complex::C64;
use crate::obstruction_engine::types::density_matrix::DensityMatrix;

/// Numerical zero guard only.
/// Does NOT define acceptance or threshold semantics.
const MASS_EPS: f64 = 1e-12;

#[derive(Debug, Clone, PartialEq)]
pub struct H1Sector {
    pub index: usize,
    pub edge_indices: Vec<usize>,
    pub weight: f64,
    pub probability: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct SectorMassCertificate {
    pub phi1: f64,
    pub sector_weight_sum: f64,
    pub mass_error: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub struct H1SectorDecomposition {
    pub sectors: Vec<H1Sector>,
    pub certificate: SectorMassCertificate,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PhaseWitnessKind {
    OrientedCycleTransport,
    PathGroupoidRepresentation,
    UnitaryRepresentation,
}

#[derive(Debug, Clone, PartialEq)]
pub struct PhaseWitness {
    pub kind: PhaseWitnessKind,
    pub phases: Vec<f64>,
}

#[derive(Debug, Clone)]
pub struct H1Density {
    pub density: DensityMatrix,
    pub sectors: H1SectorDecomposition,
    pub phase_witness: Option<PhaseWitness>,
}

pub fn edge_sector_decomposition(h1: &[f64]) -> Option<H1SectorDecomposition> {
    if h1.is_empty() || h1.iter().any(|value| !value.is_finite()) {
        return None;
    }

    let phi1: f64 = h1.iter().map(|value| value.abs()).sum();
    if phi1 <= MASS_EPS {
        return None;
    }

    let sectors: Vec<H1Sector> = h1
        .iter()
        .enumerate()
        .map(|(index, value)| {
            let weight = value.abs();
            H1Sector {
                index,
                edge_indices: vec![index],
                weight,
                probability: weight / phi1,
            }
        })
        .collect();

    Some(with_certificate(sectors, phi1))
}

pub fn incidence_sector_decomposition(
    n_nodes: usize,
    edges: &[(usize, usize)],
    h1: &[f64],
) -> Result<Option<H1SectorDecomposition>, String> {
    if n_nodes == 0 || h1.is_empty() {
        return Ok(None);
    }
    if edges.len() != h1.len() {
        return Err(format!(
            "h1 length {} does not match edge count {}",
            h1.len(),
            edges.len()
        ));
    }
    if h1.iter().any(|value| !value.is_finite()) {
        return Err("h1 contains non-finite residual".into());
    }

    let phi1: f64 = h1.iter().map(|value| value.abs()).sum();
    if phi1 <= MASS_EPS {
        return Ok(None);
    }

    let mut weights = vec![0.0; n_nodes];
    let mut edge_indices = vec![Vec::new(); n_nodes];

    for (edge_index, &(u, v)) in edges.iter().enumerate() {
        if u >= n_nodes || v >= n_nodes {
            return Err(format!(
                "edge {} has endpoint outside node carrier of dimension {}",
                edge_index, n_nodes
            ));
        }

        let half_weight = 0.5 * h1[edge_index].abs();
        weights[u] += half_weight;
        weights[v] += half_weight;
        edge_indices[u].push(edge_index);
        edge_indices[v].push(edge_index);
    }

    let sectors: Vec<H1Sector> = weights
        .into_iter()
        .enumerate()
        .map(|(index, weight)| H1Sector {
            index,
            edge_indices: std::mem::take(&mut edge_indices[index]),
            weight,
            probability: weight / phi1,
        })
        .collect();

    Ok(Some(with_certificate(sectors, phi1)))
}

/// NON-CANONICAL.
/// Diagnostic / alternative representation only.
/// MUST NOT be used in evaluator or Ξ.
pub fn diagonal_density_from_h1(h1: &[f64]) -> Option<H1Density> {
    edge_sector_decomposition(h1).and_then(|sectors| density_from_sectors_diagonal(sectors).ok())
}

/// CANONICAL density construction.
/// This is the ONLY density allowed for evaluator / Ξ.
pub fn density_from_h1(h1: &[f64]) -> Option<H1Density> {
    let density = rank_one_density_from_residual(h1)?;
    let sectors = edge_sector_decomposition(h1)?;

    Some(H1Density {
        density,
        sectors,
        phase_witness: None,
    })
}

/// Constructs the canonical minimal rank-one density ρ(h) = |h><h| / <h,h>
/// from the residual vector h. It discards complex topological weights/diagonals
/// and ensures it's purely rank-1.
pub fn rank_one_density_from_residual(h1: &[f64]) -> Option<DensityMatrix> {
    if h1.is_empty() || h1.iter().all(|&v| v.abs() <= 1e-12) {
        return None;
    }
    let psi: Vec<C64> = h1.iter().map(|&v| C64::real(v)).collect();
    Some(DensityMatrix::pure(&psi))
}

pub fn density_from_h1_with_phase_witness(
    h1: &[f64],
    witness: PhaseWitness,
) -> Result<Option<H1Density>, String> {
    let Some(sectors) = edge_sector_decomposition(h1) else {
        return Ok(None);
    };
    density_from_sectors_with_phase(sectors, witness).map(Some)
}

/// NON-CANONICAL.
/// Diagnostic / alternative representation only.
/// MUST NOT be used in evaluator or Ξ.
pub fn incidence_density_from_h1(
    n_nodes: usize,
    edges: &[(usize, usize)],
    h1: &[f64],
) -> Result<Option<H1Density>, String> {
    let Some(sectors) = incidence_sector_decomposition(n_nodes, edges, h1)? else {
        return Ok(None);
    };
    density_from_sectors_diagonal(sectors).map(Some)
}

/// NON-CANONICAL.
/// Diagnostic / alternative representation only.
/// MUST NOT be used in evaluator or Ξ.
pub fn density_for_carrier_dim(
    carrier_dim: usize,
    n_nodes: usize,
    edges: &[(usize, usize)],
    h1: &[f64],
) -> Result<Option<H1Density>, String> {
    if carrier_dim == n_nodes {
        return incidence_density_from_h1(n_nodes, edges, h1);
    }
    if carrier_dim == h1.len() {
        return Ok(density_from_h1(h1));
    }

    Err(format!(
        "density carrier dimension {} matches neither node count {} nor h1 length {}",
        carrier_dim,
        n_nodes,
        h1.len()
    ))
}

/// NON-CANONICAL.
/// Diagnostic / alternative representation only.
/// MUST NOT be used in evaluator or Ξ.
pub fn density_from_sectors_diagonal(sectors: H1SectorDecomposition) -> Result<H1Density, String> {
    if sectors.sectors.is_empty() {
        return Err("sector decomposition is empty".into());
    }
    if sectors
        .sectors
        .iter()
        .any(|sector| !sector.weight.is_finite() || !sector.probability.is_finite())
    {
        return Err("sector decomposition contains non-finite mass".into());
    }

    let probabilities: Vec<f64> = sectors
        .sectors
        .iter()
        .map(|sector| sector.probability)
        .collect();

    let density = DensityMatrix::from_diagonal_probs(&probabilities);
    Ok(H1Density {
        density,
        sectors,
        phase_witness: None,
    })
}

pub fn density_from_sectors_with_phase(
    sectors: H1SectorDecomposition,
    witness: PhaseWitness,
) -> Result<H1Density, String> {
    if sectors.sectors.is_empty() {
        return Err("sector decomposition is empty".into());
    }
    if sectors
        .sectors
        .iter()
        .any(|sector| !sector.weight.is_finite() || !sector.probability.is_finite())
    {
        return Err("sector decomposition contains non-finite mass".into());
    }

    let probabilities: Vec<f64> = sectors
        .sectors
        .iter()
        .map(|sector| sector.probability)
        .collect();

    if witness.phases.len() != sectors.sectors.len() {
        return Err(format!(
            "phase witness length {} does not match sector count {}",
            witness.phases.len(),
            sectors.sectors.len()
        ));
    }
    if witness.phases.iter().any(|phase| !phase.is_finite()) {
        return Err("phase witness contains non-finite phase".into());
    }

    let amplitudes: Vec<C64> = probabilities
        .iter()
        .zip(witness.phases.iter())
        .map(|(probability, phase)| C64::polar(probability.sqrt(), *phase))
        .collect();
    let density = DensityMatrix::pure(&amplitudes);

    Ok(H1Density {
        density,
        sectors,
        phase_witness: Some(witness),
    })
}

fn with_certificate(sectors: Vec<H1Sector>, phi1: f64) -> H1SectorDecomposition {
    let sector_weight_sum: f64 = sectors.iter().map(|sector| sector.weight).sum();
    H1SectorDecomposition {
        sectors,
        certificate: SectorMassCertificate {
            phi1,
            sector_weight_sum,
            mass_error: (sector_weight_sum - phi1).abs(),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn edge_sector_weights_sum_to_phi1() {
        let sectors = edge_sector_decomposition(&[2.0, -3.0, 0.0]).unwrap();
        assert!((sectors.certificate.phi1 - 5.0).abs() < 1e-12);
        assert!((sectors.certificate.sector_weight_sum - 5.0).abs() < 1e-12);
        assert!(sectors.certificate.mass_error < 1e-12);
    }

    #[test]
    fn incidence_sectors_conserve_mass() {
        let edges = [(0, 1), (1, 2)];
        let sectors = incidence_sector_decomposition(3, &edges, &[2.0, -4.0])
            .unwrap()
            .unwrap();
        assert!((sectors.certificate.phi1 - 6.0).abs() < 1e-12);
        assert!((sectors.certificate.sector_weight_sum - 6.0).abs() < 1e-12);
        assert!(sectors.certificate.mass_error < 1e-12);
    }

    #[test]
    fn phase_witness_dimension_mismatch_errors() {
        let witness = PhaseWitness {
            kind: PhaseWitnessKind::OrientedCycleTransport,
            phases: vec![0.0],
        };
        let err = density_from_h1_with_phase_witness(&[1.0, 2.0], witness).unwrap_err();
        assert!(err.contains("phase witness length"));
    }
}
