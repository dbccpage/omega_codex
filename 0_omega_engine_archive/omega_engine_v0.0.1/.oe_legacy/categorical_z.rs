
use crate::ascent::algebra::lambdas::l035::symmetry_analysis::HamiltonianDescriptor;
use crate::ascent::algebra::lambdas::l040::frustration_transport::Ring3Result;
use std::collections::HashSet;

pub fn symmetric_eigenvalues(a: &[Vec<f64>]) -> Vec<f64> {
    let n = a.len();
    if n == 0 {
        return vec![];
    }
    let flat: Vec<f64> = (0..n)
        .flat_map(|col| (0..n).map(move |row| a[row][col]))
        .collect();
    let mat = nalgebra::DMatrix::from_column_slice(n, n, &flat);
    let sym = nalgebra::SymmetricEigen::new(mat);
    let mut eigs: Vec<f64> = sym.eigenvalues.iter().copied().collect();
    eigs.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
    eigs
}

pub fn free_fermion_z(desc: &HamiltonianDescriptor, beta: f64) -> f64 {
    let n = desc.n_sites;
    if n == 0 {
        return 1.0;
    }

    let mut k_matrix = vec![vec![0.0f64; n]; n];
    {
        let mut __iter = (desc.adjacency.iter().enumerate()).into_iter();
        loop {
            match __iter.next() {
                Some((i, &(u, v))) => {
                    if u >= n || v >= n {
                        continue;
                    }
                    let t = desc
                        .hopping
                        .as_ref()
                        .and_then(|h| h.get(i))
                        .copied()
                        .unwrap_or(1.0);
                    let sign = desc
                        .edge_signs
                        .as_ref()
                        .and_then(|s| s.get(i))
                        .map(|&s| if s == 1 { -1.0 } else { 1.0 })
                        .unwrap_or(1.0);
                    k_matrix[u][v] += -t * sign;
                    k_matrix[v][u] += -t * sign;
                }
                None => break,
            }
        }
    }

    let eigenvalues = symmetric_eigenvalues(&k_matrix);

    let log_z: f64 = eigenvalues
        .iter()
        .map(|&e| {
            let x = -beta * e;
            if x > 20.0 {
                x
            } else if x < -20.0 {
                0.0
            } else {
                (1.0 + x.exp()).ln()
            }
        })
        .sum();

    (2.0 * log_z).exp()
}

pub fn kan_colimit_z(desc: &HamiltonianDescriptor, ring3: &Ring3Result, beta: f64) -> f64 {
    let mut log_z_total = 0.0;

    {
        let mut __iter = (&ring3.decomposition.sign_free_domains).into_iter();
        loop {
            match __iter.next() {
                Some(domain) => {
                    if domain.vertices.is_empty() {
                        continue;
                    }

                    let domain_verts: HashSet<usize> = domain.vertices.iter().copied().collect();

                    let mut remap: Vec<usize> = vec![0; desc.n_sites];
                    {
                        let mut __iter = (domain.vertices.iter().enumerate()).into_iter();
                        loop {
                            match __iter.next() {
                                Some((new_idx, &old_idx)) => {
                                    remap[old_idx] = new_idx;
                                }
                                None => break,
                            }
                        }
                    }

                    let mut remapped_edges = Vec::new();
                    let mut remapped_edge_signs = Vec::new();
                    {
                        let mut __iter = (desc.adjacency.iter().enumerate()).into_iter();
                        loop {
                            match __iter.next() {
                                Some((i, &(u, v))) => {
                                    if domain_verts.contains(&u) && domain_verts.contains(&v) {
                                        remapped_edges.push((remap[u], remap[v]));
                                        let sign = desc
                                            .edge_signs
                                            .as_ref()
                                            .and_then(|s| s.get(i))
                                            .copied()
                                            .unwrap_or(0);
                                        remapped_edge_signs.push(sign);
                                    }
                                }
                                None => break,
                            }
                        }
                    }

                    let sub_desc = HamiltonianDescriptor {
                        n_sites: domain.vertices.len(),
                        adjacency: remapped_edges,
                        edge_signs: if remapped_edge_signs.is_empty() {
                            None
                        } else {
                            Some(remapped_edge_signs)
                        },
                        filling: desc.filling.clone(),
                        hopping: None,
                        interaction_u: desc.interaction_u,
                        has_spin_orbit: false,
                        name: format!("{}_domain", desc.name),
                    };

                    let z_domain = free_fermion_z(&sub_desc, beta);
                    if z_domain > 0.0 {
                        log_z_total += z_domain.ln();
                    }
                }
                None => break,
            }
        }
    }

    let boundary_factor = ring3.boundary_sign_estimate.max(1e-100);
    log_z_total += boundary_factor.ln();

    log_z_total.exp()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::algebra::lambdas::l035::symmetry_analysis::{
        Filling, HamiltonianDescriptor,
    };

    fn chain_descriptor(n: usize) -> HamiltonianDescriptor {
        let adjacency: Vec<(usize, usize)> = (0..n.saturating_sub(1)).map(|i| (i, i + 1)).collect();
        HamiltonianDescriptor {
            n_sites: n,
            adjacency,
            edge_signs: None,
            filling: Filling::HalfFilled,
            hopping: None,
            interaction_u: 0.0,
            has_spin_orbit: false,
            name: "test_chain".to_string(),
        }
    }

    #[test]
    fn test_free_fermion_z_empty_system() {
        let desc = HamiltonianDescriptor {
            n_sites: 0,
            adjacency: vec![],
            edge_signs: None,
            filling: Filling::HalfFilled,
            hopping: None,
            interaction_u: 0.0,
            has_spin_orbit: false,
            name: "empty".to_string(),
        };
        let z = free_fermion_z(&desc, 1.0);
        assert!(
            (z - 1.0).abs() < 1e-10,
            "Z for empty system should be 1.0, got {}",
            z
        );
    }

    #[test]
    fn test_free_fermion_z_single_site_no_hopping() {
        let desc = chain_descriptor(1);
        let beta = 1.0;
        let z = free_fermion_z(&desc, beta);
        assert!(
            (z - 4.0).abs() < 1e-10,
            "Z for single site should be 4.0, got {}",
            z
        );
    }

    #[test]
    fn test_free_fermion_z_two_site_chain() {
        let desc = chain_descriptor(2);
        let beta = 1.0;
        let z = free_fermion_z(&desc, beta);

        let expected_log_z = 2.0 * ((1.0_f64 + (-beta).exp()).ln() + (1.0_f64 + beta.exp()).ln());
        let expected_z = expected_log_z.exp();

        assert!(
            (z - expected_z).abs() / expected_z.max(1e-15) < 1e-8,
            "Two-site chain Z mismatch: got {}, expected {}",
            z,
            expected_z
        );
    }

    #[test]
    fn test_free_fermion_z_zero_temperature_limit() {
        let desc = chain_descriptor(2);
        let beta_large = 50.0;
        let z = free_fermion_z(&desc, beta_large);
        let log_z = z.ln();

        assert!(
            (log_z - 2.0 * beta_large).abs() < 1.0,
            "Zero-temperature log Z should be ~2*beta={}, got {}",
            2.0 * beta_large,
            log_z
        );
    }

    #[test]
    fn test_symmetric_eigenvalues_identity() {
        let mat = vec![vec![1.0, 0.0], vec![0.0, 1.0]];
        let eigs = symmetric_eigenvalues(&mat);
        assert_eq!(eigs.len(), 2);
        assert!((eigs[0] - 1.0).abs() < 1e-10);
        assert!((eigs[1] - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_symmetric_eigenvalues_known_matrix() {
        let mat = vec![vec![2.0, 1.0], vec![1.0, 2.0]];
        let eigs = symmetric_eigenvalues(&mat);
        assert_eq!(eigs.len(), 2);
        assert!(
            (eigs[0] - 1.0).abs() < 1e-10,
            "First eigenvalue should be 1.0, got {}",
            eigs[0]
        );
        assert!(
            (eigs[1] - 3.0).abs() < 1e-10,
            "Second eigenvalue should be 3.0, got {}",
            eigs[1]
        );
    }
}
