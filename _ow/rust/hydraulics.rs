// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__topological_geology__hydraulics.rs bytes=4146 sha256=1f38882955a33309c5c579ba2d554506eee02a4b9967b4cf33a30ac7c8f0e63d
//! Hydraulic flow and Darcy transport
//!
//! Problem 22: Darcy Flow as a Cosheaf Transport Operator

/// An edge in the porous media graph carrying hydraulic conductivity.
#[derive(Debug, Clone)]
pub struct HydraulicEdge {
    pub from: usize,
    pub to: usize,
    pub conductivity: f64,
    pub length: f64,
}

/// A node in the porous media graph carrying hydraulic head.
#[derive(Debug, Clone)]
pub struct HydraulicNode {
    pub id: usize,
    pub head: f64,
}

/// Darcy flux along a single edge: q = -K . (Delta h / L).
///
/// The cosheaf property: restriction to a sub-domain preserves
/// the flux additivity (cosections push forward under refinement).
#[derive(Debug, Clone)]
pub struct DarcyFlux {
    pub edge_from: usize,
    pub edge_to: usize,
    pub flux: f64,
}

// ============================================================================
// Problem 22: Darcy Flow as a Cosheaf Transport Operator
// ============================================================================

/// Compute Darcy flux on every edge of the hydraulic graph.
///
/// ```text
/// darcy_transport: (&[HydraulicNode], &[HydraulicEdge]) -> Vec<DarcyFlux>
/// ```
///
/// This is a cosheaf morphism: the flux on a coarsened mesh equals
/// the sum of fluxes on its refined sub-edges (cosheaf pushforward).
pub fn darcy_transport(nodes: &[HydraulicNode], edges: &[HydraulicEdge]) -> Vec<DarcyFlux> {
    edges
        .iter()
        .filter_map(|e| {
            let h_from = nodes.iter().find(|n| n.id == e.from).map(|n| n.head);
            let h_to = nodes.iter().find(|n| n.id == e.to).map(|n| n.head);
            match (h_from, h_to) {
                (Some(hf), Some(ht)) => Some(DarcyFlux {
                    edge_from: e.from,
                    edge_to: e.to,
                    flux: -e.conductivity * (ht - hf) / e.length,
                }),
                _ => None,
            }
        })
        .collect()
}

/// Conservation check: net flux into each node (cosheaf gluing condition).
/// Returns the residual at each node (should be approx 0 for steady-state).
pub fn flux_conservation(nodes: &[HydraulicNode], fluxes: &[DarcyFlux]) -> Vec<(usize, f64)> {
    nodes
        .iter()
        .map(|n| {
            let net: f64 = fluxes
                .iter()
                .map(|f| match (f.edge_to == n.id, f.edge_from == n.id) {
                    (true, false) => f.flux,
                    (false, true) => -f.flux,
                    _ => 0.0,
                })
                .sum();
            (n.id, net)
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_darcy_transport() {
        let nodes = vec![
            HydraulicNode { id: 0, head: 100.0 },
            HydraulicNode { id: 1, head: 90.0 },
            HydraulicNode { id: 2, head: 85.0 },
        ];
        let edges = vec![
            HydraulicEdge {
                from: 0,
                to: 1,
                conductivity: 0.1,
                length: 10.0,
            },
            HydraulicEdge {
                from: 1,
                to: 2,
                conductivity: 0.1,
                length: 5.0,
            },
        ];
        let fluxes = darcy_transport(&nodes, &edges);
        assert_eq!(fluxes.len(), 2);
        // Flux from 0 to 1: -0.1 * (90 - 100) / 10 = 0.1
        assert!((fluxes[0].flux - 0.1).abs() < 1e-10);
    }

    #[test]
    fn test_flux_conservation() {
        let nodes = vec![
            HydraulicNode { id: 0, head: 100.0 },
            HydraulicNode { id: 1, head: 90.0 },
        ];
        let fluxes = vec![DarcyFlux {
            edge_from: 0,
            edge_to: 1,
            flux: 0.1,
        }];
        let conservation = flux_conservation(&nodes, &fluxes);
        // Node 0: outflow = -0.1
        // Node 1: inflow = 0.1
        assert_eq!(conservation.len(), 2);
        assert!((conservation[0].1 - (-0.1)).abs() < 1e-10);
        assert!((conservation[1].1 - 0.1).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__topological_geology__hydraulics.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__hydraulics.rs bytes=2890 sha256=e6511c0573d559bf89208e2c61a73d9268e9aabc5286d9d97986bf54af702fe3

#[derive(Debug, Clone)]
pub struct HydraulicEdge {
    pub from: usize,
    pub to: usize,
    pub conductivity: f64,
    pub length: f64,
}

#[derive(Debug, Clone)]
pub struct HydraulicNode {
    pub id: usize,
    pub head: f64,
}

#[derive(Debug, Clone)]
pub struct DarcyFlux {
    pub edge_from: usize,
    pub edge_to: usize,
    pub flux: f64,
}

pub fn darcy_transport(nodes: &[HydraulicNode], edges: &[HydraulicEdge]) -> Vec<DarcyFlux> {
    edges
        .iter()
        .filter_map(|e| {
            let h_from = nodes.iter().find(|n| n.id == e.from).map(|n| n.head);
            let h_to = nodes.iter().find(|n| n.id == e.to).map(|n| n.head);
            match (h_from, h_to) {
                (Some(hf), Some(ht)) => Some(DarcyFlux {
                    edge_from: e.from,
                    edge_to: e.to,
                    flux: -e.conductivity * (ht - hf) / e.length,
                }),
                _ => None,
            }
        })
        .collect()
}

pub fn flux_conservation(nodes: &[HydraulicNode], fluxes: &[DarcyFlux]) -> Vec<(usize, f64)> {
    nodes
        .iter()
        .map(|n| {
            let net: f64 = fluxes
                .iter()
                .map(|f| match (f.edge_to == n.id, f.edge_from == n.id) {
                    (true, false) => f.flux,
                    (false, true) => -f.flux,
                    _ => 0.0,
                })
                .sum();
            (n.id, net)
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_darcy_transport() {
        let nodes = vec![
            HydraulicNode { id: 0, head: 100.0 },
            HydraulicNode { id: 1, head: 90.0 },
            HydraulicNode { id: 2, head: 85.0 },
        ];
        let edges = vec![
            HydraulicEdge {
                from: 0,
                to: 1,
                conductivity: 0.1,
                length: 10.0,
            },
            HydraulicEdge {
                from: 1,
                to: 2,
                conductivity: 0.1,
                length: 5.0,
            },
        ];
        let fluxes = darcy_transport(&nodes, &edges);
        assert_eq!(fluxes.len(), 2);
        assert!((fluxes[0].flux - 0.1).abs() < 1e-10);
    }

    #[test]
    fn test_flux_conservation() {
        let nodes = vec![
            HydraulicNode { id: 0, head: 100.0 },
            HydraulicNode { id: 1, head: 90.0 },
        ];
        let fluxes = vec![DarcyFlux {
            edge_from: 0,
            edge_to: 1,
            flux: 0.1,
        }];
        let conservation = flux_conservation(&nodes, &fluxes);
        assert_eq!(conservation.len(), 2);
        assert!((conservation[0].1 - (-0.1)).abs() < 1e-10);
        assert!((conservation[1].1 - 0.1).abs() < 1e-10);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__hydraulics.rs
