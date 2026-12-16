// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__meron_cluster_operations.rs bytes=4400 sha256=a0bf20539ea2be1bb958500ab0b25c4ac5a2973775885244796def0f782e1b36
//! --- yaml
//! title: meron_cluster_operations
//! file_name: meron_cluster_operations.rs
//! file_location: ~/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l097/
//! status: Diamond
//! invariance_level: Tier 9
//! logic_system: Swendsen-Wang / Meron-Cluster Alg
//! substrate: Rust
//! version: 1
//! ---

use crate::ascent::engine::reasoning::proof_state::{MathObject, MathObjectKind, ProofState};

/// L097: Meron-Cluster Core Pipeline Operations
///
/// Implements the basic missing gaps identified by Begemot for the Meron-Cluster
/// algorithm mapping, correctly wired into the Engine Pipeline and ProofState ontology,
/// eliminating legacy procedural type coatings.

/// Invert occupation logic (morphism Flip) via topological MathObject updates.
pub fn invert_occupation(obj: &mut MathObject, cluster_sites: &[usize]) {
    if let Some(occ) = obj.data.get("occupation") {
        let mut occ_bytes = occ.clone().into_bytes();
        {
            let mut __iter = (cluster_sites).into_iter();
            loop {
                match __iter.next() {
                    Some(&site) => {
                        if site < occ_bytes.len() {
                            // Flip '0' (48) to '1' (49) and vice-versa
                            occ_bytes[site] = if occ_bytes[site] == b'0' { b'1' } else { b'0' };
                        }
                    }
                    None => break,
                }
            }
        }
        obj.data.insert(
            "occupation".to_string(),
            String::from_utf8(occ_bytes).unwrap_or_default(),
        );
    }
}

/// Sign update logic based on cluster parity mapped into the MathObject domain.
pub fn update_sign(obj: &mut MathObject, cluster_sites: &[usize]) {
    // A sign is tracked as either "1" or "-1" in metadata
    if cluster_sites.len() % 2 != 0 {
        let current_sign = obj.data.get("sign").map(|s| s.as_str()).unwrap_or("1");
        let new_sign = if current_sign == "1" { "-1" } else { "1" };
        obj.data.insert("sign".to_string(), new_sign.to_string());
    }
}

/// Flip operation for clusters executing on the ProofState ontology.
pub fn flip_cluster(state: &mut ProofState, lattice_label: &str, cluster_label: &str) {
    // 1. Locate the cluster object to get its sites
    let cluster_sites = state
        .objects
        .iter()
        .find(|o| o.kind == MathObjectKind::Cluster && o.label == cluster_label)
        .and_then(|o| o.data.get("sites"))
        .map(|s| {
            s.split(',')
                .filter_map(|n| n.trim().parse::<usize>().ok())
                .collect::<Vec<usize>>()
        })
        .unwrap_or_default();

    if cluster_sites.is_empty() {
        return;
    }

    // 2. Perform flip on the target lattice object
    if let Some(lattice) = state
        .objects
        .iter_mut()
        .find(|o| o.kind == MathObjectKind::Lattice && o.label == lattice_label)
    {
        invert_occupation(lattice, &cluster_sites);
        update_sign(lattice, &cluster_sites);
    }
}

/// Meron cancellation adjunction (left partner invariant) embedded via State Space reflection.
pub fn meron_partner(lattice_obj: &mut MathObject) {
    if let Some(occ) = lattice_obj.data.get("occupation") {
        let mut occ_bytes = occ.clone().into_bytes();
        {
            let mut __iter = (0..occ_bytes.len()).into_iter();
            loop {
                match __iter.next() {
                    Some(site) => {
                        occ_bytes[site] = if occ_bytes[site] == b'0' { b'1' } else { b'0' };
                    }
                    None => break,
                }
            }
        }
        lattice_obj.data.insert(
            "occupation".to_string(),
            String::from_utf8(occ_bytes).unwrap_or_default(),
        );
    }
}

/// Sector projection sum mapping into the zero-meron subspace.
pub fn execute_zero_meron_sector(state: &ProofState) -> f64 {
    // Sum all objects constrained correctly to the zero-meron sector
    state
        .objects
        .iter()
        .filter(|o| o.kind == MathObjectKind::Lattice)
        .filter(|o| o.data.get("meron_count").map(|c| c.as_str()) == Some("0"))
        .filter_map(|o| o.data.get("weight").and_then(|w| w.parse::<f64>().ok()))
        .sum()
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097__meron_cluster_operations.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__meron_cluster_operations.rs bytes=3086 sha256=460ff39089a672e68d7c0ce4896a88ad1b87fd051dcbd0bb1b6f36a2e903f214

use crate::ascent::engine::reasoning::proof_state::{MathObject, MathObjectKind, ProofState};

pub fn invert_occupation(obj: &mut MathObject, cluster_sites: &[usize]) {
    if let Some(occ) = obj.data.get("occupation") {
        let mut occ_bytes = occ.clone().into_bytes();
        {
            let mut __iter = (cluster_sites).into_iter();
            loop {
                match __iter.next() {
                    Some(&site) => {
                        if site < occ_bytes.len() {
                            occ_bytes[site] = if occ_bytes[site] == b'0' { b'1' } else { b'0' };
                        }
                    }
                    None => break,
                }
            }
        }
        obj.data.insert(
            "occupation".to_string(),
            String::from_utf8(occ_bytes).unwrap_or_default(),
        );
    }
}

pub fn update_sign(obj: &mut MathObject, cluster_sites: &[usize]) {
    if cluster_sites.len() % 2 != 0 {
        let current_sign = obj.data.get("sign").map(|s| s.as_str()).unwrap_or("1");
        let new_sign = if current_sign == "1" { "-1" } else { "1" };
        obj.data.insert("sign".to_string(), new_sign.to_string());
    }
}

pub fn flip_cluster(state: &mut ProofState, lattice_label: &str, cluster_label: &str) {
    let cluster_sites = state
        .objects
        .iter()
        .find(|o| o.kind == MathObjectKind::Cluster && o.label == cluster_label)
        .and_then(|o| o.data.get("sites"))
        .map(|s| {
            s.split(',')
                .filter_map(|n| n.trim().parse::<usize>().ok())
                .collect::<Vec<usize>>()
        })
        .unwrap_or_default();

    if cluster_sites.is_empty() {
        return;
    }

    if let Some(lattice) = state
        .objects
        .iter_mut()
        .find(|o| o.kind == MathObjectKind::Lattice && o.label == lattice_label)
    {
        invert_occupation(lattice, &cluster_sites);
        update_sign(lattice, &cluster_sites);
    }
}

pub fn meron_partner(lattice_obj: &mut MathObject) {
    if let Some(occ) = lattice_obj.data.get("occupation") {
        let mut occ_bytes = occ.clone().into_bytes();
        {
            let mut __iter = (0..occ_bytes.len()).into_iter();
            loop {
                match __iter.next() {
                    Some(site) => {
                        occ_bytes[site] = if occ_bytes[site] == b'0' { b'1' } else { b'0' };
                    }
                    None => break,
                }
            }
        }
        lattice_obj.data.insert(
            "occupation".to_string(),
            String::from_utf8(occ_bytes).unwrap_or_default(),
        );
    }
}

pub fn execute_zero_meron_sector(state: &ProofState) -> f64 {
    state
        .objects
        .iter()
        .filter(|o| o.kind == MathObjectKind::Lattice)
        .filter(|o| o.data.get("meron_count").map(|c| c.as_str()) == Some("0"))
        .filter_map(|o| o.data.get("weight").and_then(|w| w.parse::<f64>().ok()))
        .sum()
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__meron_cluster_operations.rs
