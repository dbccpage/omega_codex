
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
