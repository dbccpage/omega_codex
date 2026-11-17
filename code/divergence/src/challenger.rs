//! Minimal Challenger instance (stylized; assumptions A1..A8 in the report).
//!
//! Levels: 0 none, 1 erosion, 2 blow-by, 3 cold-temperature blow-by.
//! Belief exponents (A3): 0 -> 5 (1/100,000) ... 3 -> 2 (1/100).
//! Flight record (A7): STS-2 erosion (1), STS-41B (2), STS-51C blow-by at 53F (3).

use crate::{Dag, Edge, Kind, Node, Pool};

pub const K: u8 = 4;
pub const BELIEF: [i64; 4] = [5, 4, 3, 2];
pub const FLIGHTS: [u8; 3] = [1, 2, 3];

fn inst(id: &str, theta0: u8, history: &[u8], theta: u8) -> Node {
    Node {
        id: id.into(),
        kind: Kind::Institution { pool: Pool::Max, theta, theta0, history: history.to_vec() },
    }
}

/// Actors -> Thiokol engineering -> Thiokol management -> MSFC SRB project -> Level I/II.
/// Engineering works from raw evidence (empty record, theta 1); the line organisations
/// share the flight record, so theta = 4.
pub fn dag() -> Dag {
    let nodes = vec![
        Node { id: "boisjoly".into(), kind: Kind::Actor { signal: 3 } },
        Node { id: "thompson".into(), kind: Kind::Actor { signal: 3 } },
        Node { id: "engineer_c".into(), kind: Kind::Actor { signal: 0 } },
        inst("thiokol_engineering", 1, &[], 1),
        inst("thiokol_management", 1, &FLIGHTS, 4),
        inst("msfc_srb_project", 1, &FLIGHTS, 4),
        inst("level_i_ii", 1, &FLIGHTS, 4),
    ];
    let edges = vec![
        Edge::identity(0, 3, K),
        Edge::identity(1, 3, K),
        Edge::identity(2, 3, K),
        Edge::identity(3, 4, K),
        Edge::identity(4, 5, K),
        Edge::identity(5, 6, K),
    ];
    Dag { k: K, belief: BELIEF.to_vec(), evidence_pool: Pool::Max, nodes, edges }
}
