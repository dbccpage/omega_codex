//! Four retention conditions C1..C4 on a two-state packet, and a census over
//! one fixed enumeration of 1024 packets.
//!
//! Port of `code/python/src/wdp/genesis_bridges/difference_boundaries.py`
//! (omega_codex 7871113). No legacy code reused: anomalon cdbd787a9f
//! `omega_wdp/src/retention.rs` defines a general labelled retention packet
//! with a Moore quotient, which is a different object.
//!
//! Bits are `bool` here (`false` = 0, `true` = 1), so out-of-range entries,
//! which made the Python index lookup fail, cannot occur.
//!
//! Scope of the census: `u`, `r_idle`, `r_act`, `readout` range over all of
//! `{0,1}^2` (256 choices), and the relation matrix ranges over the four
//! matrices listed in [`CENSUS_RELATIONS`], not all sixteen 2x2 boolean
//! matrices. The Python docstring calls this "the entire space"; it is the
//! space of this enumeration. With all sixteen matrices the space has 4096
//! packets and the retaining count is still 16, because C4 admits only the
//! identity.

/// A two-state retention packet: write `u`, idle and active steps, readout,
/// and a relation matrix on the two states.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RetentionPacket {
    pub u: [bool; 2],
    pub r_idle: [bool; 2],
    pub r_act: [bool; 2],
    pub readout: [bool; 2],
    pub equiv: [[bool; 2]; 2],
}

/// Census counts. See [`classify_all_1024_packets`] for what each counts.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PacketCensusReport {
    pub total_packets: usize,
    pub distinction_retaining_count: usize,
    /// Retaining packets with `u(0) == O(0)` and `r_act(0) != r_act(1)`. This is
    /// the Python predicate; no symmetry is checked beyond it.
    pub symmetric_count: usize,
}

const IDENTITY: [[bool; 2]; 2] = [[true, false], [false, true]];

/// The four relation matrices the census enumerates (identity first).
pub const CENSUS_RELATIONS: [[[bool; 2]; 2]; 4] = [
    IDENTITY,
    [[true, true], [true, true]],
    [[true, true], [false, true]],
    [[true, false], [true, true]],
];

fn bit(b: bool) -> usize {
    usize::from(b)
}

/// Returns `(C1, C2, C3, C4)`:
/// C1 `u(0) != u(1)`; C2 `r_idle(u(x)) == u(x)` for both `x`;
/// C3 `O(0) != O(1)`; C4 the relation matrix is the identity.
pub fn evaluate_retention_conditions(packet: &RetentionPacket) -> (bool, bool, bool, bool) {
    let c1 = packet.u[0] != packet.u[1];
    let c2 = packet.u.iter().all(|&ux| packet.r_idle[bit(ux)] == ux);
    let c3 = packet.readout[0] != packet.readout[1];
    let c4 = packet.equiv == IDENTITY;
    (c1, c2, c3, c4)
}

/// Enumerates 256 x 4 = 1024 packets (see module docs) and counts those
/// satisfying C1..C4. Always succeeds; the Python returned `Accepted`.
pub fn classify_all_1024_packets() -> PacketCensusReport {
    let pairs: Vec<[bool; 2]> = (0..4u8).map(|m| [m & 2 != 0, m & 1 != 0]).collect();
    let mut total = 0;
    let mut retaining = 0;
    let mut symmetric = 0;
    for &u in &pairs {
        for &r_idle in &pairs {
            for &r_act in &pairs {
                for &readout in &pairs {
                    for &equiv in &CENSUS_RELATIONS {
                        total += 1;
                        let packet = RetentionPacket {
                            u,
                            r_idle,
                            r_act,
                            readout,
                            equiv,
                        };
                        let (c1, c2, c3, c4) = evaluate_retention_conditions(&packet);
                        if c1 && c2 && c3 && c4 {
                            retaining += 1;
                            if u[0] == readout[0] && r_act[0] != r_act[1] {
                                symmetric += 1;
                            }
                        }
                    }
                }
            }
        }
    }
    PacketCensusReport {
        total_packets: total,
        distinction_retaining_count: retaining,
        symmetric_count: symmetric,
    }
}
