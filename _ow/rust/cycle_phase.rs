//! Canonical cycle-based phase extraction.
//!
//! Provides rigorous complex phases for edges based on their alignment
//! with graph cycle generators. No heuristics.

use std::f64::consts::PI;

/// Calculates canonical phase for a directed edge relative to a set of cycles.
///
/// - Aligned with cycle: 0.0
/// - Anti-aligned with cycle: PI (i.e. sign flip, e^{i PI} = -1)
/// - Not in any cycle, or net zero: 0.0
///
/// If an edge participates in multiple cycles, we take the average alignment
/// and map it to a phase [0, PI].
pub fn canonical_edge_phase(u: usize, v: usize, cycles: &[Vec<usize>]) -> f64 {
    if cycles.is_empty() {
        return 0.0;
    }

    let mut net_alignment = 0.0;

    for cycle in cycles {
        if cycle.len() < 2 {
            continue;
        }
        for i in 0..cycle.len() {
            let cu = cycle[i];
            let cv = cycle[(i + 1) % cycle.len()];

            if u == cu && v == cv {
                net_alignment += 1.0;
            } else if u == cv && v == cu {
                net_alignment -= 1.0;
            }
        }
    }

    if net_alignment < -1e-12 {
        PI
    } else {
        0.0 // Aligned or neutral is phase 0
    }
}
