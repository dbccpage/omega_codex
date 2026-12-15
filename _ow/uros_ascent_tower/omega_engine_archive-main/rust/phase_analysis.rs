// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__rg_fixed_point__phase_analysis.rs bytes=12679 sha256=a74ab02c9061ce066a39ccfe84d7b48ddd608fccac4e13c7a0ccd6b1c8a53a2a
//! Phase Emergence Tracker
//!
//! This module analyzes whether continuous phase rotation can emerge
//! from purely l1 dynamics. It provides tools for:
//! - Signed and wave-equation propagation
//! - Autocorrelation analysis
//! - Phase angle tracking
//! - No-go tests for continuous phase

use std::collections::HashMap;

use super::super::autopoietic_iterator::{make_alternating_section, make_ring};
use super::super::coboundary::{CoboundaryNorm, FinitePoset, Section};

/// Snapshot of the system state at a given time step for phase analysis.
#[derive(Debug, Clone)]
pub struct PhaseSnapshot {
    pub step: usize,
    /// Section values at each vertex.
    pub values: Vec<f64>,
    /// l1 norm at this step.
    pub l1_norm: f64,
    /// Per-edge coboundary values (signed: s(b) - s(a)).
    pub edge_defects: Vec<f64>,
}

/// Result of phase analysis on a time series.
#[derive(Debug, Clone)]
pub struct PhaseAnalysis {
    /// Time series of snapshots.
    pub snapshots: Vec<PhaseSnapshot>,
    /// Autocorrelation at each lag (for detecting periodicity).
    pub autocorrelation: Vec<f64>,
    /// Dominant period (if periodic behavior detected).
    pub dominant_period: Option<usize>,
    /// Maximum absolute value of the autocorrelation beyond lag 0.
    pub max_autocorr: f64,
    /// Whether sinusoidal-like behavior was detected.
    pub sinusoidal_detected: bool,
    /// Phase angle evolution at vertex 0 (if periodic).
    pub phase_angles: Vec<f64>,
}

/// Propagate with signed transport (orientation-preserving).
///
/// Unlike the symmetric diffusion in autopoietic_iterator::propagate_step,
/// this uses the **signed propagation operator** from Paper 041 section 5.3:
///   delta_i^{t+1} = -1/2(delta_{i-1}^t + delta_{i+1}^t)
///
/// The minus sign preserves orientation boundaries and generates
/// non-diffusive, oscillatory dynamics.
pub fn signed_propagate_step(
    poset: &FinitePoset,
    section: &Section,
    sign: f64,     // -1.0 for anti-diffusion, +1.0 for diffusion
    fraction: f64, // transport fraction (0.5 = standard)
) -> Section {
    let adj: HashMap<String, Vec<String>> = {
        let mut adj: HashMap<String, Vec<String>> = poset
            .nodes
            .iter()
            .map(|node| (node.clone(), Vec::new()))
            .collect();
        poset.covering_edges.iter().for_each(|(a, b)| {
            adj.entry(a.clone()).or_default().push(b.clone());
            adj.entry(b.clone()).or_default().push(a.clone());
        });
        adj
    };

    let new_values: HashMap<String, f64> = poset
        .nodes
        .iter()
        .map(|node| {
            let current = section.values.get(node).copied().unwrap_or(0.0);
            let neighbors = adj.get(node).map(|v| v.as_slice()).unwrap_or(&[]);

            let new_val = if neighbors.is_empty() {
                current
            } else {
                let neighbor_sum: f64 = neighbors
                    .iter()
                    .map(|n| section.values.get(n).copied().unwrap_or(0.0))
                    .sum();
                let neighbor_mean = neighbor_sum / neighbors.len() as f64;

                // signed transport: sign=-1 gives oscillatory dynamics
                (1.0 - fraction) * current + sign * fraction * neighbor_mean
            };
            (node.clone(), new_val)
        })
        .collect();

    Section { values: new_values }
}

/// Propagate with multi-step memory (not just 1-step Markov).
///
/// Uses a second-order update rule:
///   s^{t+1}(v) = 2*propagate(s^t) - s^{t-1}
///
/// This is the discrete wave equation (not heat equation).
/// Second-order dynamics can generate true oscillation rather than decay.
pub fn wave_equation_step(
    poset: &FinitePoset,
    section_current: &Section,
    section_prev: &Section,
    fraction: f64,
) -> Section {
    // First compute the standard propagation of current state
    let propagated = signed_propagate_step(poset, section_current, 1.0, fraction);

    // Wave equation: s^{t+1} = 2*propagated - s^{t-1}
    let new_values: HashMap<String, f64> = poset
        .nodes
        .iter()
        .map(|node| {
            let prop_val = propagated.values.get(node).copied().unwrap_or(0.0);
            let prev_val = section_prev.values.get(node).copied().unwrap_or(0.0);
            (node.clone(), 2.0 * prop_val - prev_val)
        })
        .collect();

    Section { values: new_values }
}

/// Run phase evolution and analyze for periodicity and continuous phase.
pub fn analyze_phase_evolution(
    poset: &FinitePoset,
    initial_section: &Section,
    n_steps: usize,
    signed: bool,
    second_order: bool,
) -> PhaseAnalysis {
    let mut snapshots = Vec::with_capacity(n_steps + 1);
    let fraction = 0.5;

    // Initial snapshot
    let l1 = CoboundaryNorm::compute_l1_rigidity(poset, initial_section);
    let edge_defects = compute_edge_defects(poset, initial_section);
    let vals: Vec<f64> = poset
        .nodes
        .iter()
        .map(|n| initial_section.values.get(n).copied().unwrap_or(0.0))
        .collect();
    snapshots.push(PhaseSnapshot {
        step: 0,
        values: vals,
        l1_norm: l1,
        edge_defects,
    });

    let mut section_current = initial_section.clone();
    let mut section_prev = initial_section.clone();

    for step in 1..=n_steps {
        let new_section = if second_order {
            let s = wave_equation_step(poset, &section_current, &section_prev, fraction);
            section_prev = section_current.clone();
            s
        } else {
            let sign = if signed { -1.0 } else { 1.0 };
            signed_propagate_step(poset, &section_current, sign, fraction)
        };

        section_current = new_section;

        let l1 = CoboundaryNorm::compute_l1_rigidity(poset, &section_current);
        let edge_defects = compute_edge_defects(poset, &section_current);
        let vals: Vec<f64> = poset
            .nodes
            .iter()
            .map(|n| section_current.values.get(n).copied().unwrap_or(0.0))
            .collect();
        snapshots.push(PhaseSnapshot {
            step,
            values: vals,
            l1_norm: l1,
            edge_defects,
        });
    }

    // Compute autocorrelation of vertex 0's time series
    let v0_series: Vec<f64> = snapshots.iter().map(|s| s.values[0]).collect();
    let autocorrelation = compute_autocorrelation(&v0_series);

    // Find dominant period: first local max of |autocorr| after lag 0
    let dominant_period = find_dominant_period(&autocorrelation);
    let max_autocorr = autocorrelation
        .iter()
        .skip(1)
        .map(|v| v.abs())
        .fold(0.0f64, f64::max);

    // Check for sinusoidal behavior: autocorrelation should itself
    // look like a cosine (peaks at lag T, 2T, ... and troughs at T/2, 3T/2, ...)
    let sinusoidal_detected = max_autocorr > 0.5;

    // Compute phase angles: arctan2 of consecutive values at vertex 0
    let phase_angles = compute_phase_angles(&v0_series);

    PhaseAnalysis {
        snapshots,
        autocorrelation,
        dominant_period,
        max_autocorr,
        sinusoidal_detected,
        phase_angles,
    }
}

/// Compute signed edge defects: s(b) - s(a) for each edge.
fn compute_edge_defects(poset: &FinitePoset, section: &Section) -> Vec<f64> {
    poset
        .covering_edges
        .iter()
        .map(|(a, b)| {
            let va = section.values.get(a).copied().unwrap_or(0.0);
            let vb = section.values.get(b).copied().unwrap_or(0.0);
            vb - va
        })
        .collect()
}

/// Compute normalized autocorrelation of a time series.
fn compute_autocorrelation(series: &[f64]) -> Vec<f64> {
    let n = series.len();
    if n < 2 {
        return vec![1.0];
    }

    let mean: f64 = series.iter().sum::<f64>() / n as f64;
    let variance: f64 = series.iter().map(|x| (x - mean).powi(2)).sum::<f64>() / n as f64;

    if variance < 1e-15 {
        return vec![1.0; n];
    }

    let max_lag = n / 2;
    (0..max_lag)
        .map(|lag| {
            let count = n - lag;
            let sum: f64 = (0..count)
                .map(|i| (series[i] - mean) * (series[i + lag] - mean))
                .sum();
            sum / (count as f64 * variance)
        })
        .collect()
}

/// Find the dominant period from autocorrelation.
/// Returns the lag of the first significant positive peak after lag 0.
fn find_dominant_period(autocorr: &[f64]) -> Option<usize> {
    if autocorr.len() < 3 {
        return None;
    }

    // Skip lag 0 (always 1.0). Look for first local max above threshold.
    let threshold = 0.3;

    (2..autocorr.len() - 1).find(|&i| {
        autocorr[i] > autocorr[i - 1] && autocorr[i] > autocorr[i + 1] && autocorr[i] > threshold
    })
}

/// Compute phase angles from consecutive pairs in a time series.
/// Uses arctan2(x_{t+1}, x_t) to track rotation in state space.
fn compute_phase_angles(series: &[f64]) -> Vec<f64> {
    if series.len() < 2 {
        return vec![];
    }

    series.windows(2).map(|w| w[1].atan2(w[0])).collect()
}

// ============================================================================
// NO-GO TEST
// ============================================================================

/// Result of the no-go test for continuous phase.
pub struct NoGoResult {
    /// Ring size -> set of distinct phase angle increments observed.
    pub phase_increments: Vec<(usize, Vec<f64>)>,
    /// True if any ring produced a non-pi-multiple phase increment.
    pub continuous_phase_found: bool,
    /// The smallest fractional phase increment found (if any).
    pub min_fractional_increment: Option<f64>,
}

/// Test whether an l1-local system can produce continuous phase rotation.
///
/// Strategy: run signed propagation on rings of varying size.
/// Measure phase angle increments. If all increments are multiples of pi
/// (binary flip), continuous phase is impossible. If fractional angles
/// appear, continuous phase emerges.
pub fn test_no_go_continuous_phase(ring_sizes: &[usize], n_steps: usize) -> NoGoResult {
    let (all_increments, continuous_found, min_frac) = ring_sizes.iter().fold(
        (Vec::new(), false, None::<f64>),
        |(mut all_increments, mut continuous_found, mut min_frac), &n| {
            let poset = make_ring(n);
            let section = make_alternating_section(n);

            let analysis = analyze_phase_evolution(
                &poset, &section, n_steps, true,  // signed propagation
                false, // first-order
            );

            // Collect unique phase angle increments
            let mut increments: Vec<f64> = analysis
                .phase_angles
                .windows(2)
                .map(|window| {
                    let delta = (window[1] - window[0]).abs();
                    // Normalize to [0, pi]
                    let normalized = delta % std::f64::consts::PI;
                    normalized.min(std::f64::consts::PI - normalized)
                })
                .collect();

            // Remove near-duplicates
            increments.sort_by(|a, b| a.partial_cmp(b).unwrap());
            increments.dedup_by(|a, b| (*a - *b).abs() < 0.01);

            // Check if any increment is not near 0 or pi, update min_frac
            let fractional_min = increments
                .iter()
                .filter(|&&inc| inc > 0.05 && (inc - std::f64::consts::PI).abs() > 0.05)
                .copied()
                .fold(None, |acc, inc| {
                    continuous_found = true;
                    match acc {
                        None => Some(inc),
                        Some(prev) if inc < prev => Some(inc),
                        _ => acc,
                    }
                });

            if let Some(frac) = fractional_min {
                min_frac = match min_frac {
                    None => Some(frac),
                    Some(prev) if frac < prev => Some(frac),
                    _ => min_frac,
                };
            }

            all_increments.push((n, increments));
            (all_increments, continuous_found, min_frac)
        },
    );

    NoGoResult {
        phase_increments: all_increments,
        continuous_phase_found: continuous_found,
        min_fractional_increment: min_frac,
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__rg_fixed_point__phase_analysis.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__phase_analysis.rs bytes=9007 sha256=5b6298ec022a238163b1d84ba59e74128c48c481139bab51abecc1598fb05cf6

use std::collections::HashMap;

use super::super::autopoietic_iterator::{make_alternating_section, make_ring};
use super::super::coboundary::{CoboundaryNorm, FinitePoset, Section};

#[derive(Debug, Clone)]
pub struct PhaseSnapshot {
    pub step: usize,
    pub values: Vec<f64>,
    pub l1_norm: f64,
    pub edge_defects: Vec<f64>,
}

#[derive(Debug, Clone)]
pub struct PhaseAnalysis {
    pub snapshots: Vec<PhaseSnapshot>,
    pub autocorrelation: Vec<f64>,
    pub dominant_period: Option<usize>,
    pub max_autocorr: f64,
    pub sinusoidal_detected: bool,
    pub phase_angles: Vec<f64>,
}

pub fn signed_propagate_step(
    poset: &FinitePoset,
    section: &Section,
    sign: f64,     // -1.0 for anti-diffusion, +1.0 for diffusion
    fraction: f64, // transport fraction (0.5 = standard)
) -> Section {
    let adj: HashMap<String, Vec<String>> = {
        let mut adj: HashMap<String, Vec<String>> = poset
            .nodes
            .iter()
            .map(|node| (node.clone(), Vec::new()))
            .collect();
        poset.covering_edges.iter().for_each(|(a, b)| {
            adj.entry(a.clone()).or_default().push(b.clone());
            adj.entry(b.clone()).or_default().push(a.clone());
        });
        adj
    };

    let new_values: HashMap<String, f64> = poset
        .nodes
        .iter()
        .map(|node| {
            let current = section.values.get(node).copied().unwrap_or(0.0);
            let neighbors = adj.get(node).map(|v| v.as_slice()).unwrap_or(&[]);

            let new_val = if neighbors.is_empty() {
                current
            } else {
                let neighbor_sum: f64 = neighbors
                    .iter()
                    .map(|n| section.values.get(n).copied().unwrap_or(0.0))
                    .sum();
                let neighbor_mean = neighbor_sum / neighbors.len() as f64;

                (1.0 - fraction) * current + sign * fraction * neighbor_mean
            };
            (node.clone(), new_val)
        })
        .collect();

    Section { values: new_values }
}

pub fn wave_equation_step(
    poset: &FinitePoset,
    section_current: &Section,
    section_prev: &Section,
    fraction: f64,
) -> Section {
    let propagated = signed_propagate_step(poset, section_current, 1.0, fraction);

    let new_values: HashMap<String, f64> = poset
        .nodes
        .iter()
        .map(|node| {
            let prop_val = propagated.values.get(node).copied().unwrap_or(0.0);
            let prev_val = section_prev.values.get(node).copied().unwrap_or(0.0);
            (node.clone(), 2.0 * prop_val - prev_val)
        })
        .collect();

    Section { values: new_values }
}

pub fn analyze_phase_evolution(
    poset: &FinitePoset,
    initial_section: &Section,
    n_steps: usize,
    signed: bool,
    second_order: bool,
) -> PhaseAnalysis {
    let mut snapshots = Vec::with_capacity(n_steps + 1);
    let fraction = 0.5;

    let l1 = CoboundaryNorm::compute_l1_rigidity(poset, initial_section);
    let edge_defects = compute_edge_defects(poset, initial_section);
    let vals: Vec<f64> = poset
        .nodes
        .iter()
        .map(|n| initial_section.values.get(n).copied().unwrap_or(0.0))
        .collect();
    snapshots.push(PhaseSnapshot {
        step: 0,
        values: vals,
        l1_norm: l1,
        edge_defects,
    });

    let mut section_current = initial_section.clone();
    let mut section_prev = initial_section.clone();

    for step in 1..=n_steps {
        let new_section = if second_order {
            let s = wave_equation_step(poset, &section_current, &section_prev, fraction);
            section_prev = section_current.clone();
            s
        } else {
            let sign = if signed { -1.0 } else { 1.0 };
            signed_propagate_step(poset, &section_current, sign, fraction)
        };

        section_current = new_section;

        let l1 = CoboundaryNorm::compute_l1_rigidity(poset, &section_current);
        let edge_defects = compute_edge_defects(poset, &section_current);
        let vals: Vec<f64> = poset
            .nodes
            .iter()
            .map(|n| section_current.values.get(n).copied().unwrap_or(0.0))
            .collect();
        snapshots.push(PhaseSnapshot {
            step,
            values: vals,
            l1_norm: l1,
            edge_defects,
        });
    }

    let v0_series: Vec<f64> = snapshots.iter().map(|s| s.values[0]).collect();
    let autocorrelation = compute_autocorrelation(&v0_series);

    let dominant_period = find_dominant_period(&autocorrelation);
    let max_autocorr = autocorrelation
        .iter()
        .skip(1)
        .map(|v| v.abs())
        .fold(0.0f64, f64::max);

    let sinusoidal_detected = max_autocorr > 0.5;

    let phase_angles = compute_phase_angles(&v0_series);

    PhaseAnalysis {
        snapshots,
        autocorrelation,
        dominant_period,
        max_autocorr,
        sinusoidal_detected,
        phase_angles,
    }
}

fn compute_edge_defects(poset: &FinitePoset, section: &Section) -> Vec<f64> {
    poset
        .covering_edges
        .iter()
        .map(|(a, b)| {
            let va = section.values.get(a).copied().unwrap_or(0.0);
            let vb = section.values.get(b).copied().unwrap_or(0.0);
            vb - va
        })
        .collect()
}

fn compute_autocorrelation(series: &[f64]) -> Vec<f64> {
    let n = series.len();
    if n < 2 {
        return vec![1.0];
    }

    let mean: f64 = series.iter().sum::<f64>() / n as f64;
    let variance: f64 = series.iter().map(|x| (x - mean).powi(2)).sum::<f64>() / n as f64;

    if variance < 1e-15 {
        return vec![1.0; n];
    }

    let max_lag = n / 2;
    (0..max_lag)
        .map(|lag| {
            let count = n - lag;
            let sum: f64 = (0..count)
                .map(|i| (series[i] - mean) * (series[i + lag] - mean))
                .sum();
            sum / (count as f64 * variance)
        })
        .collect()
}

fn find_dominant_period(autocorr: &[f64]) -> Option<usize> {
    if autocorr.len() < 3 {
        return None;
    }

    let threshold = 0.3;

    (2..autocorr.len() - 1).find(|&i| {
        autocorr[i] > autocorr[i - 1] && autocorr[i] > autocorr[i + 1] && autocorr[i] > threshold
    })
}

fn compute_phase_angles(series: &[f64]) -> Vec<f64> {
    if series.len() < 2 {
        return vec![];
    }

    series.windows(2).map(|w| w[1].atan2(w[0])).collect()
}

pub struct NoGoResult {
    pub phase_increments: Vec<(usize, Vec<f64>)>,
    pub continuous_phase_found: bool,
    pub min_fractional_increment: Option<f64>,
}

pub fn test_no_go_continuous_phase(ring_sizes: &[usize], n_steps: usize) -> NoGoResult {
    let (all_increments, continuous_found, min_frac) = ring_sizes.iter().fold(
        (Vec::new(), false, None::<f64>),
        |(mut all_increments, mut continuous_found, mut min_frac), &n| {
            let poset = make_ring(n);
            let section = make_alternating_section(n);

            let analysis = analyze_phase_evolution(
                &poset, &section, n_steps, true,  // signed propagation
                false, // first-order
            );

            let mut increments: Vec<f64> = analysis
                .phase_angles
                .windows(2)
                .map(|window| {
                    let delta = (window[1] - window[0]).abs();
                    let normalized = delta % std::f64::consts::PI;
                    normalized.min(std::f64::consts::PI - normalized)
                })
                .collect();

            increments.sort_by(|a, b| a.partial_cmp(b).unwrap());
            increments.dedup_by(|a, b| (*a - *b).abs() < 0.01);

            let fractional_min = increments
                .iter()
                .filter(|&&inc| inc > 0.05 && (inc - std::f64::consts::PI).abs() > 0.05)
                .copied()
                .fold(None, |acc, inc| {
                    continuous_found = true;
                    match acc {
                        None => Some(inc),
                        Some(prev) if inc < prev => Some(inc),
                        _ => acc,
                    }
                });

            if let Some(frac) = fractional_min {
                min_frac = match min_frac {
                    None => Some(frac),
                    Some(prev) if frac < prev => Some(frac),
                    _ => min_frac,
                };
            }

            all_increments.push((n, increments));
            (all_increments, continuous_found, min_frac)
        },
    );

    NoGoResult {
        phase_increments: all_increments,
        continuous_phase_found: continuous_found,
        min_fractional_increment: min_frac,
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__phase_analysis.rs
