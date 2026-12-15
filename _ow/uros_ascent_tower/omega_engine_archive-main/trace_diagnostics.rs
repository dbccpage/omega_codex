use crate::obstruction_engine::pipeline::omega_engine_autopoietic_pipeline::CompositionTrace;
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

// ═══════════════════════════════════════════════════════════════════
// Phase Space
// ═══════════════════════════════════════════════════════════════════

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TracePhasePoint {
    pub step: usize,
    pub operator_id: String,
    pub phi: f64,
    pub delta_phi: f64,
    pub is_descent: bool,
    pub used_lift: bool,
    pub admissible: bool,
}

pub fn build_phase_trajectory(trace: &CompositionTrace) -> Vec<TracePhasePoint> {
    trace
        .steps
        .iter()
        .enumerate()
        .map(|(i, s)| TracePhasePoint {
            step: i,
            operator_id: s.operator_id.to_string(),
            phi: s.phi_after,
            delta_phi: s.phi_after - s.phi_before,
            is_descent: s.phi_after < s.phi_before,
            used_lift: s.used_lift,
            admissible: s.admissible,
        })
        .collect()
}

pub fn phase_descent_ratio(points: &[TracePhasePoint]) -> f64 {
    if points.is_empty() {
        return 0.0;
    }

    let descent = points.iter().filter(|p| p.is_descent).count();
    descent as f64 / points.len() as f64
}

pub fn phase_avg_delta_phi(points: &[TracePhasePoint]) -> f64 {
    if points.is_empty() {
        return 0.0;
    }

    points.iter().map(|p| p.delta_phi).sum::<f64>() / points.len() as f64
}

pub fn phase_longest_stagnation(points: &[TracePhasePoint]) -> usize {
    let mut max_run = 0;
    let mut current = 0;

    for p in points {
        if !p.is_descent {
            current += 1;
            max_run = max_run.max(current);
        } else {
            current = 0;
        }
    }

    max_run
}

pub fn phase_stagnation_segments(points: &[TracePhasePoint]) -> usize {
    let mut count = 0;
    let mut in_stagnation = false;

    for p in points {
        if !p.is_descent {
            if !in_stagnation {
                count += 1;
                in_stagnation = true;
            }
        } else {
            in_stagnation = false;
        }
    }

    count
}

// ═══════════════════════════════════════════════════════════════════
// Cycles & Attractors
// ═══════════════════════════════════════════════════════════════════

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CycleSignature {
    pub start_index: usize,
    pub length: usize,
    pub phi_pattern: Vec<f64>,
    pub operator_sequence: Vec<String>,
}

pub fn detect_cycles(points: &[TracePhasePoint], window: usize) -> Vec<CycleSignature> {
    let mut cycles = Vec::new();

    if points.len() < window * 2 {
        return cycles;
    }

    for start in 0..=(points.len() - 2 * window) {
        let first = &points[start..start + window];
        let second = &points[start + window..start + 2 * window];

        let is_cycle = first
            .iter()
            .zip(second.iter())
            .all(|(a, b)| (a.phi - b.phi).abs() < 1e-9);

        if is_cycle {
            cycles.push(CycleSignature {
                start_index: start,
                length: window,
                phi_pattern: first.iter().map(|p| p.phi).collect(),
                operator_sequence: first.iter().map(|p| p.operator_id.clone()).collect(),
            });
        }
    }

    cycles
}

pub fn detect_attractor(points: &[TracePhasePoint], tolerance: f64) -> Option<f64> {
    if points.is_empty() {
        return None;
    }

    let last_phi = points.last().unwrap().phi;

    let stable = points
        .iter()
        .rev()
        .take(5)
        .all(|p| (p.phi - last_phi).abs() < tolerance);

    if stable {
        Some(last_phi)
    } else {
        None
    }
}

pub fn is_stagnation_attractor(points: &[TracePhasePoint]) -> bool {
    let last = match points.last() {
        Some(p) => p.phi,
        None => return false,
    };

    points.iter().rev().take(5).all(|p| p.phi >= last)
}

// ═══════════════════════════════════════════════════════════════════
// Operator Effectiveness
// ═══════════════════════════════════════════════════════════════════

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct OperatorStats {
    pub uses: usize,
    pub descent_count: usize,
    pub stagnation_count: usize,
    pub avg_delta_phi: f64,
}

impl OperatorStats {
    pub fn descent_ratio(&self) -> f64 {
        if self.uses == 0 {
            return 0.0;
        }
        self.descent_count as f64 / self.uses as f64
    }

    pub fn stability(&self) -> f64 {
        -self.avg_delta_phi
    }
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct OperatorEffectiveness {
    pub stats: HashMap<String, OperatorStats>,
}

impl OperatorEffectiveness {
    pub fn usage_entropy(&self) -> f64 {
        let total: usize = self.stats.values().map(|s| s.uses).sum();
        if total == 0 {
            return 0.0;
        }

        self.stats
            .values()
            .map(|s| {
                let p = s.uses as f64 / total as f64;
                -p * p.log2()
            })
            .sum()
    }
}

pub fn build_operator_effectiveness(trace: &CompositionTrace) -> OperatorEffectiveness {
    let mut map: HashMap<String, OperatorStats> = HashMap::new();

    for step in &trace.steps {
        let op_key = step.operator_id.to_string();
        let entry = map.entry(op_key).or_default();

        entry.uses += 1;

        let delta = step.phi_after - step.phi_before;

        if delta < 0.0 {
            entry.descent_count += 1;
        } else {
            entry.stagnation_count += 1;
        }

        let n = entry.uses as f64;
        entry.avg_delta_phi += (delta - entry.avg_delta_phi) / n;
    }

    OperatorEffectiveness { stats: map }
}

// ═══════════════════════════════════════════════════════════════════
// Operator Interaction Graph
// ═══════════════════════════════════════════════════════════════════

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct OperatorTransition {
    pub from: String,
    pub to: String,

    pub count: usize,

    pub descent_count: usize,
    pub stagnation_count: usize,

    pub avg_delta_phi: f64,
}

impl OperatorTransition {
    pub fn transition_descent_ratio(&self) -> f64 {
        if self.count == 0 {
            return 0.0;
        }
        self.descent_count as f64 / self.count as f64
    }

    pub fn transition_strength(&self) -> f64 {
        -self.avg_delta_phi
    }
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct OperatorInteractionGraph {
    pub edges: HashMap<String, OperatorTransition>,
}

pub fn build_operator_interaction_graph(trace: &CompositionTrace) -> OperatorInteractionGraph {
    let mut graph = HashMap::new();

    for window in trace.steps.windows(2) {
        let a = &window[0];
        let b = &window[1];

        let from_str = a.operator_id.to_string();
        let to_str = b.operator_id.to_string();

        let key = format!("{}_to_{}", from_str, to_str);

        let entry = graph.entry(key).or_insert(OperatorTransition {
            from: from_str,
            to: to_str,
            count: 0,
            descent_count: 0,
            stagnation_count: 0,
            avg_delta_phi: 0.0,
        });

        entry.count += 1;

        let delta = b.phi_after - b.phi_before;

        if delta < 0.0 {
            entry.descent_count += 1;
        } else {
            entry.stagnation_count += 1;
        }

        let n = entry.count as f64;
        entry.avg_delta_phi += (delta - entry.avg_delta_phi) / n;
    }

    OperatorInteractionGraph { edges: graph }
}

// ═══════════════════════════════════════════════════════════════════
// Operator Role Inference
// ═══════════════════════════════════════════════════════════════════

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum OperatorRole {
    Initiator,  // starts descent
    Refiner,    // improves already-descending states
    Stabilizer, // keeps system from diverging
    Oscillator, // participates in cycles
    Trap,       // leads to stagnation
    Unlocker,   // enables other operators to descend
    Unknown,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct OperatorRoles {
    pub roles: HashMap<String, OperatorRole>,
}

pub fn operators_in_cycles(cycles: &[CycleSignature]) -> HashSet<String> {
    let mut set = HashSet::new();

    for cycle in cycles {
        for op in &cycle.operator_sequence {
            set.insert(op.clone());
        }
    }

    set
}

pub fn is_unlocker(
    op: &str,
    _stats: &OperatorStats,
    graph: &OperatorInteractionGraph,
    all_stats: &HashMap<String, OperatorStats>,
) -> bool {
    let prefix = format!("{}_to_", op);
    for (key, edge) in &graph.edges {
        if key.starts_with(&prefix) {
            let to = &key[prefix.len()..];
            let to_stats = match all_stats.get(to) {
                Some(s) => s,
                None => continue,
            };

            let to_ratio = to_stats.descent_ratio();
            let edge_ratio = edge.transition_descent_ratio();

            if edge_ratio > 0.7 && to_ratio < 0.3 {
                return true;
            }
        }
    }
    false
}

pub fn infer_operator_roles(
    stats_map: &HashMap<String, OperatorStats>,
    graph: &OperatorInteractionGraph,
    cycles: &[CycleSignature],
) -> OperatorRoles {
    let mut roles = HashMap::new();

    let cycle_ops = operators_in_cycles(cycles);

    for (op, stats) in stats_map {
        let ratio = stats.descent_ratio();

        let role = if cycle_ops.contains(op) {
            OperatorRole::Oscillator
        } else if ratio > 0.8 && stats.uses > 5 {
            OperatorRole::Refiner
        } else if ratio > 0.5 && stats.uses <= 5 {
            OperatorRole::Initiator
        } else if ratio < 0.2 && stats.stagnation_count > stats.descent_count {
            OperatorRole::Trap
        } else if is_unlocker(op, stats, graph, stats_map) {
            OperatorRole::Unlocker
        } else if ratio > 0.4 && ratio < 0.6 {
            OperatorRole::Stabilizer
        } else {
            OperatorRole::Unknown
        };

        roles.insert(op.clone(), role);
    }

    OperatorRoles { roles }
}

// ═══════════════════════════════════════════════════════════════════
// Diagnostics
// ═══════════════════════════════════════════════════════════════════

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TraceDiagnostics {
    // Pure measurements
    pub steps: usize,
    pub coercion_events: usize,
    pub lift_usage: usize,

    // Behavior patterns (not truth)
    pub stagnation_segments: usize,
    pub descent_events: usize,

    // Raw terminal signal (NOT interpreted)
    pub final_phi_observed: f64,

    // Phase Space Observables
    pub phase_points: Vec<TracePhasePoint>,
    pub descent_ratio: f64,
    pub avg_delta_phi: f64,
    pub longest_stagnation: usize,

    // Cycles and Attractors
    pub cycles: Vec<CycleSignature>,
    pub attractor_phi: Option<f64>,
    pub stagnation_attractor: bool,

    // Operator Observables
    pub operator_effectiveness: OperatorEffectiveness,
    pub interaction_graph: OperatorInteractionGraph,
    pub operator_roles: OperatorRoles,

    // QUIP (fully optional, observational)
    pub quip_purity: Option<f64>,
    pub quip_entropy: Option<f64>,
    pub quip_l1_coherence: Option<f64>,
}

pub fn analyze(
    trace: &CompositionTrace,
    quip_purity: Option<f64>,
    quip_entropy: Option<f64>,
    quip_l1_coherence: Option<f64>,
) -> TraceDiagnostics {
    let steps = trace.steps.len();

    let coercion_events = trace
        .steps
        .iter()
        .filter(|s| !s.admissible && !s.used_lift)
        .count();

    let lift_usage = trace.steps.iter().filter(|s| s.used_lift).count();

    let phase_points = build_phase_trajectory(trace);

    let descent_events = phase_points.iter().filter(|p| p.is_descent).count();
    let stagnation_segments = phase_stagnation_segments(&phase_points);

    let descent_ratio = phase_descent_ratio(&phase_points);
    let avg_delta_phi = phase_avg_delta_phi(&phase_points);
    let longest_stagnation = phase_longest_stagnation(&phase_points);

    // Cycles & Attractors
    let cycles = detect_cycles(&phase_points, 2);
    let attractor_phi = detect_attractor(&phase_points, 1e-9);
    let stagnation_attractor = is_stagnation_attractor(&phase_points);

    let final_phi_observed = trace.steps.last().map(|s| s.phi_after).unwrap_or(0.0);

    let operator_effectiveness = build_operator_effectiveness(trace);
    let interaction_graph = build_operator_interaction_graph(trace);

    let operator_roles =
        infer_operator_roles(&operator_effectiveness.stats, &interaction_graph, &cycles);

    TraceDiagnostics {
        steps,
        coercion_events,
        lift_usage,
        descent_events,
        stagnation_segments,
        final_phi_observed,
        phase_points,
        descent_ratio,
        avg_delta_phi,
        longest_stagnation,
        cycles,
        attractor_phi,
        stagnation_attractor,
        operator_effectiveness,
        interaction_graph,
        operator_roles,
        quip_purity,
        quip_entropy,
        quip_l1_coherence,
    }
}
