// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_17__eternal_recurrence.rs bytes=11891 sha256=0b571c29f789c2d28e39fa13e917150d0368794f9edb3550719b1562d1197a37
//! --- yaml
//! title: eternal_recurrence
//! lambda: L071_17
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Nietzsche's Eternal Recurrence as Periodic Orbit
//! substrate: Rust
//! ---
//!
//! # L071_17 — Nietzsche's Eternal Recurrence
//!
//! **Bounty 552:** Formalize the Eternal Recurrence as a periodic orbit in
//! the existential manifold. The Übermensch is the fixed point that affirms
//! the cycle; nihilism is the H¹ tear that rejects it.
//!
//! ## The Category
//!
//! **Existential Manifold:** $\mathcal{E}$ — a smooth manifold whose points are
//! existential states (configurations of meaning, value, affect).
//!
//! **Flow:** $\Phi_t: \mathcal{E} \to \mathcal{E}$ — the temporal evolution functor.
//! The Eternal Recurrence hypothesis is: $\exists T > 0$ such that $\Phi_T = \mathrm{id}_\mathcal{E}$.
//!
//! **The Presheaf:** $\mathcal{V}: \mathcal{E}^{op} \to \mathbf{Set}$ assigns to each
//! existential state the set of "affirmable valuations" — ways of saying Yes
//! to that state.
//!
//! ## The Theorem
//!
//! $\Phi_T = \mathrm{id}$ iff the flow has a periodic orbit of period $T$.
//! The Übermensch is a **fixed point** $x^* \in \mathcal{E}$ where
//! $\mathcal{V}(x^*)$ is non-empty (life-affirming section exists).
//! Nihilism is the H¹ obstruction: $H^1(\mathcal{E}, \mathcal{V}) \neq 0$
//! means the affirmation presheaf has no global section — the cycle is
//! rejected everywhere.
//!
//! ## The Obstruction
//!
//! The Eternal Recurrence is unfalsifiable as physics (no cosmological
//! evidence for exact recurrence). The obstruction is existential:
//! can a finite being affirm an infinite repetition? This is the
//! fixed-point existence problem on a non-compact manifold.
//!
//! ## Tower bridges
//! ```text
//! down → L071 (Topos Theory: presheaf of valuations)
//! down → L055 (Connections: flow on manifold)
//! peer → L071_17–L071_25 (Philosophical Topos: shared H¹ boundary)
//! ```

use std::collections::BTreeMap;

// ============================================================================
// Core Types
// ============================================================================

/// An existential state: a point on the existential manifold E.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ExistentialState {
    pub name: String,
    /// Coordinates in the meaning-value-affect space.
    pub coordinates: Vec<i64>,
}

/// A valuation: whether this state is affirmed or rejected.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Valuation {
    /// The Übermensch response: "Da capo!" — yes, again.
    Affirmed,
    /// The nihilist response: the cycle is intolerable.
    Rejected,
    /// The last man: indifference, neither affirm nor reject.
    Indifferent,
}

/// The temporal flow functor Φ_t: E → E.
/// Maps each state to its successor under the flow.
#[derive(Debug, Clone)]
pub struct TemporalFlow {
    /// The successor map: state → next state.
    pub successor: BTreeMap<ExistentialState, ExistentialState>,
    /// Period T (if the flow is periodic).
    pub period: Option<usize>,
}

/// A valuation section: assignment of valuations to states.
/// This is a section of the presheaf V: E^op → Set.
#[derive(Debug, Clone)]
pub struct ValuationSection {
    pub assignments: BTreeMap<ExistentialState, Valuation>,
}

/// The Übermensch verdict.
#[derive(Debug, Clone)]
pub struct RecurrenceVerdict {
    /// Is the flow periodic? (∃T: Φ_T = id)
    pub is_periodic: bool,
    /// Period T (if periodic).
    pub period: Option<usize>,
    /// Does a fixed point exist where V(x*) = Affirmed?
    pub ubermensch_exists: bool,
    /// H¹ obstruction: is the affirmation presheaf globally obstructed?
    pub h1_obstruction: f64,
    /// Number of nihilistic states (V = Rejected).
    pub nihilistic_states: usize,
}

// ============================================================================
// The Flow Functor
// ============================================================================

impl TemporalFlow {
    /// Apply the flow once: Φ_1(x).
    pub fn step(&self, state: &ExistentialState) -> Option<&ExistentialState> {
        self.successor.get(state)
    }

    /// Check periodicity: does Φ_T = id for some T?
    ///
    /// Morphism: (TemporalFlow, ExistentialState) → Option<usize>
    ///
    /// Follow the orbit of `start` until we return to `start` or exhaust
    /// the manifold (no return = no periodicity from this point).
    pub fn detect_period(&self, start: &ExistentialState) -> Option<usize> {
        let max_steps = self.successor.len();
        (1..=max_steps)
            .try_fold(start, |current, step| {
                match self.successor.get(current) {
                    Some(next) => match next == start {
                        true => Err(step), // Found period
                        false => Ok(next), // Continue
                    },
                    None => Err(0), // Dead end, no period
                }
            })
            .err()
            .filter(|&p| p > 0)
    }

    /// Compute all fixed points of the flow.
    /// Fixed point: Φ(x) = x.
    pub fn fixed_points(&self) -> Vec<ExistentialState> {
        self.successor
            .iter()
            .filter(|(k, v)| *k == *v)
            .map(|(k, _)| k.clone())
            .collect()
    }
}

// ============================================================================
// The Affirmation Presheaf V
// ============================================================================

impl ValuationSection {
    /// Count affirmed states: |{x : V(x) = Affirmed}|.
    pub fn affirmed_count(&self) -> usize {
        self.assignments
            .values()
            .filter(|v| **v == Valuation::Affirmed)
            .count()
    }

    /// Count rejected (nihilistic) states.
    pub fn rejected_count(&self) -> usize {
        self.assignments
            .values()
            .filter(|v| **v == Valuation::Rejected)
            .count()
    }

    /// Does a global affirming section exist?
    /// (Every state is affirmed — the Übermensch says Yes to ALL.)
    pub fn has_global_affirmation(&self) -> bool {
        self.assignments.values().all(|v| *v == Valuation::Affirmed)
    }
}

// ============================================================================
// The Main Theorem
// ============================================================================

/// **Theorem (Eternal Recurrence as Periodic Orbit):**
///
/// Let Φ: E → E be the temporal flow. Then:
/// 1. Φ has period T iff ∀x ∈ E: Φ^T(x) = x.
/// 2. The Übermensch exists iff ∃ fixed point x* with V(x*) = Affirmed.
/// 3. H¹(E, V) > 0 iff the affirmation presheaf has no global section
///    (nihilism is the obstruction to universal affirmation).
///
/// Proof sketch:
/// (1) follows from the definition of periodic orbit.
/// (2) The Übermensch is the being who would affirm the recurrence.
///     Formally, this is a fixed point of both Φ and V: Φ(x*) = x*
///     and V(x*) = Affirmed. The fixed point affirms its own repetition.
/// (3) H¹ > 0 iff ∃ a cycle in E around which V flips sign — i.e.,
///     traversing the cycle, one passes from affirmation to rejection.
///     This is the nihilistic tear in the existential manifold. □
pub fn analyze_recurrence(flow: &TemporalFlow, valuations: &ValuationSection) -> RecurrenceVerdict {
    // Detect periodicity from any starting state
    let period = flow
        .successor
        .keys()
        .next()
        .and_then(|start| flow.detect_period(start));

    let is_periodic = period.is_some();

    // Find Übermensch: fixed point with affirmed valuation
    let fixed = flow.fixed_points();
    let ubermensch_exists = fixed.iter().any(|fp| {
        valuations
            .assignments
            .get(fp)
            .map(|v| *v == Valuation::Affirmed)
            .unwrap_or(false)
    });

    // H¹ obstruction: does the affirmation presheaf have a global section?
    let has_global = valuations.has_global_affirmation();
    let nihilistic = valuations.rejected_count();

    RecurrenceVerdict {
        is_periodic,
        period,
        ubermensch_exists,
        h1_obstruction: match has_global {
            true => 0.0,
            false => 1.0,
        },
        nihilistic_states: nihilistic,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn cycle_flow() -> (TemporalFlow, Vec<ExistentialState>) {
        let states: Vec<ExistentialState> = (0..4)
            .map(|i| ExistentialState {
                name: format!("state_{}", i),
                coordinates: vec![i],
            })
            .collect();
        let successor: BTreeMap<ExistentialState, ExistentialState> = states
            .iter()
            .enumerate()
            .map(|(i, s)| (s.clone(), states[(i + 1) % states.len()].clone()))
            .collect();
        (
            TemporalFlow {
                successor,
                period: Some(4),
            },
            states,
        )
    }

    #[test]
    fn test_periodic_orbit_detected() {
        let (flow, states) = cycle_flow();
        let period = flow.detect_period(&states[0]);
        assert_eq!(period, Some(4), "Cycle of length 4 detected");
    }

    #[test]
    fn test_ubermensch_at_fixed_point() {
        let state = ExistentialState {
            name: "ubermensch".into(),
            coordinates: vec![0],
        };
        let flow = TemporalFlow {
            successor: [(state.clone(), state.clone())].into_iter().collect(),
            period: Some(1),
        };
        let valuations = ValuationSection {
            assignments: [(state.clone(), Valuation::Affirmed)].into_iter().collect(),
        };
        let v = analyze_recurrence(&flow, &valuations);
        assert!(
            v.ubermensch_exists,
            "Übermensch exists at affirmed fixed point"
        );
        assert!(v.h1_obstruction < 1e-10, "H¹ = 0: universal affirmation");
    }

    #[test]
    fn test_nihilistic_tear() {
        let (flow, states) = cycle_flow();
        let valuations = ValuationSection {
            assignments: states
                .iter()
                .enumerate()
                .map(|(i, s)| {
                    let v = match i % 2 == 0 {
                        true => Valuation::Affirmed,
                        false => Valuation::Rejected,
                    };
                    (s.clone(), v)
                })
                .collect(),
        };
        let v = analyze_recurrence(&flow, &valuations);
        assert!(
            v.h1_obstruction > 0.0,
            "H¹ > 0: nihilistic tear in the affirmation presheaf"
        );
        assert!(v.nihilistic_states > 0, "Nihilistic states exist");
    }

    #[test]
    fn test_no_fixed_point_no_ubermensch() {
        let (flow, states) = cycle_flow();
        let valuations = ValuationSection {
            assignments: states
                .iter()
                .map(|s| (s.clone(), Valuation::Affirmed))
                .collect(),
        };
        let v = analyze_recurrence(&flow, &valuations);
        // All affirmed, but no fixed points in a pure cycle
        assert!(
            !v.ubermensch_exists,
            "No fixed point in a pure cycle → no Übermensch"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l071_17__eternal_recurrence.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__eternal_recurrence.rs bytes=6197 sha256=e2403b3b9d6db89c192ec2ba88354da1258624f90092da6339649e1478ab0359

use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ExistentialState {
    pub name: String,
    pub coordinates: Vec<i64>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Valuation {
    Affirmed,
    Rejected,
    Indifferent,
}

#[derive(Debug, Clone)]
pub struct TemporalFlow {
    pub successor: BTreeMap<ExistentialState, ExistentialState>,
    pub period: Option<usize>,
}

#[derive(Debug, Clone)]
pub struct ValuationSection {
    pub assignments: BTreeMap<ExistentialState, Valuation>,
}

#[derive(Debug, Clone)]
pub struct RecurrenceVerdict {
    pub is_periodic: bool,
    pub period: Option<usize>,
    pub ubermensch_exists: bool,
    pub h1_obstruction: f64,
    pub nihilistic_states: usize,
}

impl TemporalFlow {
    pub fn step(&self, state: &ExistentialState) -> Option<&ExistentialState> {
        self.successor.get(state)
    }

    pub fn detect_period(&self, start: &ExistentialState) -> Option<usize> {
        let max_steps = self.successor.len();
        (1..=max_steps)
            .try_fold(start, |current, step| {
                match self.successor.get(current) {
                    Some(next) => match next == start {
                        true => Err(step), // Found period
                        false => Ok(next), // Continue
                    },
                    None => Err(0), // Dead end, no period
                }
            })
            .err()
            .filter(|&p| p > 0)
    }

    pub fn fixed_points(&self) -> Vec<ExistentialState> {
        self.successor
            .iter()
            .filter(|(k, v)| *k == *v)
            .map(|(k, _)| k.clone())
            .collect()
    }
}

impl ValuationSection {
    pub fn affirmed_count(&self) -> usize {
        self.assignments
            .values()
            .filter(|v| **v == Valuation::Affirmed)
            .count()
    }

    pub fn rejected_count(&self) -> usize {
        self.assignments
            .values()
            .filter(|v| **v == Valuation::Rejected)
            .count()
    }

    pub fn has_global_affirmation(&self) -> bool {
        self.assignments.values().all(|v| *v == Valuation::Affirmed)
    }
}

pub fn analyze_recurrence(flow: &TemporalFlow, valuations: &ValuationSection) -> RecurrenceVerdict {
    let period = flow
        .successor
        .keys()
        .next()
        .and_then(|start| flow.detect_period(start));

    let is_periodic = period.is_some();

    let fixed = flow.fixed_points();
    let ubermensch_exists = fixed.iter().any(|fp| {
        valuations
            .assignments
            .get(fp)
            .map(|v| *v == Valuation::Affirmed)
            .unwrap_or(false)
    });

    let has_global = valuations.has_global_affirmation();
    let nihilistic = valuations.rejected_count();

    RecurrenceVerdict {
        is_periodic,
        period,
        ubermensch_exists,
        h1_obstruction: match has_global {
            true => 0.0,
            false => 1.0,
        },
        nihilistic_states: nihilistic,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cycle_flow() -> (TemporalFlow, Vec<ExistentialState>) {
        let states: Vec<ExistentialState> = (0..4)
            .map(|i| ExistentialState {
                name: format!("state_{}", i),
                coordinates: vec![i],
            })
            .collect();
        let successor: BTreeMap<ExistentialState, ExistentialState> = states
            .iter()
            .enumerate()
            .map(|(i, s)| (s.clone(), states[(i + 1) % states.len()].clone()))
            .collect();
        (
            TemporalFlow {
                successor,
                period: Some(4),
            },
            states,
        )
    }

    #[test]
    fn test_periodic_orbit_detected() {
        let (flow, states) = cycle_flow();
        let period = flow.detect_period(&states[0]);
        assert_eq!(period, Some(4), "Cycle of length 4 detected");
    }

    #[test]
    fn test_ubermensch_at_fixed_point() {
        let state = ExistentialState {
            name: "ubermensch".into(),
            coordinates: vec![0],
        };
        let flow = TemporalFlow {
            successor: [(state.clone(), state.clone())].into_iter().collect(),
            period: Some(1),
        };
        let valuations = ValuationSection {
            assignments: [(state.clone(), Valuation::Affirmed)].into_iter().collect(),
        };
        let v = analyze_recurrence(&flow, &valuations);
        assert!(
            v.ubermensch_exists,
            "Übermensch exists at affirmed fixed point"
        );
        assert!(v.h1_obstruction < 1e-10, "H¹ = 0: universal affirmation");
    }

    #[test]
    fn test_nihilistic_tear() {
        let (flow, states) = cycle_flow();
        let valuations = ValuationSection {
            assignments: states
                .iter()
                .enumerate()
                .map(|(i, s)| {
                    let v = match i % 2 == 0 {
                        true => Valuation::Affirmed,
                        false => Valuation::Rejected,
                    };
                    (s.clone(), v)
                })
                .collect(),
        };
        let v = analyze_recurrence(&flow, &valuations);
        assert!(
            v.h1_obstruction > 0.0,
            "H¹ > 0: nihilistic tear in the affirmation presheaf"
        );
        assert!(v.nihilistic_states > 0, "Nihilistic states exist");
    }

    #[test]
    fn test_no_fixed_point_no_ubermensch() {
        let (flow, states) = cycle_flow();
        let valuations = ValuationSection {
            assignments: states
                .iter()
                .map(|s| (s.clone(), Valuation::Affirmed))
                .collect(),
        };
        let v = analyze_recurrence(&flow, &valuations);
        assert!(
            !v.ubermensch_exists,
            "No fixed point in a pure cycle → no Übermensch"
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__eternal_recurrence.rs
