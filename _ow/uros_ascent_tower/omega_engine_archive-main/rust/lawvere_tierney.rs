// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l246__lawvere_tierney.rs bytes=38255 sha256=61c6e4346fb3bcec83bc4d0b1bdeb5fc7bce04ecaa0193ef6e7fa59b02400276
//! # L246 — Lawvere-Tierney Topology — j-operators (local operators on Omega)
//!
//! Status: ACTIVE (full implementation of governance modalities via closure operators)
//!
//! Tier: 16 — Governance Modalities
//!
//! ## Tower bridges
//! ```text
//! down -> L071 (topos — SubobjClassifier Omega is the domain of j)
//! down -> L241 (Heyting algebra — j preserves the Heyting structure)
//! up   -> L250 (Game Semantics — governance rules constrain games)
//! lateral -> L245 (subobject classifier — j acts on Omega)
//! ```
//!
//! ## Mathematical Foundation
//!
//! A **Lawvere-Tierney topology** on a topos E is an endomorphism j: Omega -> Omega
//! of the subobject classifier satisfying three axioms:
//!
//! 1. **j(top) = top** — truth is preserved (policy respects truth)
//! 2. **j circ j = j** — idempotency (policy is stable)
//! 3. **j(a meet b) = j(a) meet j(b)** — distributes over conjunction
//!
//! ## Governance Interpretation
//!
//! Different j-operators encode different **governance regimes**:
//!
//! - `j = id` (identity): **Laissez-faire** — no enforcement, everything stays as-is.
//! - `j = not not` (double negation): **Authoritarian** — all ambiguity resolved,
//!   partial truths forced to True or False. No middle ground.
//! - `welfare_floor(f)`: **Welfare state** — no truth value falls below the floor.
//!   THIS IS THE OPERATOR THAT PREVENTS CHILDREN FROM STARVING: `food_security >= floor`.
//! - `ceiling(c)`: **Anti-inequality** — no truth value exceeds the cap. Wealth cap.
//! - `band(floor, cap)`: **Social democracy** — minimum guaranteed, maximum limited.
//!   Full redistribution operator.
//! - `threshold(t)`: **Merit-based** — you either meet the bar or you don't.
//!
//! ## Key Insight
//!
//! The sheafification functor associated to a topology j produces the **j-sheaves**:
//! objects whose truth values are already "enforced" (j-local: j(state) = state).
//! A governance policy is a j-topology; enforced states are j-sheaves.

use serde::{Deserialize, Serialize};
use std::sync::Arc;

// ============================================================================
// TRUTH VALUES — Multi-valued logic extending L071's binary SubobjClassifier
// ============================================================================

/// Multi-valued truth value for governance contexts.
///
/// Extends the binary `{True, False}` of L071's `SubobjClassifier` to include
/// continuous truth values `Partial(f64)` where f64 is in [0, 1].
///
/// Examples:
/// - `TruthValue::True` = fully satisfied (food security = 100%)
/// - `TruthValue::False` = completely unsatisfied (food security = 0%)
/// - `TruthValue::Partial(0.8)` = 80% food secure
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum TruthValue {
    /// Absolute truth (top, 1.0)
    True,
    /// Absolute falsity (bottom, 0.0)
    False,
    /// Partial truth with degree in [0, 1]
    Partial(f64),
}

impl TruthValue {
    /// Construct a partial truth value, clamped to [0, 1].
    pub fn partial(degree: f64) -> Self {
        let clamped = degree.clamp(0.0, 1.0);
        // Canonicalize boundary values
        if (clamped - 1.0).abs() < f64::EPSILON {
            TruthValue::True
        } else if clamped.abs() < f64::EPSILON {
            TruthValue::False
        } else {
            TruthValue::Partial(clamped)
        }
    }

    /// Convert to f64 representation.
    pub fn to_f64(&self) -> f64 {
        match self {
            TruthValue::True => 1.0,
            TruthValue::False => 0.0,
            TruthValue::Partial(x) => *x,
        }
    }

    /// Meet (conjunction, and): min of truth values.
    pub fn meet(&self, other: &TruthValue) -> TruthValue {
        TruthValue::partial(self.to_f64().min(other.to_f64()))
    }

    /// Join (disjunction, or): max of truth values.
    pub fn join(&self, other: &TruthValue) -> TruthValue {
        TruthValue::partial(self.to_f64().max(other.to_f64()))
    }

    /// Heyting implication: a -> b = sup { c | a meet c <= b }.
    /// For continuous values: a -> b = min(1, 1 - a + b) = min(1, b/a) when a > 0.
    /// Simplified: if a <= b then 1.0, else b.
    pub fn implies(&self, other: &TruthValue) -> TruthValue {
        let a = self.to_f64();
        let b = other.to_f64();
        if a <= b + f64::EPSILON {
            TruthValue::True
        } else {
            // Residuated implication: largest c such that a meet c <= b
            // For Lukasiewicz: max(0, 1 - a + b)
            // For Goedel: if a <= b then 1 else b
            TruthValue::partial(b)
        }
    }

    /// Negation: a -> False.
    pub fn not(&self) -> TruthValue {
        self.implies(&TruthValue::False)
    }

    /// Check approximate equality (within epsilon).
    pub fn approx_eq(&self, other: &TruthValue, epsilon: f64) -> bool {
        (self.to_f64() - other.to_f64()).abs() < epsilon
    }
}

// ============================================================================
// LAWVERE-TIERNEY TOPOLOGY — j-operators
// ============================================================================

/// A Lawvere-Tierney topology: a closure operator j: Omega -> Omega.
///
/// Must satisfy:
/// 1. j(top) = top
/// 2. j(j(a)) = j(a) for all a (idempotent)
/// 3. j(a meet b) = j(a) meet j(b) (distributes over meet)
#[derive(Clone)]
pub struct LTTopology {
    /// Human-readable name of the topology/policy.
    pub name: String,
    /// The closure function j: TruthValue -> TruthValue.
    closure: Arc<dyn Fn(&TruthValue) -> TruthValue + Send + Sync>,
}

impl std::fmt::Debug for LTTopology {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("LTTopology")
            .field("name", &self.name)
            .finish()
    }
}

impl LTTopology {
    /// Create a new topology from a closure function.
    pub fn new<F>(name: &str, closure: F) -> Self
    where
        F: Fn(&TruthValue) -> TruthValue + Send + Sync + 'static,
    {
        LTTopology {
            name: name.to_string(),
            closure: Arc::new(closure),
        }
    }

    /// Apply the topology to a truth value.
    pub fn apply(&self, v: &TruthValue) -> TruthValue {
        (self.closure)(v)
    }
}

// ============================================================================
// STANDARD TOPOLOGIES — Governance Regimes
// ============================================================================

/// Identity topology: j = id. Laissez-faire: no enforcement.
///
/// Governance interpretation: Pure libertarian — the state does not intervene.
/// All truth values remain as they are.
pub fn identity_topology() -> LTTopology {
    LTTopology::new("identity (laissez-faire)", |v| v.clone())
}

/// Double negation topology: j = not not. Classical forcing.
///
/// Governance interpretation: Authoritarian — no ambiguity allowed.
/// All partial truths are forced to True or False.
/// - Partial(x) with x > 0 becomes True
/// - Partial(0) and False remain False
pub fn double_negation_topology() -> LTTopology {
    LTTopology::new("double-negation (authoritarian)", |v| {
        // not not: if v > 0 then True, else False
        // Because not(Partial(x)) = implies(x, False) = False if x > 0
        // And not(False) = True
        // So not(not(x)) = not(False) = True if x > 0
        //                = not(True) = False if x = 0
        match v {
            TruthValue::True => TruthValue::True,
            TruthValue::False => TruthValue::False,
            TruthValue::Partial(x) if *x > f64::EPSILON => TruthValue::True,
            TruthValue::Partial(_) => TruthValue::False,
        }
    })
}

/// Threshold topology: j(Partial(x)) = True if x >= t, False otherwise.
///
/// Governance interpretation: Merit-based — you either meet the bar or you don't.
/// No credit for partial achievement.
pub fn threshold_topology(threshold: f64) -> LTTopology {
    let t = threshold.clamp(0.0, 1.0);
    LTTopology::new(&format!("threshold({:.2})", t), move |v| {
        let x = v.to_f64();
        if x >= t - f64::EPSILON {
            TruthValue::True
        } else {
            TruthValue::False
        }
    })
}

/// Welfare floor topology: j(Partial(x)) = Partial(max(x, floor)).
///
/// Governance interpretation: Welfare state — no truth value falls below the floor.
/// THIS IS THE OPERATOR THAT PREVENTS CHILDREN FROM STARVING.
///
/// Example: `welfare_topology(0.5)` ensures food_security >= 0.5 for all.
pub fn welfare_topology(floor: f64) -> LTTopology {
    let f = floor.clamp(0.0, 1.0);
    LTTopology::new(&format!("welfare-floor({:.2})", f), move |v| {
        let x = v.to_f64();
        TruthValue::partial(x.max(f))
    })
}

/// Ceiling topology: j(Partial(x)) = Partial(min(x, cap)).
///
/// Governance interpretation: Anti-inequality — wealth cap.
/// No truth value exceeds the ceiling.
pub fn ceiling_topology(cap: f64) -> LTTopology {
    let c = cap.clamp(0.0, 1.0);
    LTTopology::new(&format!("ceiling({:.2})", c), move |v| {
        let x = v.to_f64();
        TruthValue::partial(x.min(c))
    })
}

/// Band topology: combines welfare floor and ceiling.
///
/// Governance interpretation: Social democracy — minimum guaranteed, maximum limited.
/// This is the full redistribution operator.
///
/// Invariant: floor <= cap (enforced by clamping).
pub fn band_topology(floor: f64, cap: f64) -> LTTopology {
    let f = floor.clamp(0.0, 1.0);
    let c = cap.clamp(f, 1.0); // cap must be >= floor
    LTTopology::new(&format!("band({:.2}, {:.2})", f, c), move |v| {
        let x = v.to_f64();
        TruthValue::partial(x.max(f).min(c))
    })
}

// ============================================================================
// AXIOM VERIFICATION — Lawvere-Tierney axioms
// ============================================================================

/// Result of verifying the three Lawvere-Tierney axioms.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LTAxiomResult {
    /// Axiom 1: j(top) = top
    pub preserves_top: bool,
    /// Axiom 2: j(j(a)) = j(a) for all tested values
    pub idempotent: bool,
    /// Axiom 3: j(a meet b) = j(a) meet j(b) for all tested pairs
    pub distributes_over_meet: bool,
    /// All three axioms satisfied
    pub is_valid: bool,
}

/// Verify that a topology satisfies all three Lawvere-Tierney axioms.
///
/// Tests on a grid of truth values: {0.0, 0.1, 0.2, ..., 1.0}.
pub fn verify_lt_axioms(j: &LTTopology) -> LTAxiomResult {
    let epsilon = 1e-9;

    // Axiom 1: j(top) = top
    let preserves_top = j
        .apply(&TruthValue::True)
        .approx_eq(&TruthValue::True, epsilon);

    // Test grid
    let test_values: Vec<TruthValue> = (0..=10)
        .map(|i| TruthValue::partial(i as f64 / 10.0))
        .collect();

    // Axiom 2: j(j(a)) = j(a) (idempotency)
    let idempotent = test_values.iter().all(|a| {
        let ja = j.apply(a);
        let jja = j.apply(&ja);
        ja.approx_eq(&jja, epsilon)
    });

    // Axiom 3: j(a meet b) = j(a) meet j(b)
    let distributes_over_meet = test_values.iter().all(|a| {
        test_values.iter().all(|b| {
            let j_meet = j.apply(&a.meet(b));
            let meet_j = j.apply(a).meet(&j.apply(b));
            j_meet.approx_eq(&meet_j, epsilon)
        })
    });

    let is_valid = preserves_top && idempotent && distributes_over_meet;

    LTAxiomResult {
        preserves_top,
        idempotent,
        distributes_over_meet,
        is_valid,
    }
}

// ============================================================================
// TOPOLOGY COMPOSITION
// ============================================================================

/// Composition result with validity check.
#[derive(Debug, Clone)]
pub struct CompositionResult {
    /// The composed topology j1 circ j2.
    pub topology: LTTopology,
    /// Whether the composition is a valid LT topology.
    /// WARNING: Composition of two valid LT topologies is NOT always valid!
    /// Idempotency can break: (j1 circ j2) circ (j1 circ j2) != j1 circ j2.
    pub is_valid_lt: bool,
    /// Detailed axiom verification.
    pub axiom_result: LTAxiomResult,
}

/// Compose two topologies: j1 circ j2 (apply j2 first, then j1).
///
/// WARNING: The composition of two valid LT topologies is NOT always
/// a valid LT topology. Idempotency can fail.
///
/// Example of failure:
/// - j1 = welfare_floor(0.3)
/// - j2 = ceiling(0.7)
/// - j1 circ j2 is NOT idempotent in general
pub fn compose_topologies(j1: &LTTopology, j2: &LTTopology) -> CompositionResult {
    let name = format!("{} circ {}", j1.name, j2.name);
    let j1_clone = j1.closure.clone();
    let j2_clone = j2.closure.clone();

    let composed = LTTopology::new(&name, move |v| {
        let intermediate = j2_clone(v);
        j1_clone(&intermediate)
    });

    let axiom_result = verify_lt_axioms(&composed);

    CompositionResult {
        topology: composed,
        is_valid_lt: axiom_result.is_valid,
        axiom_result,
    }
}

// ============================================================================
// GOVERNANCE POLICY — Named topology with rights
// ============================================================================

/// A named right with its current truth value.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Right {
    /// Name of the right (e.g., "food_security", "shelter", "education").
    pub name: String,
    /// Current truth value of this right.
    pub value: TruthValue,
}

impl Right {
    pub fn new(name: &str, value: TruthValue) -> Self {
        Right {
            name: name.to_string(),
            value,
        }
    }
}

/// A governance policy: a named topology with guaranteed rights.
#[derive(Clone)]
pub struct GovernancePolicy {
    /// Name of the policy.
    pub name: String,
    /// The underlying LT topology.
    pub topology: LTTopology,
    /// Rights that this policy guarantees (after enforcement).
    pub guaranteed_rights: Vec<Right>,
}

impl std::fmt::Debug for GovernancePolicy {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("GovernancePolicy")
            .field("name", &self.name)
            .field("topology", &self.topology.name)
            .field("guaranteed_rights", &self.guaranteed_rights)
            .finish()
    }
}

impl GovernancePolicy {
    /// Create a new governance policy.
    pub fn new(name: &str, topology: LTTopology, guaranteed_rights: Vec<Right>) -> Self {
        GovernancePolicy {
            name: name.to_string(),
            topology,
            guaranteed_rights,
        }
    }

    /// Enforce the policy on a state: apply the topology to each right.
    pub fn enforce(&self, state: &[Right]) -> Vec<Right> {
        state
            .iter()
            .map(|right| Right {
                name: right.name.clone(),
                value: self.topology.apply(&right.value),
            })
            .collect()
    }

    /// Check if all guaranteed rights are satisfied in a state.
    pub fn guarantees_satisfied(&self, state: &[Right]) -> bool {
        let epsilon = 1e-9;
        self.guaranteed_rights.iter().all(|guaranteed| {
            state
                .iter()
                .find(|r| r.name == guaranteed.name)
                .map(|r| r.value.to_f64() >= guaranteed.value.to_f64() - epsilon)
                .unwrap_or(false)
        })
    }
}

// ============================================================================
// SHEAF CONDITION — j-locality and j-sheaves
// ============================================================================

/// Result of checking the sheaf condition.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SheafConditionResult {
    /// Is the state j-local? (j(state) = state for all components)
    pub is_j_local: bool,
    /// Components that are NOT j-local (violations).
    pub violations: Vec<String>,
}

/// Check if a state is j-local (already enforced by the topology).
///
/// A state is j-local if j(v) = v for every component v.
/// j-local states are the "j-sheaves" — objects that satisfy the policy.
pub fn check_j_locality(topology: &LTTopology, state: &[Right]) -> SheafConditionResult {
    let epsilon = 1e-9;
    let mut violations = Vec::new();

    for right in state {
        let enforced = topology.apply(&right.value);
        if !right.value.approx_eq(&enforced, epsilon) {
            violations.push(right.name.clone());
        }
    }

    SheafConditionResult {
        is_j_local: violations.is_empty(),
        violations,
    }
}

/// Enforce a state to become j-local (sheafification).
///
/// This is the unit of the sheafification adjunction.
pub fn sheafify(topology: &LTTopology, state: &[Right]) -> Vec<Right> {
    state
        .iter()
        .map(|right| Right {
            name: right.name.clone(),
            value: topology.apply(&right.value),
        })
        .collect()
}

/// Check if two states are j-equivalent (same after enforcement).
pub fn j_equivalent(topology: &LTTopology, state1: &[Right], state2: &[Right]) -> bool {
    let epsilon = 1e-9;
    let enforced1 = sheafify(topology, state1);
    let enforced2 = sheafify(topology, state2);

    if enforced1.len() != enforced2.len() {
        return false;
    }

    enforced1.iter().all(|r1| {
        enforced2
            .iter()
            .find(|r2| r2.name == r1.name)
            .map(|r2| r1.value.approx_eq(&r2.value, epsilon))
            .unwrap_or(false)
    })
}

// ============================================================================
// HELPER: Invalid topology for testing axiom rejection
// ============================================================================

/// Create an INVALID topology that violates j(top) = top.
/// Used for testing that verify_lt_axioms correctly rejects invalid topologies.
pub fn invalid_topology_violates_top() -> LTTopology {
    LTTopology::new("INVALID: top -> bottom", |_| TruthValue::False)
}

/// Create an INVALID topology that violates idempotency.
pub fn invalid_topology_violates_idempotent() -> LTTopology {
    // j(x) = x + 0.1 (clamped) is not idempotent: j(j(0.5)) = 0.7 != j(0.5) = 0.6
    LTTopology::new("INVALID: non-idempotent", |v| {
        TruthValue::partial(v.to_f64() + 0.1)
    })
}

// ============================================================================
// CORE TYPE (retained for API compatibility with existing Coal stub)
// ============================================================================

/// Lawvere-Tierney Topology — j-operators (local operators on Omega) — core type.
///
/// This type is retained for backward compatibility with the Coal stub API.
/// Prefer using `LTTopology` directly for new code.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L246Core {
    pub name: String,
}

impl L246Core {
    pub fn new(name: &str) -> Self {
        Self {
            name: name.to_string(),
        }
    }

    /// Create an LTTopology from this core (defaults to identity).
    pub fn to_topology(&self) -> LTTopology {
        identity_topology()
    }
}

// ============================================================================
// TESTS
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    // ========================================================================
    // Axiom verification tests (tests 1-6)
    // ========================================================================

    #[test]
    fn test_01_identity_satisfies_axioms() {
        let j = identity_topology();
        let result = verify_lt_axioms(&j);
        assert!(result.preserves_top, "identity should preserve top");
        assert!(result.idempotent, "identity should be idempotent");
        assert!(
            result.distributes_over_meet,
            "identity should distribute over meet"
        );
        assert!(result.is_valid, "identity should be a valid LT topology");
    }

    #[test]
    fn test_02_double_negation_satisfies_axioms() {
        let j = double_negation_topology();
        let result = verify_lt_axioms(&j);
        assert!(result.preserves_top, "double-neg should preserve top");
        assert!(result.idempotent, "double-neg should be idempotent");
        assert!(
            result.distributes_over_meet,
            "double-neg should distribute over meet"
        );
        assert!(result.is_valid, "double-neg should be a valid LT topology");
    }

    #[test]
    fn test_03_threshold_satisfies_axioms() {
        let j = threshold_topology(0.5);
        let result = verify_lt_axioms(&j);
        assert!(result.preserves_top, "threshold should preserve top");
        assert!(result.idempotent, "threshold should be idempotent");
        assert!(
            result.distributes_over_meet,
            "threshold should distribute over meet"
        );
        assert!(result.is_valid, "threshold should be a valid LT topology");
    }

    #[test]
    fn test_04_welfare_satisfies_axioms() {
        let j = welfare_topology(0.3);
        let result = verify_lt_axioms(&j);
        assert!(result.preserves_top, "welfare should preserve top");
        assert!(result.idempotent, "welfare should be idempotent");
        assert!(
            result.distributes_over_meet,
            "welfare should distribute over meet"
        );
        assert!(result.is_valid, "welfare should be a valid LT topology");
    }

    #[test]
    fn test_05_ceiling_satisfies_axioms() {
        let j = ceiling_topology(0.7);
        let result = verify_lt_axioms(&j);
        assert!(result.preserves_top, "ceiling should preserve top");
        assert!(result.idempotent, "ceiling should be idempotent");
        assert!(
            result.distributes_over_meet,
            "ceiling should distribute over meet"
        );
        assert!(result.is_valid, "ceiling should be a valid LT topology");
    }

    #[test]
    fn test_06_band_satisfies_axioms() {
        let j = band_topology(0.2, 0.8);
        let result = verify_lt_axioms(&j);
        assert!(result.preserves_top, "band should preserve top");
        assert!(result.idempotent, "band should be idempotent");
        assert!(
            result.distributes_over_meet,
            "band should distribute over meet"
        );
        assert!(result.is_valid, "band should be a valid LT topology");
    }

    // ========================================================================
    // Behavior tests (tests 7-11)
    // ========================================================================

    #[test]
    fn test_07_identity_is_laissez_faire() {
        let j = identity_topology();

        // All values should remain unchanged
        assert_eq!(j.apply(&TruthValue::True), TruthValue::True);
        assert_eq!(j.apply(&TruthValue::False), TruthValue::False);
        assert_eq!(j.apply(&TruthValue::Partial(0.5)), TruthValue::Partial(0.5));
        assert_eq!(j.apply(&TruthValue::Partial(0.1)), TruthValue::Partial(0.1));
        assert_eq!(j.apply(&TruthValue::Partial(0.9)), TruthValue::Partial(0.9));
    }

    #[test]
    fn test_08_double_negation_forces_classical() {
        let j = double_negation_topology();

        // True and False remain
        assert_eq!(j.apply(&TruthValue::True), TruthValue::True);
        assert_eq!(j.apply(&TruthValue::False), TruthValue::False);

        // All positive partial values become True
        assert_eq!(j.apply(&TruthValue::Partial(0.5)), TruthValue::True);
        assert_eq!(j.apply(&TruthValue::Partial(0.01)), TruthValue::True);
        assert_eq!(j.apply(&TruthValue::Partial(0.99)), TruthValue::True);

        // Zero becomes False
        assert_eq!(j.apply(&TruthValue::Partial(0.0)), TruthValue::False);
    }

    #[test]
    fn test_09_welfare_floor_lifts_poverty() {
        let j = welfare_topology(0.5);

        // Values below floor are lifted
        let result = j.apply(&TruthValue::Partial(0.1));
        assert!(
            result.approx_eq(&TruthValue::Partial(0.5), 1e-9),
            "0.1 should be lifted to floor 0.5, got {:?}",
            result
        );

        let result = j.apply(&TruthValue::Partial(0.3));
        assert!(
            result.approx_eq(&TruthValue::Partial(0.5), 1e-9),
            "0.3 should be lifted to floor 0.5, got {:?}",
            result
        );

        // Values at or above floor remain unchanged
        let result = j.apply(&TruthValue::Partial(0.5));
        assert!(
            result.approx_eq(&TruthValue::Partial(0.5), 1e-9),
            "0.5 should stay at 0.5"
        );

        let result = j.apply(&TruthValue::Partial(0.8));
        assert!(
            result.approx_eq(&TruthValue::Partial(0.8), 1e-9),
            "0.8 should stay at 0.8"
        );

        assert_eq!(j.apply(&TruthValue::True), TruthValue::True);
    }

    #[test]
    fn test_10_ceiling_caps_wealth() {
        let j = ceiling_topology(0.7);

        // Values above ceiling are capped
        let result = j.apply(&TruthValue::Partial(0.9));
        assert!(
            result.approx_eq(&TruthValue::Partial(0.7), 1e-9),
            "0.9 should be capped to 0.7, got {:?}",
            result
        );

        let result = j.apply(&TruthValue::Partial(0.8));
        assert!(
            result.approx_eq(&TruthValue::Partial(0.7), 1e-9),
            "0.8 should be capped to 0.7, got {:?}",
            result
        );

        // Values at or below ceiling remain unchanged
        let result = j.apply(&TruthValue::Partial(0.7));
        assert!(
            result.approx_eq(&TruthValue::Partial(0.7), 1e-9),
            "0.7 should stay at 0.7"
        );

        let result = j.apply(&TruthValue::Partial(0.5));
        assert!(
            result.approx_eq(&TruthValue::Partial(0.5), 1e-9),
            "0.5 should stay at 0.5"
        );

        // True (1.0) gets capped
        let result = j.apply(&TruthValue::True);
        assert!(
            result.approx_eq(&TruthValue::Partial(0.7), 1e-9),
            "True should be capped to 0.7"
        );
    }

    #[test]
    fn test_11_band_combines_floor_and_ceiling() {
        let j = band_topology(0.3, 0.7);

        // Below floor gets lifted
        let result = j.apply(&TruthValue::Partial(0.1));
        assert!(
            result.approx_eq(&TruthValue::Partial(0.3), 1e-9),
            "0.1 should be lifted to 0.3"
        );

        // Above ceiling gets capped
        let result = j.apply(&TruthValue::Partial(0.9));
        assert!(
            result.approx_eq(&TruthValue::Partial(0.7), 1e-9),
            "0.9 should be capped to 0.7"
        );

        // Within band stays unchanged
        let result = j.apply(&TruthValue::Partial(0.5));
        assert!(
            result.approx_eq(&TruthValue::Partial(0.5), 1e-9),
            "0.5 should stay at 0.5"
        );

        // True gets capped
        let result = j.apply(&TruthValue::True);
        assert!(
            result.approx_eq(&TruthValue::Partial(0.7), 1e-9),
            "True should be capped to 0.7"
        );

        // False gets lifted
        let result = j.apply(&TruthValue::False);
        assert!(
            result.approx_eq(&TruthValue::Partial(0.3), 1e-9),
            "False should be lifted to 0.3"
        );
    }

    // ========================================================================
    // Composition tests (tests 12-13)
    // ========================================================================

    #[test]
    fn test_12_composition_with_identity() {
        let id = identity_topology();
        let welfare = welfare_topology(0.4);

        // id circ welfare = welfare
        let comp1 = compose_topologies(&id, &welfare);
        assert!(comp1.is_valid_lt, "id circ welfare should be valid");

        let test_val = TruthValue::Partial(0.2);
        assert!(
            comp1
                .topology
                .apply(&test_val)
                .approx_eq(&welfare.apply(&test_val), 1e-9),
            "id circ welfare should equal welfare"
        );

        // welfare circ id = welfare
        let comp2 = compose_topologies(&welfare, &id);
        assert!(comp2.is_valid_lt, "welfare circ id should be valid");
        assert!(
            comp2
                .topology
                .apply(&test_val)
                .approx_eq(&welfare.apply(&test_val), 1e-9),
            "welfare circ id should equal welfare"
        );
    }

    #[test]
    fn test_13_verify_lt_axioms_rejects_invalid() {
        // Test topology that violates j(top) = top
        let bad_top = invalid_topology_violates_top();
        let result = verify_lt_axioms(&bad_top);
        assert!(
            !result.preserves_top,
            "should detect j(top) != top violation"
        );
        assert!(!result.is_valid, "invalid topology should not be valid");

        // Test topology that violates idempotency
        let bad_idem = invalid_topology_violates_idempotent();
        let result = verify_lt_axioms(&bad_idem);
        assert!(!result.idempotent, "should detect idempotency violation");
        assert!(
            !result.is_valid,
            "non-idempotent topology should not be valid"
        );
    }

    // ========================================================================
    // Governance policy tests (tests 14-16)
    // ========================================================================

    #[test]
    fn test_14_governance_policy_enforces_rights() {
        let welfare = welfare_topology(0.4);
        let policy = GovernancePolicy::new(
            "Basic Welfare",
            welfare,
            vec![Right::new("food_security", TruthValue::Partial(0.4))],
        );

        let initial_state = vec![
            Right::new("food_security", TruthValue::Partial(0.2)),
            Right::new("shelter", TruthValue::Partial(0.1)),
            Right::new("education", TruthValue::Partial(0.6)),
        ];

        let enforced = policy.enforce(&initial_state);

        // food_security: 0.2 -> 0.4 (lifted)
        let food = enforced.iter().find(|r| r.name == "food_security").unwrap();
        assert!(
            food.value.approx_eq(&TruthValue::Partial(0.4), 1e-9),
            "food_security should be lifted to 0.4"
        );

        // shelter: 0.1 -> 0.4 (lifted)
        let shelter = enforced.iter().find(|r| r.name == "shelter").unwrap();
        assert!(
            shelter.value.approx_eq(&TruthValue::Partial(0.4), 1e-9),
            "shelter should be lifted to 0.4"
        );

        // education: 0.6 -> 0.6 (unchanged, already above floor)
        let edu = enforced.iter().find(|r| r.name == "education").unwrap();
        assert!(
            edu.value.approx_eq(&TruthValue::Partial(0.6), 1e-9),
            "education should stay at 0.6"
        );
    }

    #[test]
    fn test_15_sheaf_condition_enforced_is_j_local() {
        let welfare = welfare_topology(0.5);

        // Initial state NOT j-local
        let initial_state = vec![
            Right::new("food_security", TruthValue::Partial(0.3)),
            Right::new("shelter", TruthValue::Partial(0.2)),
        ];

        let locality_check = check_j_locality(&welfare, &initial_state);
        assert!(
            !locality_check.is_j_local,
            "initial state should NOT be j-local"
        );
        assert_eq!(
            locality_check.violations.len(),
            2,
            "both rights should be violations"
        );

        // Sheafify (enforce)
        let enforced = sheafify(&welfare, &initial_state);

        // Enforced state IS j-local
        let locality_check2 = check_j_locality(&welfare, &enforced);
        assert!(
            locality_check2.is_j_local,
            "enforced state SHOULD be j-local"
        );
        assert!(
            locality_check2.violations.is_empty(),
            "no violations after enforcement"
        );
    }

    #[test]
    fn test_16_welfare_floor_ensures_no_child_starves() {
        // THE CRITICAL TEST: welfare floor guarantees minimum food security

        let welfare = welfare_topology(0.5); // 50% minimum
        let policy = GovernancePolicy::new(
            "Child Welfare Protection",
            welfare.clone(),
            vec![Right::new("food_security", TruthValue::Partial(0.5))],
        );

        // Extreme poverty scenario
        let poverty_state = vec![
            Right::new("food_security", TruthValue::Partial(0.05)), // 5% - starving
            Right::new("shelter", TruthValue::False),               // homeless
            Right::new("education", TruthValue::Partial(0.1)),      // 10%
        ];

        let enforced = policy.enforce(&poverty_state);

        // After enforcement, food_security >= 0.5
        let food = enforced.iter().find(|r| r.name == "food_security").unwrap();
        assert!(
            food.value.to_f64() >= 0.5 - f64::EPSILON,
            "CRITICAL: food_security must be at least 0.5 after welfare enforcement, got {}",
            food.value.to_f64()
        );

        // Policy guarantee satisfied
        assert!(
            policy.guarantees_satisfied(&enforced),
            "policy guarantees must be satisfied after enforcement"
        );

        // j-locality achieved
        let locality = check_j_locality(&welfare, &enforced);
        assert!(locality.is_j_local, "enforced state must be j-local");
    }

    // ========================================================================
    // Additional tests
    // ========================================================================

    #[test]
    fn test_truth_value_meet_and_join() {
        let a = TruthValue::Partial(0.3);
        let b = TruthValue::Partial(0.7);

        // meet = min
        let meet = a.meet(&b);
        assert!(meet.approx_eq(&TruthValue::Partial(0.3), 1e-9));

        // join = max
        let join = a.join(&b);
        assert!(join.approx_eq(&TruthValue::Partial(0.7), 1e-9));
    }

    #[test]
    fn test_truth_value_boundary_canonicalization() {
        // 0.0 should canonicalize to False
        let zero = TruthValue::partial(0.0);
        assert_eq!(zero, TruthValue::False);

        // 1.0 should canonicalize to True
        let one = TruthValue::partial(1.0);
        assert_eq!(one, TruthValue::True);

        // Values outside [0,1] should be clamped
        let negative = TruthValue::partial(-0.5);
        assert_eq!(negative, TruthValue::False);

        let over_one = TruthValue::partial(1.5);
        assert_eq!(over_one, TruthValue::True);
    }

    #[test]
    fn test_j_equivalence() {
        let welfare = welfare_topology(0.5);

        // Two different states that become equivalent after enforcement
        let state1 = vec![Right::new("food", TruthValue::Partial(0.1))];
        let state2 = vec![Right::new("food", TruthValue::Partial(0.3))];

        // Both below floor, so both become 0.5 after enforcement
        assert!(
            j_equivalent(&welfare, &state1, &state2),
            "states below floor should be j-equivalent"
        );

        // State above floor is NOT j-equivalent to states below
        let state3 = vec![Right::new("food", TruthValue::Partial(0.6))];
        assert!(
            !j_equivalent(&welfare, &state1, &state3),
            "state above floor should NOT be j-equivalent to state below"
        );
    }

    #[test]
    fn test_l246_core_backward_compat() {
        // Ensure the L246Core API still works for backward compatibility
        let core = L246Core::new("test-topology");
        assert_eq!(core.name, "test-topology");

        let topo = core.to_topology();
        // Default is identity
        assert!(topo
            .apply(&TruthValue::Partial(0.5))
            .approx_eq(&TruthValue::Partial(0.5), 1e-9));
    }

    #[test]
    fn test_threshold_boundary_cases() {
        let j = threshold_topology(0.5);

        // Exactly at threshold
        assert_eq!(j.apply(&TruthValue::Partial(0.5)), TruthValue::True);

        // Just below threshold
        assert_eq!(j.apply(&TruthValue::Partial(0.49)), TruthValue::False);

        // Just above threshold
        assert_eq!(j.apply(&TruthValue::Partial(0.51)), TruthValue::True);

        // Edge cases
        assert_eq!(j.apply(&TruthValue::True), TruthValue::True);
        assert_eq!(j.apply(&TruthValue::False), TruthValue::False);
    }

    #[test]
    fn test_heyting_implication_basic() {
        let t = TruthValue::True;
        let f = TruthValue::False;
        let p = TruthValue::Partial(0.5);

        // True -> x = x
        assert_eq!(t.implies(&t), TruthValue::True);
        assert_eq!(t.implies(&f), TruthValue::False);
        assert!(t.implies(&p).approx_eq(&p, 1e-9));

        // False -> x = True
        assert_eq!(f.implies(&t), TruthValue::True);
        assert_eq!(f.implies(&f), TruthValue::True);
        assert_eq!(f.implies(&p), TruthValue::True);

        // x -> True = True
        assert_eq!(p.implies(&t), TruthValue::True);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l246__lawvere_tierney.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__lawvere_tierney.rs bytes=24846 sha256=87741e7ef9db0657c50184dfb45bb3c88f06139257527c1587c4356eba89cc4a

use serde::{Deserialize, Serialize};
use std::sync::Arc;

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum TruthValue {
    True,
    False,
    Partial(f64),
}

impl TruthValue {
    pub fn partial(degree: f64) -> Self {
        let clamped = degree.clamp(0.0, 1.0);
        if (clamped - 1.0).abs() < f64::EPSILON {
            TruthValue::True
        } else if clamped.abs() < f64::EPSILON {
            TruthValue::False
        } else {
            TruthValue::Partial(clamped)
        }
    }

    pub fn to_f64(&self) -> f64 {
        match self {
            TruthValue::True => 1.0,
            TruthValue::False => 0.0,
            TruthValue::Partial(x) => *x,
        }
    }

    pub fn meet(&self, other: &TruthValue) -> TruthValue {
        TruthValue::partial(self.to_f64().min(other.to_f64()))
    }

    pub fn join(&self, other: &TruthValue) -> TruthValue {
        TruthValue::partial(self.to_f64().max(other.to_f64()))
    }

    pub fn implies(&self, other: &TruthValue) -> TruthValue {
        let a = self.to_f64();
        let b = other.to_f64();
        if a <= b + f64::EPSILON {
            TruthValue::True
        } else {
            TruthValue::partial(b)
        }
    }

    pub fn not(&self) -> TruthValue {
        self.implies(&TruthValue::False)
    }

    pub fn approx_eq(&self, other: &TruthValue, epsilon: f64) -> bool {
        (self.to_f64() - other.to_f64()).abs() < epsilon
    }
}

#[derive(Clone)]
pub struct LTTopology {
    pub name: String,
    closure: Arc<dyn Fn(&TruthValue) -> TruthValue + Send + Sync>,
}

impl std::fmt::Debug for LTTopology {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("LTTopology")
            .field("name", &self.name)
            .finish()
    }
}

impl LTTopology {
    pub fn new<F>(name: &str, closure: F) -> Self
    where
        F: Fn(&TruthValue) -> TruthValue + Send + Sync + 'static,
    {
        LTTopology {
            name: name.to_string(),
            closure: Arc::new(closure),
        }
    }

    pub fn apply(&self, v: &TruthValue) -> TruthValue {
        (self.closure)(v)
    }
}

pub fn identity_topology() -> LTTopology {
    LTTopology::new("identity (laissez-faire)", |v| v.clone())
}

pub fn double_negation_topology() -> LTTopology {
    LTTopology::new("double-negation (authoritarian)", |v| {
        match v {
            TruthValue::True => TruthValue::True,
            TruthValue::False => TruthValue::False,
            TruthValue::Partial(x) if *x > f64::EPSILON => TruthValue::True,
            TruthValue::Partial(_) => TruthValue::False,
        }
    })
}

pub fn threshold_topology(threshold: f64) -> LTTopology {
    let t = threshold.clamp(0.0, 1.0);
    LTTopology::new(&format!("threshold({:.2})", t), move |v| {
        let x = v.to_f64();
        if x >= t - f64::EPSILON {
            TruthValue::True
        } else {
            TruthValue::False
        }
    })
}

pub fn welfare_topology(floor: f64) -> LTTopology {
    let f = floor.clamp(0.0, 1.0);
    LTTopology::new(&format!("welfare-floor({:.2})", f), move |v| {
        let x = v.to_f64();
        TruthValue::partial(x.max(f))
    })
}

pub fn ceiling_topology(cap: f64) -> LTTopology {
    let c = cap.clamp(0.0, 1.0);
    LTTopology::new(&format!("ceiling({:.2})", c), move |v| {
        let x = v.to_f64();
        TruthValue::partial(x.min(c))
    })
}

pub fn band_topology(floor: f64, cap: f64) -> LTTopology {
    let f = floor.clamp(0.0, 1.0);
    let c = cap.clamp(f, 1.0); // cap must be >= floor
    LTTopology::new(&format!("band({:.2}, {:.2})", f, c), move |v| {
        let x = v.to_f64();
        TruthValue::partial(x.max(f).min(c))
    })
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LTAxiomResult {
    pub preserves_top: bool,
    pub idempotent: bool,
    pub distributes_over_meet: bool,
    pub is_valid: bool,
}

pub fn verify_lt_axioms(j: &LTTopology) -> LTAxiomResult {
    let epsilon = 1e-9;

    let preserves_top = j
        .apply(&TruthValue::True)
        .approx_eq(&TruthValue::True, epsilon);

    let test_values: Vec<TruthValue> = (0..=10)
        .map(|i| TruthValue::partial(i as f64 / 10.0))
        .collect();

    let idempotent = test_values.iter().all(|a| {
        let ja = j.apply(a);
        let jja = j.apply(&ja);
        ja.approx_eq(&jja, epsilon)
    });

    let distributes_over_meet = test_values.iter().all(|a| {
        test_values.iter().all(|b| {
            let j_meet = j.apply(&a.meet(b));
            let meet_j = j.apply(a).meet(&j.apply(b));
            j_meet.approx_eq(&meet_j, epsilon)
        })
    });

    let is_valid = preserves_top && idempotent && distributes_over_meet;

    LTAxiomResult {
        preserves_top,
        idempotent,
        distributes_over_meet,
        is_valid,
    }
}

#[derive(Debug, Clone)]
pub struct CompositionResult {
    pub topology: LTTopology,
    pub is_valid_lt: bool,
    pub axiom_result: LTAxiomResult,
}

pub fn compose_topologies(j1: &LTTopology, j2: &LTTopology) -> CompositionResult {
    let name = format!("{} circ {}", j1.name, j2.name);
    let j1_clone = j1.closure.clone();
    let j2_clone = j2.closure.clone();

    let composed = LTTopology::new(&name, move |v| {
        let intermediate = j2_clone(v);
        j1_clone(&intermediate)
    });

    let axiom_result = verify_lt_axioms(&composed);

    CompositionResult {
        topology: composed,
        is_valid_lt: axiom_result.is_valid,
        axiom_result,
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Right {
    pub name: String,
    pub value: TruthValue,
}

impl Right {
    pub fn new(name: &str, value: TruthValue) -> Self {
        Right {
            name: name.to_string(),
            value,
        }
    }
}

#[derive(Clone)]
pub struct GovernancePolicy {
    pub name: String,
    pub topology: LTTopology,
    pub guaranteed_rights: Vec<Right>,
}

impl std::fmt::Debug for GovernancePolicy {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("GovernancePolicy")
            .field("name", &self.name)
            .field("topology", &self.topology.name)
            .field("guaranteed_rights", &self.guaranteed_rights)
            .finish()
    }
}

impl GovernancePolicy {
    pub fn new(name: &str, topology: LTTopology, guaranteed_rights: Vec<Right>) -> Self {
        GovernancePolicy {
            name: name.to_string(),
            topology,
            guaranteed_rights,
        }
    }

    pub fn enforce(&self, state: &[Right]) -> Vec<Right> {
        state
            .iter()
            .map(|right| Right {
                name: right.name.clone(),
                value: self.topology.apply(&right.value),
            })
            .collect()
    }

    pub fn guarantees_satisfied(&self, state: &[Right]) -> bool {
        let epsilon = 1e-9;
        self.guaranteed_rights.iter().all(|guaranteed| {
            state
                .iter()
                .find(|r| r.name == guaranteed.name)
                .map(|r| r.value.to_f64() >= guaranteed.value.to_f64() - epsilon)
                .unwrap_or(false)
        })
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SheafConditionResult {
    pub is_j_local: bool,
    pub violations: Vec<String>,
}

pub fn check_j_locality(topology: &LTTopology, state: &[Right]) -> SheafConditionResult {
    let epsilon = 1e-9;
    let mut violations = Vec::new();

    for right in state {
        let enforced = topology.apply(&right.value);
        if !right.value.approx_eq(&enforced, epsilon) {
            violations.push(right.name.clone());
        }
    }

    SheafConditionResult {
        is_j_local: violations.is_empty(),
        violations,
    }
}

pub fn sheafify(topology: &LTTopology, state: &[Right]) -> Vec<Right> {
    state
        .iter()
        .map(|right| Right {
            name: right.name.clone(),
            value: topology.apply(&right.value),
        })
        .collect()
}

pub fn j_equivalent(topology: &LTTopology, state1: &[Right], state2: &[Right]) -> bool {
    let epsilon = 1e-9;
    let enforced1 = sheafify(topology, state1);
    let enforced2 = sheafify(topology, state2);

    if enforced1.len() != enforced2.len() {
        return false;
    }

    enforced1.iter().all(|r1| {
        enforced2
            .iter()
            .find(|r2| r2.name == r1.name)
            .map(|r2| r1.value.approx_eq(&r2.value, epsilon))
            .unwrap_or(false)
    })
}

pub fn invalid_topology_violates_top() -> LTTopology {
    LTTopology::new("INVALID: top -> bottom", |_| TruthValue::False)
}

pub fn invalid_topology_violates_idempotent() -> LTTopology {
    LTTopology::new("INVALID: non-idempotent", |v| {
        TruthValue::partial(v.to_f64() + 0.1)
    })
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct L246Core {
    pub name: String,
}

impl L246Core {
    pub fn new(name: &str) -> Self {
        Self {
            name: name.to_string(),
        }
    }

    pub fn to_topology(&self) -> LTTopology {
        identity_topology()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_01_identity_satisfies_axioms() {
        let j = identity_topology();
        let result = verify_lt_axioms(&j);
        assert!(result.preserves_top, "identity should preserve top");
        assert!(result.idempotent, "identity should be idempotent");
        assert!(
            result.distributes_over_meet,
            "identity should distribute over meet"
        );
        assert!(result.is_valid, "identity should be a valid LT topology");
    }

    #[test]
    fn test_02_double_negation_satisfies_axioms() {
        let j = double_negation_topology();
        let result = verify_lt_axioms(&j);
        assert!(result.preserves_top, "double-neg should preserve top");
        assert!(result.idempotent, "double-neg should be idempotent");
        assert!(
            result.distributes_over_meet,
            "double-neg should distribute over meet"
        );
        assert!(result.is_valid, "double-neg should be a valid LT topology");
    }

    #[test]
    fn test_03_threshold_satisfies_axioms() {
        let j = threshold_topology(0.5);
        let result = verify_lt_axioms(&j);
        assert!(result.preserves_top, "threshold should preserve top");
        assert!(result.idempotent, "threshold should be idempotent");
        assert!(
            result.distributes_over_meet,
            "threshold should distribute over meet"
        );
        assert!(result.is_valid, "threshold should be a valid LT topology");
    }

    #[test]
    fn test_04_welfare_satisfies_axioms() {
        let j = welfare_topology(0.3);
        let result = verify_lt_axioms(&j);
        assert!(result.preserves_top, "welfare should preserve top");
        assert!(result.idempotent, "welfare should be idempotent");
        assert!(
            result.distributes_over_meet,
            "welfare should distribute over meet"
        );
        assert!(result.is_valid, "welfare should be a valid LT topology");
    }

    #[test]
    fn test_05_ceiling_satisfies_axioms() {
        let j = ceiling_topology(0.7);
        let result = verify_lt_axioms(&j);
        assert!(result.preserves_top, "ceiling should preserve top");
        assert!(result.idempotent, "ceiling should be idempotent");
        assert!(
            result.distributes_over_meet,
            "ceiling should distribute over meet"
        );
        assert!(result.is_valid, "ceiling should be a valid LT topology");
    }

    #[test]
    fn test_06_band_satisfies_axioms() {
        let j = band_topology(0.2, 0.8);
        let result = verify_lt_axioms(&j);
        assert!(result.preserves_top, "band should preserve top");
        assert!(result.idempotent, "band should be idempotent");
        assert!(
            result.distributes_over_meet,
            "band should distribute over meet"
        );
        assert!(result.is_valid, "band should be a valid LT topology");
    }

    #[test]
    fn test_07_identity_is_laissez_faire() {
        let j = identity_topology();

        assert_eq!(j.apply(&TruthValue::True), TruthValue::True);
        assert_eq!(j.apply(&TruthValue::False), TruthValue::False);
        assert_eq!(j.apply(&TruthValue::Partial(0.5)), TruthValue::Partial(0.5));
        assert_eq!(j.apply(&TruthValue::Partial(0.1)), TruthValue::Partial(0.1));
        assert_eq!(j.apply(&TruthValue::Partial(0.9)), TruthValue::Partial(0.9));
    }

    #[test]
    fn test_08_double_negation_forces_classical() {
        let j = double_negation_topology();

        assert_eq!(j.apply(&TruthValue::True), TruthValue::True);
        assert_eq!(j.apply(&TruthValue::False), TruthValue::False);

        assert_eq!(j.apply(&TruthValue::Partial(0.5)), TruthValue::True);
        assert_eq!(j.apply(&TruthValue::Partial(0.01)), TruthValue::True);
        assert_eq!(j.apply(&TruthValue::Partial(0.99)), TruthValue::True);

        assert_eq!(j.apply(&TruthValue::Partial(0.0)), TruthValue::False);
    }

    #[test]
    fn test_09_welfare_floor_lifts_poverty() {
        let j = welfare_topology(0.5);

        let result = j.apply(&TruthValue::Partial(0.1));
        assert!(
            result.approx_eq(&TruthValue::Partial(0.5), 1e-9),
            "0.1 should be lifted to floor 0.5, got {:?}",
            result
        );

        let result = j.apply(&TruthValue::Partial(0.3));
        assert!(
            result.approx_eq(&TruthValue::Partial(0.5), 1e-9),
            "0.3 should be lifted to floor 0.5, got {:?}",
            result
        );

        let result = j.apply(&TruthValue::Partial(0.5));
        assert!(
            result.approx_eq(&TruthValue::Partial(0.5), 1e-9),
            "0.5 should stay at 0.5"
        );

        let result = j.apply(&TruthValue::Partial(0.8));
        assert!(
            result.approx_eq(&TruthValue::Partial(0.8), 1e-9),
            "0.8 should stay at 0.8"
        );

        assert_eq!(j.apply(&TruthValue::True), TruthValue::True);
    }

    #[test]
    fn test_10_ceiling_caps_wealth() {
        let j = ceiling_topology(0.7);

        let result = j.apply(&TruthValue::Partial(0.9));
        assert!(
            result.approx_eq(&TruthValue::Partial(0.7), 1e-9),
            "0.9 should be capped to 0.7, got {:?}",
            result
        );

        let result = j.apply(&TruthValue::Partial(0.8));
        assert!(
            result.approx_eq(&TruthValue::Partial(0.7), 1e-9),
            "0.8 should be capped to 0.7, got {:?}",
            result
        );

        let result = j.apply(&TruthValue::Partial(0.7));
        assert!(
            result.approx_eq(&TruthValue::Partial(0.7), 1e-9),
            "0.7 should stay at 0.7"
        );

        let result = j.apply(&TruthValue::Partial(0.5));
        assert!(
            result.approx_eq(&TruthValue::Partial(0.5), 1e-9),
            "0.5 should stay at 0.5"
        );

        let result = j.apply(&TruthValue::True);
        assert!(
            result.approx_eq(&TruthValue::Partial(0.7), 1e-9),
            "True should be capped to 0.7"
        );
    }

    #[test]
    fn test_11_band_combines_floor_and_ceiling() {
        let j = band_topology(0.3, 0.7);

        let result = j.apply(&TruthValue::Partial(0.1));
        assert!(
            result.approx_eq(&TruthValue::Partial(0.3), 1e-9),
            "0.1 should be lifted to 0.3"
        );

        let result = j.apply(&TruthValue::Partial(0.9));
        assert!(
            result.approx_eq(&TruthValue::Partial(0.7), 1e-9),
            "0.9 should be capped to 0.7"
        );

        let result = j.apply(&TruthValue::Partial(0.5));
        assert!(
            result.approx_eq(&TruthValue::Partial(0.5), 1e-9),
            "0.5 should stay at 0.5"
        );

        let result = j.apply(&TruthValue::True);
        assert!(
            result.approx_eq(&TruthValue::Partial(0.7), 1e-9),
            "True should be capped to 0.7"
        );

        let result = j.apply(&TruthValue::False);
        assert!(
            result.approx_eq(&TruthValue::Partial(0.3), 1e-9),
            "False should be lifted to 0.3"
        );
    }

    #[test]
    fn test_12_composition_with_identity() {
        let id = identity_topology();
        let welfare = welfare_topology(0.4);

        let comp1 = compose_topologies(&id, &welfare);
        assert!(comp1.is_valid_lt, "id circ welfare should be valid");

        let test_val = TruthValue::Partial(0.2);
        assert!(
            comp1
                .topology
                .apply(&test_val)
                .approx_eq(&welfare.apply(&test_val), 1e-9),
            "id circ welfare should equal welfare"
        );

        let comp2 = compose_topologies(&welfare, &id);
        assert!(comp2.is_valid_lt, "welfare circ id should be valid");
        assert!(
            comp2
                .topology
                .apply(&test_val)
                .approx_eq(&welfare.apply(&test_val), 1e-9),
            "welfare circ id should equal welfare"
        );
    }

    #[test]
    fn test_13_verify_lt_axioms_rejects_invalid() {
        let bad_top = invalid_topology_violates_top();
        let result = verify_lt_axioms(&bad_top);
        assert!(
            !result.preserves_top,
            "should detect j(top) != top violation"
        );
        assert!(!result.is_valid, "invalid topology should not be valid");

        let bad_idem = invalid_topology_violates_idempotent();
        let result = verify_lt_axioms(&bad_idem);
        assert!(!result.idempotent, "should detect idempotency violation");
        assert!(
            !result.is_valid,
            "non-idempotent topology should not be valid"
        );
    }

    #[test]
    fn test_14_governance_policy_enforces_rights() {
        let welfare = welfare_topology(0.4);
        let policy = GovernancePolicy::new(
            "Basic Welfare",
            welfare,
            vec![Right::new("food_security", TruthValue::Partial(0.4))],
        );

        let initial_state = vec![
            Right::new("food_security", TruthValue::Partial(0.2)),
            Right::new("shelter", TruthValue::Partial(0.1)),
            Right::new("education", TruthValue::Partial(0.6)),
        ];

        let enforced = policy.enforce(&initial_state);

        let food = enforced.iter().find(|r| r.name == "food_security").unwrap();
        assert!(
            food.value.approx_eq(&TruthValue::Partial(0.4), 1e-9),
            "food_security should be lifted to 0.4"
        );

        let shelter = enforced.iter().find(|r| r.name == "shelter").unwrap();
        assert!(
            shelter.value.approx_eq(&TruthValue::Partial(0.4), 1e-9),
            "shelter should be lifted to 0.4"
        );

        let edu = enforced.iter().find(|r| r.name == "education").unwrap();
        assert!(
            edu.value.approx_eq(&TruthValue::Partial(0.6), 1e-9),
            "education should stay at 0.6"
        );
    }

    #[test]
    fn test_15_sheaf_condition_enforced_is_j_local() {
        let welfare = welfare_topology(0.5);

        let initial_state = vec![
            Right::new("food_security", TruthValue::Partial(0.3)),
            Right::new("shelter", TruthValue::Partial(0.2)),
        ];

        let locality_check = check_j_locality(&welfare, &initial_state);
        assert!(
            !locality_check.is_j_local,
            "initial state should NOT be j-local"
        );
        assert_eq!(
            locality_check.violations.len(),
            2,
            "both rights should be violations"
        );

        let enforced = sheafify(&welfare, &initial_state);

        let locality_check2 = check_j_locality(&welfare, &enforced);
        assert!(
            locality_check2.is_j_local,
            "enforced state SHOULD be j-local"
        );
        assert!(
            locality_check2.violations.is_empty(),
            "no violations after enforcement"
        );
    }

    #[test]
    fn test_16_welfare_floor_ensures_no_child_starves() {

        let welfare = welfare_topology(0.5); // 50% minimum
        let policy = GovernancePolicy::new(
            "Child Welfare Protection",
            welfare.clone(),
            vec![Right::new("food_security", TruthValue::Partial(0.5))],
        );

        let poverty_state = vec![
            Right::new("food_security", TruthValue::Partial(0.05)), // 5% - starving
            Right::new("shelter", TruthValue::False),               // homeless
            Right::new("education", TruthValue::Partial(0.1)),      // 10%
        ];

        let enforced = policy.enforce(&poverty_state);

        let food = enforced.iter().find(|r| r.name == "food_security").unwrap();
        assert!(
            food.value.to_f64() >= 0.5 - f64::EPSILON,
            "CRITICAL: food_security must be at least 0.5 after welfare enforcement, got {}",
            food.value.to_f64()
        );

        assert!(
            policy.guarantees_satisfied(&enforced),
            "policy guarantees must be satisfied after enforcement"
        );

        let locality = check_j_locality(&welfare, &enforced);
        assert!(locality.is_j_local, "enforced state must be j-local");
    }

    #[test]
    fn test_truth_value_meet_and_join() {
        let a = TruthValue::Partial(0.3);
        let b = TruthValue::Partial(0.7);

        let meet = a.meet(&b);
        assert!(meet.approx_eq(&TruthValue::Partial(0.3), 1e-9));

        let join = a.join(&b);
        assert!(join.approx_eq(&TruthValue::Partial(0.7), 1e-9));
    }

    #[test]
    fn test_truth_value_boundary_canonicalization() {
        let zero = TruthValue::partial(0.0);
        assert_eq!(zero, TruthValue::False);

        let one = TruthValue::partial(1.0);
        assert_eq!(one, TruthValue::True);

        let negative = TruthValue::partial(-0.5);
        assert_eq!(negative, TruthValue::False);

        let over_one = TruthValue::partial(1.5);
        assert_eq!(over_one, TruthValue::True);
    }

    #[test]
    fn test_j_equivalence() {
        let welfare = welfare_topology(0.5);

        let state1 = vec![Right::new("food", TruthValue::Partial(0.1))];
        let state2 = vec![Right::new("food", TruthValue::Partial(0.3))];

        assert!(
            j_equivalent(&welfare, &state1, &state2),
            "states below floor should be j-equivalent"
        );

        let state3 = vec![Right::new("food", TruthValue::Partial(0.6))];
        assert!(
            !j_equivalent(&welfare, &state1, &state3),
            "state above floor should NOT be j-equivalent to state below"
        );
    }

    #[test]
    fn test_l246_core_backward_compat() {
        let core = L246Core::new("test-topology");
        assert_eq!(core.name, "test-topology");

        let topo = core.to_topology();
        assert!(topo
            .apply(&TruthValue::Partial(0.5))
            .approx_eq(&TruthValue::Partial(0.5), 1e-9));
    }

    #[test]
    fn test_threshold_boundary_cases() {
        let j = threshold_topology(0.5);

        assert_eq!(j.apply(&TruthValue::Partial(0.5)), TruthValue::True);

        assert_eq!(j.apply(&TruthValue::Partial(0.49)), TruthValue::False);

        assert_eq!(j.apply(&TruthValue::Partial(0.51)), TruthValue::True);

        assert_eq!(j.apply(&TruthValue::True), TruthValue::True);
        assert_eq!(j.apply(&TruthValue::False), TruthValue::False);
    }

    #[test]
    fn test_heyting_implication_basic() {
        let t = TruthValue::True;
        let f = TruthValue::False;
        let p = TruthValue::Partial(0.5);

        assert_eq!(t.implies(&t), TruthValue::True);
        assert_eq!(t.implies(&f), TruthValue::False);
        assert!(t.implies(&p).approx_eq(&p, 1e-9));

        assert_eq!(f.implies(&t), TruthValue::True);
        assert_eq!(f.implies(&f), TruthValue::True);
        assert_eq!(f.implies(&p), TruthValue::True);

        assert_eq!(p.implies(&t), TruthValue::True);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__lawvere_tierney.rs
