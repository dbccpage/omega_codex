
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
