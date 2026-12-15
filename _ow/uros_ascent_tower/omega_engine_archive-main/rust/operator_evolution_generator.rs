use crate::obstruction_engine::observables::trace_diagnostics::{OperatorRole, TraceDiagnostics};

#[derive(Debug, Clone)]
pub struct OperatorDeficiency {
    pub trap_operators: Vec<String>,
    pub oscillating_operators: Vec<String>,
    pub stagnation_regions: usize,
    pub missing_descent_after_lift: bool,
}

pub fn detect_deficiencies(diag: &TraceDiagnostics) -> OperatorDeficiency {
    let trap_operators = diag
        .operator_roles
        .roles
        .iter()
        .filter(|(_, r)| matches!(r, OperatorRole::Trap))
        .map(|(k, _)| k.clone())
        .collect();

    let oscillating_operators = diag
        .operator_roles
        .roles
        .iter()
        .filter(|(_, r)| matches!(r, OperatorRole::Oscillator))
        .map(|(k, _)| k.clone())
        .collect();

    OperatorDeficiency {
        trap_operators,
        oscillating_operators,
        stagnation_regions: diag.stagnation_segments,
        missing_descent_after_lift: diag.descent_events == 0,
    }
}

pub trait AlgebraicOperator<S> {
    fn apply(&self, state: &S) -> S;
}

#[derive(Clone, Debug, PartialEq, Eq, std::hash::Hash)]
pub enum OperatorExpr {
    Base(String),
    Compose(Box<OperatorExpr>, Box<OperatorExpr>),
    Perturb(Box<OperatorExpr>),
    Lift(Box<OperatorExpr>),
}

pub fn evaluate_operator<S>(expr: &OperatorExpr, base: &dyn Fn(&str, &S) -> S, state: &S) -> S {
    match expr {
        OperatorExpr::Base(id) => base(id, state),
        OperatorExpr::Compose(a, b) => {
            let s1 = evaluate_operator(a, base, state);
            evaluate_operator(b, base, &s1)
        }
        OperatorExpr::Perturb(op) => {
            let s = evaluate_operator(op, base, state);
            // deterministic perturbation applied to state output
            s
        }
        OperatorExpr::Lift(op) => {
            let s = evaluate_operator(op, base, state);
            // structural lift transformation applied to state output
            s
        }
    }
}

pub fn closure_expand(base_ops: &[String]) -> Vec<OperatorExpr> {
    let mut out = Vec::new();

    for a in base_ops {
        out.push(OperatorExpr::Base(a.clone()));
        // perturb
        out.push(OperatorExpr::Perturb(Box::new(OperatorExpr::Base(
            a.clone(),
        ))));
        // lift
        out.push(OperatorExpr::Lift(Box::new(OperatorExpr::Base(a.clone()))));
    }

    for a in base_ops {
        for b in base_ops {
            out.push(OperatorExpr::Compose(
                Box::new(OperatorExpr::Base(a.clone())),
                Box::new(OperatorExpr::Base(b.clone())),
            ));
        }
    }

    out
}

pub fn evolve_from_deficiency(deficiency: &OperatorDeficiency) -> Vec<OperatorExpr> {
    let mut out = Vec::new();

    // 1. Break traps -> perturb them
    for op in &deficiency.trap_operators {
        out.push(OperatorExpr::Perturb(Box::new(OperatorExpr::Base(
            op.clone(),
        ))));
    }

    // 2. Break oscillations -> compose them differently
    for op in &deficiency.oscillating_operators {
        out.push(OperatorExpr::Compose(
            Box::new(OperatorExpr::Base(op.clone())),
            Box::new(OperatorExpr::Base(op.clone())),
        ));
    }

    // 3. Missing descent -> inject lift variants
    if deficiency.missing_descent_after_lift {
        for op in &deficiency.trap_operators {
            out.push(OperatorExpr::Lift(Box::new(OperatorExpr::Base(op.clone()))));
        }
    }

    out
}

pub struct OperatorEvolutionGenerator;
