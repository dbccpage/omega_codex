use std::collections::HashMap;

// 1. Lawful Rust traits
pub trait NemotronTransform<S> {
    fn id(&self) -> &'static str;
    fn semantic_roles(&self) -> &'static [&'static str];
    fn apply(&self, input: &S) -> Vec<S>;
}

#[derive(Debug, Clone)]
pub struct OperatorSpec {
    pub id: &'static str,
    pub name: &'static str,
    pub semantic_roles: &'static [&'static str],
    pub inverse_of: Option<&'static str>,
    pub reversible: bool,
}

// 2. Inverse registry
#[derive(Debug, Default)]
pub struct InverseRegistry {
    inverse: HashMap<&'static str, &'static str>,
}

impl InverseRegistry {
    pub fn new(specs: &[OperatorSpec]) -> Self {
        let mut inverse = HashMap::new();

        for spec in specs {
            if let Some(inv) = spec.inverse_of {
                inverse.insert(spec.id, inv);
                inverse.insert(inv, spec.id);
            }
        }

        Self { inverse }
    }

    pub fn inverse_of(&self, id: &str) -> Option<&'static str> {
        self.inverse.get(id).copied()
    }
}

// 3. DAG planner using semantic roles
#[derive(Debug, Clone)]
pub struct PlanNode {
    pub operator_id: &'static str,
    pub depth: usize,
    pub roles: Vec<&'static str>,
}

#[derive(Debug, Clone)]
pub struct OperatorPlan {
    pub nodes: Vec<PlanNode>,
}

#[derive(Debug, Clone)]
pub struct PlannerQuery {
    pub required_roles: Vec<&'static str>,
    pub max_depth: usize,
}

pub struct SemanticDagPlanner {
    specs: Vec<OperatorSpec>,
}

impl SemanticDagPlanner {
    pub fn new(specs: &[OperatorSpec]) -> Self {
        Self {
            specs: specs.to_vec(),
        }
    }

    pub fn propose_plans(&self, query: PlannerQuery) -> Vec<OperatorPlan> {
        let mut plans = Vec::new();
        let mut current = Vec::new();

        self.expand(&query, 0, &mut current, &mut plans);

        plans
    }

    fn expand(
        &self,
        query: &PlannerQuery,
        depth: usize,
        current: &mut Vec<PlanNode>,
        plans: &mut Vec<OperatorPlan>,
    ) {
        if depth >= query.max_depth {
            plans.push(OperatorPlan {
                nodes: current.clone(),
            });
            return;
        }

        for spec in &self.specs {
            if overlaps(&query.required_roles, spec.semantic_roles) {
                current.push(PlanNode {
                    operator_id: spec.id,
                    depth,
                    roles: spec.semantic_roles.to_vec(),
                });

                self.expand(query, depth + 1, current, plans);

                current.pop();
            }
        }
    }
}

fn overlaps(required: &[&str], roles: &[&str]) -> bool {
    required.iter().any(|r| roles.iter().any(|x| *x == *r))
}
