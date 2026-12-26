//! A transactional finite transition planner. A plan is previewed against the
//! declared model and is committed only as a receipt. Refusals return the
//! initial state, so a partial preview cannot become an unrecorded mutation.

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Action {
    pub cost: usize,
}

pub struct Model {
    pub actions: Vec<Action>,
    /// `transitions[state][action]` is the declared successor, if the action is supported.
    pub transitions: Vec<Vec<Option<usize>>>,
    pub safe: Vec<bool>,
    /// The finite belief-game goal, represented on the declared state carrier.
    pub goal: Vec<bool>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RefusalReason {
    InitialUnsafe,
    UnknownAction,
    UnsupportedAction,
    BudgetExceeded,
    InvariantRejected,
    GoalNotReached,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Receipt {
    pub initial: usize,
    pub final_state: usize,
    pub actions: Vec<usize>,
    pub spent: usize,
    pub budget: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Decision {
    Accepted(Receipt),
    Refused {
        reason: RefusalReason,
        returned: usize,
    },
}

fn refuse(reason: RefusalReason, initial: usize) -> Decision {
    Decision::Refused {
        reason,
        returned: initial,
    }
}

fn declared_state(model: &Model, state: usize) -> bool {
    state < model.transitions.len() && state < model.safe.len() && state < model.goal.len()
}

/// Preview then certify a finite plan. All resource accounting and invariant
/// checks happen before an `Accepted` receipt is returned.
pub fn plan(model: &Model, initial: usize, budget: usize, actions: &[usize]) -> Decision {
    if !declared_state(model, initial) || !model.safe[initial] {
        return refuse(RefusalReason::InitialUnsafe, initial);
    }
    let mut current = initial;
    let mut spent = 0usize;
    for &action in actions {
        let Some(specification) = model.actions.get(action) else {
            return refuse(RefusalReason::UnknownAction, initial);
        };
        let Some(next) = model.transitions[current].get(action).copied().flatten() else {
            return refuse(RefusalReason::UnsupportedAction, initial);
        };
        let Some(next_spent) = spent.checked_add(specification.cost) else {
            return refuse(RefusalReason::BudgetExceeded, initial);
        };
        if next_spent > budget {
            return refuse(RefusalReason::BudgetExceeded, initial);
        }
        if !declared_state(model, next) || !model.safe[next] {
            return refuse(RefusalReason::InvariantRejected, initial);
        }
        current = next;
        spent = next_spent;
    }
    if !model.goal[current] {
        return refuse(RefusalReason::GoalNotReached, initial);
    }
    Decision::Accepted(Receipt {
        initial,
        final_state: current,
        actions: actions.to_vec(),
        spent,
        budget,
    })
}

/// Independently replay every receipt field against the model. A forged or
/// stale receipt is rejected rather than treated as a plan.
pub fn verify_receipt(model: &Model, receipt: &Receipt) -> bool {
    matches!(
        plan(model, receipt.initial, receipt.budget, &receipt.actions),
        Decision::Accepted(replayed) if replayed == *receipt
    )
}
