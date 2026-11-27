use inquiry_boundary::certified_guarded_transition_planner::{
    plan, verify_receipt, Action, Decision, Model, Receipt, RefusalReason,
};

fn model() -> Model {
    Model {
        actions: vec![Action { cost: 1 }, Action { cost: 2 }],
        transitions: vec![
            vec![Some(1), None],
            vec![Some(1), Some(2)],
            vec![Some(2), Some(2)],
        ],
        safe: vec![true, true, true],
        goal: vec![false, false, true],
    }
}

#[test]
fn accepted_plan_has_a_replayable_guarded_receipt() {
    let model = model();
    let decision = plan(&model, 0, 3, &[0, 1]);
    let Decision::Accepted(receipt) = decision else {
        panic!("expected acceptance")
    };
    assert_eq!(receipt.final_state, 2);
    assert_eq!(receipt.spent, 3);
    assert!(verify_receipt(&model, &receipt));
}

#[test]
fn budget_refusal_is_transactional_after_a_valid_preview_prefix() {
    let model = model();
    assert_eq!(
        plan(&model, 0, 2, &[0, 1]),
        Decision::Refused {
            reason: RefusalReason::BudgetExceeded,
            returned: 0,
        }
    );
}

#[test]
fn invariant_goal_and_support_failures_return_the_initial_state() {
    let mut unsafe_model = model();
    unsafe_model.safe[2] = false;
    assert_eq!(
        plan(&unsafe_model, 0, 3, &[0, 1]),
        Decision::Refused {
            reason: RefusalReason::InvariantRejected,
            returned: 0,
        }
    );
    let mut no_goal = model();
    no_goal.goal[2] = false;
    assert_eq!(
        plan(&no_goal, 0, 3, &[0, 1]),
        Decision::Refused {
            reason: RefusalReason::GoalNotReached,
            returned: 0,
        }
    );
    assert_eq!(
        plan(&model(), 0, 3, &[1]),
        Decision::Refused {
            reason: RefusalReason::UnsupportedAction,
            returned: 0,
        }
    );
}

#[test]
fn initial_and_unknown_action_refusals_are_typed() {
    let mut unsafe_model = model();
    unsafe_model.safe[0] = false;
    assert_eq!(
        plan(&unsafe_model, 0, 3, &[]),
        Decision::Refused {
            reason: RefusalReason::InitialUnsafe,
            returned: 0,
        }
    );
    assert_eq!(
        plan(&model(), 0, 3, &[9]),
        Decision::Refused {
            reason: RefusalReason::UnknownAction,
            returned: 0,
        }
    );
}

#[test]
fn forged_receipt_is_rejected() {
    let model = model();
    let forged = Receipt {
        initial: 0,
        final_state: 2,
        actions: vec![0, 1],
        spent: 0,
        budget: 3,
    };
    assert!(!verify_receipt(&model, &forged));
}
