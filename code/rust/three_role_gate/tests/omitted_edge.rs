use tfqm_three_role_gate::omitted_edge::*;

fn triple(ab: Req, bc: Req, ca: Req) -> ReqTriple {
    ReqTriple { ab, bc, ca }
}

#[test]
fn eight_requirement_configs_follow_xor() {
    let expected = [
        (triple(Req::Agree, Req::Agree, Req::Agree), true),
        (triple(Req::Agree, Req::Agree, Req::Differ), false),
        (triple(Req::Agree, Req::Differ, Req::Agree), false),
        (triple(Req::Agree, Req::Differ, Req::Differ), true),
        (triple(Req::Differ, Req::Agree, Req::Agree), false),
        (triple(Req::Differ, Req::Agree, Req::Differ), true),
        (triple(Req::Differ, Req::Differ, Req::Agree), true),
        (triple(Req::Differ, Req::Differ, Req::Differ), false),
    ];
    let configs = all_configs();
    assert_eq!(configs.len(), expected.len());
    for (triple, satisfiable) in expected {
        assert_eq!(configs.iter().filter(|got| **got == triple).count(), 1);
        assert_eq!(joint_satisfiable(triple), satisfiable);
    }
}

#[test]
fn named_cases_share_a_summary_until_ca_returns() {
    assert!(all_hold(CASE_AGREE, MARKS_000));
    assert!(joint_satisfiable(CASE_AGREE));
    assert!(holds(Req::Agree, true, true));
    assert!(!holds(Req::Agree, true, false));
    assert!(holds(Req::Differ, false, true));
    assert!(!holds(Req::Differ, false, false));
    assert!(!joint_satisfiable(CASE_DIFFER));
    assert_eq!(summary(CASE_AGREE), summary(CASE_DIFFER));
    assert_ne!(CASE_AGREE.ca, CASE_DIFFER.ca);
    let accounts = accounts_000_with_correction();
    assert_eq!(accounts[2].correction, Some(true));
    assert_eq!(summary(CASE_DIFFER).ab, Req::Agree);
    assert_eq!(summary(CASE_DIFFER).bc, Req::Agree);
}

#[test]
fn xor_is_enough_for_one_triangle_and_not_for_two() {
    assert_eq!(NEW_OPERATION_KINDS, 0);
    assert_eq!(NEW_GLYPHS, 0);
    let same = TwoCycles {
        left: CASE_AGREE,
        right: CASE_AGREE,
    };
    let right_only = TwoCycles {
        left: CASE_AGREE,
        right: CASE_DIFFER,
    };
    let left_only = TwoCycles {
        left: CASE_DIFFER,
        right: CASE_AGREE,
    };
    assert!(!parity(same.left));
    assert!(!parity(right_only.left));
    assert!(!parity(same.right));
    assert!(parity(right_only.right));
    assert!(parity(left_only.left));
    assert!(!parity(left_only.right));
    assert_eq!(LANGUAGE, "binary marks, pairwise agree/differ, XOR");
    assert_eq!(TASK, "decide whether the swarm may act");
    assert_eq!(COST, "one omitted bit");
}
