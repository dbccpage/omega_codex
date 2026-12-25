//! The council relational projection (omega_contracts/council_relations.v1.yaml) as seen by the
//! surviving BCNF compiler. build.rs of omega_contracts cannot call auto_p (dependency cycle), so it
//! uses the FD kernel auto_p calls; this test pins that auto_p reaches the same verdicts on the
//! members/roles split. AuthorityEffect: None.
//!
//! Attributes: A = member_id, B = council_id, C = role, D = voting_weight.
//! Functional dependencies: A -> B C D; B C -> A; C -> D.

use auto_p::compiler::sql_normal_form::compile_sql_normal_form;

fn source(component_one: &str, component_two: &str) -> String {
    format!(
        r#"contract WdpBcnfSetTextV1 where
    obligation identity : nf_classical_bcnf v0
    obligation sql_profile : sqlite_strict_text_set_v1
    obligation reconstruction_target : original_source_value
    obligation protected_query : all_rows
    obligation preservation : lossless_join
    obligation heading : A B C D
    obligation fd_one : A -> B C D
    obligation fd_two : B C -> A
    obligation fd_three : C -> D
    obligation component_one : {component_one}
    obligation component_two : {component_two}
    obligation decision_budget : 100000
"#
    )
}

fn rows() -> Vec<Vec<String>> {
    let row = |a: &str, b: &str, c: &str, d: &str| vec![a.into(), b.into(), c.into(), d.into()];
    vec![
        row("1_procurator", "1", "procurator", "1.0"),
        row("1_secretary", "1", "secretary", "1.0"),
        row("2_procurator", "2", "procurator", "1.0"),
        row("2_observer", "2", "observer", "0.0"),
    ]
}

#[test]
fn members_roles_split_is_accepted_as_lossless_bcnf() {
    let artifact = compile_sql_normal_form(&source("A B C", "C D"), &rows()).expect("members/roles split");
    assert!(artifact.report.component_bcnf_violations.iter().all(|v| v.is_empty()));
    assert!(artifact.report.determined_component.is_some());
}

#[test]
fn keeping_voting_weight_in_members_is_refused_as_a_non_superkey_determinant() {
    let err = compile_sql_normal_form(&source("A B C D", "C D"), &rows()).unwrap_err();
    assert_eq!(err, "RejectNonSuperkeyDeterminant");
}
