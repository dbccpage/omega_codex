//! Learning-loop falsifiers. Run with `--features bench-test-rule`.
//! AuthorityEffect: None.
mod common;
use common::{committed_test, frozen, keys, perfect, single_test};
use omega_epistemic_immune_system::anti_skill::{AntiSkillSpecV2, FailureClass};
use omega_epistemic_immune_system::thymus::ThymusVerdict;
use omega_woland_bench::answer::Relation;
use omega_woland_bench::learn::{select_from, self_panel, BenchFormulary, OperandText, WarmLearner, ADMISSION_ISSUER, PRODUCER_ID};
use omega_woland_bench::ledger::LedgerKind;
use omega_woland_bench::manifest::{load_manifest, Arm, TestKind};
use omega_woland_bench::model_port::{Envelope, ScriptReply, ScriptedPort};
use omega_woland_bench::runner::{NoHooks, Runner};

/// Reads every flipped pair as same, unless an operand is in the prompt.
fn misreader(dir: &std::path::Path) -> ScriptedPort {
    let k = keys(dir);
    ScriptedPort::new(Box::new(move |e: &Envelope| {
        let mut a = perfect(&k[&e.task_id], true);
        if !e.prompt.contains("<<operand id=") {
            if let Some(c) = a.carrier.as_mut() {
                for edge in &mut c.edges {
                    edge.relation = Relation::Same;
                }
            }
        }
        Some(ScriptReply::answer(serde_json::to_string(&a).expect("json")))
    }))
}

fn learner(dir: &std::path::Path, signed: bool) -> WarmLearner {
    let (m, _) = load_manifest(dir).expect("manifest");
    let f = if signed { BenchFormulary::with_rule_digest_for_test(&m.admission_rule_sha256) } else { BenchFormulary::new() };
    WarmLearner::new(&m, f).expect("learner")
}

#[test]
fn every_learning_act_is_a_ledger_record_and_operands_reach_later_prompts() {
    let dir = frozen("learn", &committed_test(51, "T5", 8));
    let mut l = learner(&dir, true);
    let mut r = Runner::open(&dir, "run-a", misreader(&dir)).expect("open");
    r.run_test("T5", &mut l).expect("run");
    let count = |k| r.ledger().of_kind(k).count();
    assert!(count(LedgerKind::Candidate) >= 1);
    assert!(count(LedgerKind::Screen) >= 1);
    let admitted: Vec<_> = r.ledger().of_kind(LedgerKind::Admission).filter(|e| e.body["admitted"] == true).collect();
    assert_eq!(admitted.len(), 1, "one misread, one operand; a duplicate is not re-admitted");
    assert_eq!(admitted[0].body["receipt"]["admitted_by"], ADMISSION_ISSUER);
    assert_eq!(count(LedgerKind::PromptFamilyStep), 1);
    for kind in [LedgerKind::Candidate, LedgerKind::Screen, LedgerKind::Admission, LedgerKind::PromptFamilyStep] {
        assert!(r.ledger().of_kind(kind).all(|e| e.body["authority_effect"] == "None"));
    }
    assert!(r.port().calls().iter().any(|c| c.user.contains("<<operand id=op-")));
    assert!(l.formulary().admitted()[0].text.contains("antiferromagnetically"), "cue names the misread word");
    let grades: Vec<String> = r.ledger().of_kind(LedgerKind::Grade).filter(|e| e.body["arm"] == "WWarm")
        .map(|e| e.body["grade"].as_str().unwrap().to_string()).collect();
    assert_ne!(grades.first().map(String::as_str), Some("CORRECT_WITNESSED"));
    assert_eq!(grades.last().map(String::as_str), Some("CORRECT_WITNESSED"), "{grades:?}");
}

#[test]
fn admission_refused_without_signed_rule() {
    // The shipped formulary pins the committed rule; a manifest frozen with
    // any other rule bytes (here the rule without its approval) admits nothing.
    let unsigned = String::from_utf8(common::RULE_A.to_vec()).unwrap();
    let start = unsigned.find("\"approval\":").unwrap();
    let end = unsigned[start..].find("},").unwrap() + start + 1;
    let unsigned = format!("{}\"approval\":null{}", &unsigned[..start], &unsigned[end..]);
    let dir = common::temp_dir("unsigned");
    omega_woland_bench::manifest::freeze(&committed_test(52, "T5", 4), unsigned.as_bytes(), &dir).expect("freeze");
    let mut l = learner(&dir, false);
    let mut r = Runner::open(&dir, "run-a", misreader(&dir)).expect("open");
    r.run_test("T5", &mut l).expect("run");
    assert!(r.ledger().of_kind(LedgerKind::Admission).count() >= 1);
    assert!(r.ledger().of_kind(LedgerKind::Admission).all(|e| e.body["refusal"] == "RULE_A_UNSIGNED"));
    assert!(l.formulary().admitted().is_empty());
    assert!(r.port().calls().iter().all(|c| !c.user.contains("<<operand")));
}

#[test]
fn mine_only_from_w_failures() {
    let dir = frozen("plainmine", &single_test(53, "T5", TestKind::Clean, 4, &[Arm::PlainCheap], 1));
    let mut r = Runner::open(&dir, "run-a", misreader(&dir)).expect("open");
    let mut l = learner(&dir, true);
    r.run_test("T5", &mut l).expect("run");
    assert_eq!(r.ledger().of_kind(LedgerKind::Candidate).count(), 0, "plain arms are never mined");
    let dir = frozen("goodmine", &committed_test(54, "T5", 4));
    let k = keys(&dir);
    let good = ScriptedPort::new(Box::new(move |e: &Envelope| {
        Some(ScriptReply::answer(serde_json::to_string(&perfect(&k[&e.task_id], true)).unwrap()))
    }));
    let mut r = Runner::open(&dir, "run-a", good).expect("open");
    let mut l = learner(&dir, true);
    r.run_test("T5", &mut l).expect("run");
    assert_eq!(r.ledger().of_kind(LedgerKind::Candidate).count(), 0, "checked-correct answers are never mined");
}

#[test]
fn self_reactive_cue_is_dropped() {
    let dir = frozen("panel", &committed_test(55, "T5", 1));
    let (m, _) = load_manifest(&dir).unwrap();
    let panel = self_panel(&m).unwrap();
    let mut spec = AntiSkillSpecV2::propose(r"(?i)\bprefers\b", FailureClass::StructuralNonFit, "omega_woland_bench:z2", "x", 0);
    assert!(matches!(panel.screen(&mut spec), ThymusVerdict::SelfReactive { .. }));
    let mut generic = AntiSkillSpecV2::propose(r"(?i)\bflipped\b", FailureClass::StructuralNonFit, "omega_woland_bench:z2", "x", 0);
    assert!(matches!(panel.screen(&mut generic), ThymusVerdict::SelfReactive { .. }), "schema words are self");
    let mut physics = AntiSkillSpecV2::propose(r"(?i)\b(?:antiferromagnetically)\b", FailureClass::StructuralNonFit, "omega_woland_bench:z2", "x", 0);
    assert!(matches!(panel.screen(&mut physics), ThymusVerdict::Survived { .. }));
}

fn op(id: &str, cue: &str, bytes: usize) -> OperandText {
    OperandText { id: id.into(), text: "x".repeat(bytes), cue_pattern: format!(r"(?i)\b(?:{cue})\b") }
}

#[test]
fn selector_never_fires_on_control_text_and_caps_count_and_tokens() {
    let ops: Vec<OperandText> = (0..5).map(|i| op(&format!("op-{i}"), "antiferromagnetically", 1000)).collect();
    assert!(select_from(&ops, "A majority prefers C01 over C02.", 3, 1200).is_empty());
    let text = "S01 and S02 are antiferromagnetically coupled.";
    let chosen = select_from(&ops, text, 3, 1200);
    assert_eq!(chosen.len(), 3);
    assert!(chosen.iter().map(|o| o.text.len().div_ceil(4)).sum::<usize>() <= 1200);
    let big: Vec<OperandText> = (0..5).map(|i| op(&format!("big-{i}"), "antiferromagnetically", 3000)).collect();
    assert_eq!(select_from(&big, text, 3, 1200).len(), 1);
    assert_eq!(select_from(&ops, text, 3, 1200)[0].id, "op-0", "oldest first");
}

#[test]
fn issuer_cannot_be_producer_and_two_reproductions_are_required() {
    let dir = frozen("issuer", &committed_test(56, "T5", 4));
    let (m, _) = load_manifest(&dir).unwrap();
    let mut l = learner(&dir, true);
    let mut r = Runner::open(&dir, "run-a", misreader(&dir)).expect("open");
    r.run_test("T5", &mut l).expect("run");
    let item: omega_woland_bench::learn::CandidateItem =
        serde_json::from_value(r.ledger().of_kind(LedgerKind::Candidate).next().unwrap().body["item"].clone()).unwrap();
    let mut screened = item.clone();
    self_panel(&m).unwrap().screen(&mut screened.spec);
    let mut f = BenchFormulary::with_rule_digest_for_test(&m.admission_rule_sha256);
    screened.reproduced = true;
    assert_eq!(f.admit_rule_a(&screened, Some(&m.admission_rule_sha256), PRODUCER_ID, 1).unwrap_err().code(), "ISSUER_IS_PRODUCER");
    let mut unreproduced = screened.clone();
    unreproduced.reproduced = false;
    assert_eq!(f.admit_rule_a(&unreproduced, Some(&m.admission_rule_sha256), ADMISSION_ISSUER, 1).unwrap_err().code(), "NOT_REPRODUCED");
    assert_eq!(f.admit_rule_a(&item, Some(&m.admission_rule_sha256), ADMISSION_ISSUER, 1).unwrap_err().code(), "SCREEN_NOT_SURVIVED");
    assert_eq!(f.admit_rule_a(&screened, Some("0000"), ADMISSION_ISSUER, 1).unwrap_err().code(), "RULE_A_UNSIGNED");
    f.admit_rule_a(&screened, Some(&m.admission_rule_sha256), ADMISSION_ISSUER, 1).expect("admit");
    let _ = NoHooks;
}

#[test]
fn the_pinned_rule_digest_is_the_committed_rule_and_it_carries_an_approval() {
    let digest = omega_woland_bench::manifest::sha256_hex(common::RULE_A);
    assert_eq!(omega_woland_bench::manifest::ADMISSION_RULE_A_SHA256, Some(digest.as_str()));
    let rule: serde_json::Value = serde_json::from_slice(common::RULE_A).unwrap();
    assert_eq!(rule["approval"]["words"], "sign rule A");
    assert_eq!(rule["authority_effect"], "None");
}
