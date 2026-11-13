//! Tests for the two-relation orbit counts. FINITE_COMPUTATION on declared bounds.

use checks_g06::pyjson::J;
use checks_g06::two_relation_counts as m;
use std::sync::LazyLock;

static RESULT: LazyLock<J> = LazyLock::new(|| m::run_checks(&m::expected()).unwrap());

fn asym() -> m::Tables {
    vec![vec![1, 0, 0, 0], vec![0, 0, 0, 0]]
}

// ---------------------------------------------------------------- controls

#[test]
fn two_witnesses_both_accepted() {
    let t = m::symmetric_pair();
    let (rep, _) = m::joint_min(&t, 2);
    assert_eq!(rep, t);
    assert!(m::replay_joint(&t, 2, &rep, &[0, 1]));
    assert!(m::replay_joint(&t, 2, &rep, &[1, 0]));
}

#[test]
fn hand_answer() {
    assert_eq!(m::joint_min(&asym(), 2), (vec![vec![0, 0, 0, 1], vec![0, 0, 0, 0]], vec![1, 0]));
}

#[test]
fn wrong_witness_refused() {
    let (rep, _) = m::joint_min(&asym(), 2);
    assert!(!m::replay_joint(&asym(), 2, &rep, &[0, 1]));
    assert!(!m::replay_joint(&asym(), 2, &rep, &[0, 0]));
}

#[test]
fn wrong_representative_refused() {
    assert!(!m::replay_joint(&asym(), 2, &[vec![0, 0, 1, 1], vec![0, 0, 0, 0]], &[1, 0]));
    // valid image, not least
    assert!(!m::replay_joint(&asym(), 2, &asym(), &[0, 1]));
}

#[test]
fn all_witnesses_reproduce_or_refuse_on_n3() {
    let t: m::Tables = vec![vec![1, 0, 0, 0, 1, 0, 0, 0, 1], vec![0, 1, 0, 0, 0, 1, 1, 0, 0]];
    let (rep, _) = m::joint_min(&t, 3);
    let perms = m::permutations(3);
    assert_eq!(perms.len(), 6);
    for p in perms {
        let img: m::Tables = t.iter().map(|x| m::permute_table(x, 3, &p)).collect();
        assert_eq!(m::replay_joint(&t, 3, &rep, &p), img == rep, "{p:?}");
    }
}

#[test]
fn script_flags() {
    for k in [
        "control_two_witnesses_accepted",
        "neg_wrong_witness_refused",
        "neg_wrong_representative_refused",
        "neg_nonminimal_representative_refused",
        "neg_wrong_closed_form_disagrees",
        "neg_product_is_not_count",
    ] {
        assert_eq!(RESULT[k], J::Bool(true), "{k}");
    }
}

// ---------------------------------------------------------------- counts

#[test]
fn overall_ok() {
    assert_eq!(RESULT["ok"], J::Bool(true), "{:?}", RESULT["mismatches"]);
}

#[test]
fn each_count_against_expected() {
    let expected = m::expected();
    let items = expected.as_obj().unwrap();
    assert_eq!(items.len(), 21);
    for (k, want) in items {
        assert!(m::py_eq(&RESULT[k.as_str()], want), "{k}");
    }
}

#[test]
fn no_disagreements() {
    assert_eq!(RESULT["disagreements_canonical_vs_burnside"], J::Int(0));
    assert_eq!(RESULT["disagreements_closed_form"], J::Int(0));
}

#[test]
fn first_difference_20_vs_16() {
    assert_eq!((&RESULT["two_n2"][2], &RESULT["product_n2"][2]), (&J::Int(20), &J::Int(16)));
}

#[test]
fn binomial_sequences() {
    assert_eq!(RESULT["one_term_sequences_binomial_disagreements"], J::Int(0));
}

// ---------------------------------------------------------------- mutation

enum At {
    Whole,
    Index(usize),
    Key(&'static str),
}

/// Add one to an expected value and require the run to report that key.
fn mutate(key: &str, at: At) {
    let mut ex = m::expected();
    let old = ex[key].clone();
    let bump = |v: &J| J::Int(v.as_i128().unwrap() + 1);
    let new = match at {
        At::Whole => bump(&old),
        At::Index(i) => {
            let mut items = old.as_arr().unwrap().to_vec();
            items[i] = bump(&items[i]);
            J::Arr(items)
        }
        At::Key(k) => {
            let mut obj = old.clone();
            obj.set(k, bump(&old[k]));
            obj
        }
    };
    assert_ne!(new, old);
    ex.set(key, new);
    let r = m::run_checks(&ex).unwrap();
    assert_eq!(r["ok"], J::Bool(false));
    let prefix = format!("{key}:");
    assert!(r["mismatches"].as_arr().unwrap().iter().any(|s| s.as_str().unwrap().starts_with(&prefix)));
}

#[test]
fn mutation_two_n2() {
    mutate("two_n2", At::Index(2));
}

#[test]
fn mutation_rounds() {
    mutate("rounds_le2_terms", At::Index(4));
}

#[test]
fn mutation_sequences() {
    mutate("one_term_sequences", At::Key("1,1"));
}

#[test]
fn mutation_disagreement_count() {
    mutate("disagreements_closed_form", At::Whole);
}

// ---------------------------------------------------------------- end to end

#[test]
fn main_output_passes() {
    let (rc, out) = m::main_output().unwrap();
    assert_eq!(rc, 0);
    assert!(out.contains("PASS"));
    assert!(out.contains("FINITE_COMPUTATION"));
}

#[test]
fn binary_exits_zero_and_prints_pass() {
    let p = std::process::Command::new(env!("CARGO_BIN_EXE_check_two_relation_counts")).output().unwrap();
    assert_eq!(p.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&p.stdout).contains("PASS"));
}
