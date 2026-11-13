//! Tests of the exact check of CF against N_min on Bell-type tables
//! (`checks_g03::cf_negative_mass` and the binary check_cf_negative_mass).
//!
//! FINITE_COMPUTATION; quantum realisability is not checked.
//!
//! Against the Python original: the refusal of a binary-approximation, string or bool table
//! entry is not carried (a table here holds exact rationals by type), nor is the check that
//! a dual holding plain ints is refused, nor the scan of the script's Python imports.

use checks_g03::cf_negative_mass::*;
use checks_g03::pyjson::J;
use checks_g03::textscan::find_phrase;
use num_traits::{One, Zero};
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::Command;
use std::sync::OnceLock;
use std::time::Instant;

struct Shared {
    stored: J,
    res: Cases,
    l1: BTreeMap<String, L1Case>,
}

fn shared() -> &'static Shared {
    static S: OnceLock<Shared> = OnceLock::new();
    S.get_or_init(|| {
        let stored = load_stored_five(None).expect("stored five-setting certificates");
        let res = run_cases(false, Some(&stored)).unwrap();
        Shared { stored, res, l1: l1_cases().unwrap() }
    })
}

fn triple(r: &CaseResult) -> (Rat, Rat, Rat) {
    (r.packing.clone(), r.cf.clone(), r.n_min.clone())
}

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("checks_g03_cf_{}_{name}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// Adds one to the numerator of the first entry of `list` that is not "0/1".
fn bump_first_nonzero(list: &mut [J]) {
    let k = list.iter().position(|s| s.as_str() != Some("0/1")).unwrap();
    let (a, b) = list[k].as_str().unwrap().split_once('/').unwrap();
    list[k] = J::Str(format!("{}/{b}", a.parse::<i64>().unwrap() + 1));
}

fn dual_list<'a>(stored: &'a mut J, key: &str) -> &'a mut Vec<J> {
    stored.get_mut(key).unwrap().get_mut("dual").unwrap().as_arr_mut().unwrap()
}

fn is_certificate_error<T>(r: Result<T, CfError>) -> bool {
    matches!(r, Err(CfError::Certificate(_)))
}

// -- the binary as a whole ------------------------------------------------------------------

#[test]
fn binary_exits_zero() {
    let start = Instant::now();
    let out = Command::new(env!("CARGO_BIN_EXE_check_cf_negative_mass")).output().unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(start.elapsed().as_secs() < 60);
    assert_eq!(out.status.code(), Some(0), "{stdout}{}", String::from_utf8_lossy(&out.stderr));
    assert!(stdout.contains("FINITE_COMPUTATION"));
    assert!(stdout.contains("quantum realisability NOT checked"));
    assert!(stdout.trim_end().ends_with("PASS"));
}

// -- pinned values --------------------------------------------------------------------------

#[test]
fn isotropic_chsh_family() {
    for v in visibilities() {
        let r = &shared().res[&chsh_name(&v)];
        assert_eq!(r.cf, (fr(2, 1) * &v - Rat::one()).max(Rat::zero()));
        assert_eq!(r.n_min, (&v - fr(1, 2)).max(Rat::zero()));
        assert_eq!(r.packing, Rat::one() - &r.cf);
    }
}

#[test]
fn q58() {
    let expected = (fr(3, 4), fr(1, 4), fr(1, 8));
    assert_eq!(triple(&shared().res["chsh_v=5/8"]), expected);
    // the three-party Mermin Q_{5/8} has the same figures
    assert_eq!(triple(&shared().res["mermin_Q_5/8"]), expected);
}

#[test]
fn mermin_pstar_and_order_reversal() {
    let r = &shared().res["mermin_pstar"];
    assert_eq!(triple(r), (fr(45, 64), fr(19, 64), fr(25, 256)));
    assert!(r.cf > fr(2, 1) * &r.n_min);
    let q = &shared().res["chsh_v=5/8"];
    assert!(q.cf < r.cf);
    assert!(q.n_min > r.n_min);
}

#[test]
fn five_setting_from_stored_certificates() {
    let r = &shared().res["five_setting"];
    assert_eq!(triple(r), (fr(227, 925), fr(698, 925), fr(167, 925)));
    assert!(r.cf > fr(4, 1) * &r.n_min);
    assert_eq!(&r.cf - fr(4, 1) * &r.n_min, fr(6, 185));
    assert_eq!((r.contexts, r.cells, r.assignments), (25, 100, 1024));
}

#[test]
fn forged_stored_five_certificate_is_rejected() {
    let mut forged = shared().stored.clone();
    bump_first_nonzero(dual_list(&mut forged, "nmin"));
    assert!(is_certificate_error(five_from_stored(&forged)));
    let mut forged = shared().stored.clone();
    let primal = forged.get_mut("packing").unwrap().get_mut("primal_nonzero").unwrap().as_obj_mut().unwrap();
    primal[0].1 = J::s("999/1000");
    assert!(is_certificate_error(five_from_stored(&forged)));
}

#[test]
fn disjoint_pr_boxes() {
    let (res, l1) = (&shared().res, &shared().l1);
    for (name, d) in [("pr_box", 2), ("pr_pair", 4)] {
        assert_eq!(l1[name].legacy_measure, fr(d, 1));
        assert_eq!(l1[name].exact_l1_distance, fr(d, 1));
        assert!(res[name].cf.is_one());
    }
    assert_eq!(res["pr_pair"].contexts, 8);
    // CF is not half of the L1 defect: 1 != 4 / 2
    assert_ne!(res["pr_pair"].cf, &l1["pr_pair"].exact_l1_distance / fr(2, 1));
}

#[test]
fn cf_at_most_m_minus_one_times_nmin() {
    for (name, r) in &shared().res {
        assert!(r.cf_le_m_minus_1_times_nmin, "{name}");
    }
}

// -- certificates ---------------------------------------------------------------------------

fn chsh_58_lps() -> [(Lp, &'static Cert); 2] {
    let (sc, t) = isotropic_chsh(&fr(5, 8));
    let t = check_table(&sc, &t).unwrap();
    let r = &shared().res["chsh_v=5/8"];
    [(packing_lp(&sc, &t), &r.packing_cert), (nmin_lp(&sc, &t), &r.nmin_cert)]
}

#[test]
fn every_case_has_verified_primal_and_dual() {
    for (lp, cert) in chsh_58_lps() {
        assert!(verify_primal(&lp, &cert.primal, &cert.value));
        assert!(verify_dual(&lp, &cert.dual, &cert.value));
    }
}

// -- negative controls ----------------------------------------------------------------------

#[test]
fn forged_dual_rejected() {
    let [_, (lp, cert)] = chsh_58_lps();
    assert!(verify_dual(&lp, &cert.dual, &cert.value));
    let mut forged = cert.dual.clone();
    let k = forged.iter().position(|x| !x.is_zero()).unwrap();
    forged[k] += fr(1, 3);
    assert!(!verify_dual(&lp, &forged, &cert.value));
}

#[test]
fn dual_with_right_value_but_infeasible_rejected() {
    // unlike forged_dual_rejected, the forged dual keeps b.y equal to the certified value,
    // so only the feasibility test A^T y <= c can reject it
    for (lp, cert) in chsh_58_lps() {
        let (forged, col) = same_value_infeasible_dual(&lp, &cert.dual).unwrap();
        assert_ne!(forged, cert.dual);
        let value = lp.rhs.iter().zip(&forged).fold(Rat::zero(), |acc, (b, y)| acc + b * y);
        assert_eq!(value, cert.value);
        let column = (0..lp.matrix.len()).fold(Rat::zero(), |acc, i| acc + &lp.matrix[i][col] * &forged[i]);
        assert!(column > lp.costs[col]);
        assert!(!verify_dual(&lp, &forged, &cert.value));
    }
}

#[test]
fn verify_dual_checks_every_column() {
    // b = 0, so every dual has value 0 and only feasibility decides
    let (one, zero) = (Rat::one(), Rat::zero());
    let lp = Lp {
        costs: vec![one.clone(); 3],
        matrix: vec![vec![one.clone(), zero.clone(), one.clone()], vec![zero.clone(), one.clone(), one.clone()]],
        rhs: vec![zero.clone(); 2],
    };
    assert!(verify_dual(&lp, &[one.clone(), zero.clone()], &zero));
    assert!(verify_dual(&lp, &[zero.clone(), zero.clone()], &zero));
    for (col, y) in [(0, [fr(2, 1), fr(-1, 1)]), (1, [fr(-1, 1), fr(2, 1)]), (2, [fr(1, 1), fr(1, 1)])] {
        let action = transposed_action(&lp.matrix, &y, 3);
        let violated: Vec<usize> = (0..3).filter(|&j| action[j] > lp.costs[j]).collect();
        assert_eq!(violated, [col]);
        assert!(!verify_dual(&lp, &y, &zero), "column {col}");
    }
    // a dual of the wrong length is refused as well
    assert!(!verify_dual(&lp, &[one], &zero));
}

#[test]
fn malformed_stored_certificate_is_a_certificate_error() {
    let set_dual = |value: J| {
        move |f: &mut J| {
            dual_list(f, "nmin")[0] = value;
        }
    };
    let set_index = |index: &'static str| {
        move |f: &mut J| f.get_mut("packing").unwrap().get_mut("primal_nonzero").unwrap().set(index, J::s("1/2"))
    };
    let mut edits: Vec<Box<dyn FnOnce(&mut J)>> = Vec::new();
    for bad in ["1/0", "abc", "1", "1/2/3"] {
        edits.push(Box::new(set_dual(J::s(bad))));
    }
    edits.push(Box::new(set_dual(J::int(7))));
    for bad in ["-1", "99999999", "x"] {
        edits.push(Box::new(set_index(bad)));
    }
    edits.push(Box::new(|f: &mut J| {
        f.get_mut("packing").unwrap().remove("dual");
    }));
    assert_eq!(edits.len(), 9);
    for (k, edit) in edits.into_iter().enumerate() {
        let mut forged = shared().stored.clone();
        edit(&mut forged);
        assert!(is_certificate_error(five_from_stored(&forged)), "edit {k}");
    }
}

#[test]
fn forged_fixture_copy_fails_the_run() {
    let mut data = J::parse(&std::fs::read_to_string(default_fixture()).unwrap()).unwrap();
    let certs = data.get_mut("cases").unwrap().get_mut("five_setting").unwrap().get_mut("certificates").unwrap();
    bump_first_nonzero(dual_list(certs, "nmin"));
    let dir = scratch("forged");
    let forged = dir.join("forged.json");
    std::fs::write(&forged, canonical(&data)).unwrap();
    let mut out = Vec::new();
    let code = run(&Args { fixture: Some(forged), ..Args::default() }, &mut out).unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    assert_eq!(code, 1);
    assert!(String::from_utf8(out).unwrap().contains("stored dual certificate fails"));
}

fn refusal(sc: &Scenario, t: &Table) -> String {
    match check_table(sc, t) {
        Err(CfError::Table(m)) => m,
        other => panic!("not refused as a table: {other:?}"),
    }
}

#[test]
fn signalling_table_refused() {
    let (sc, mut t) = mermin_family(MerminKind::PStar, &fr(5, 8));
    *t.get_mut(&(0, vec![0, 0, 0])).unwrap() += fr(1, 64);
    *t.get_mut(&(0, vec![1, 1, 1])).unwrap() -= fr(1, 64); // still normalised, one marginal moved
    assert!(refusal(&sc, &t).contains("signalling"));
}

#[test]
fn non_normalised_table_refused() {
    let (sc, mut t) = isotropic_chsh(&fr(1, 2));
    *t.get_mut(&(3, vec![0, 1])).unwrap() += fr(1, 100);
    assert!(refusal(&sc, &t).contains("normalised"));
}

#[test]
fn negative_entry_refused() {
    let (sc, mut t) = isotropic_chsh(&fr(1, 2));
    let shift = &t[&(0, vec![0, 0])] + fr(1, 8);
    t.insert((0, vec![0, 0]), fr(-1, 8));
    *t.get_mut(&(0, vec![1, 1])).unwrap() += shift; // normalisation kept, one entry negative
    assert!(refusal(&sc, &t).contains("negative"));
}

#[test]
fn missing_and_extra_cells_refused() {
    let (sc, t) = isotropic_chsh(&fr(1, 2));
    let mut fewer = t.clone();
    fewer.remove(&(0, vec![0, 0]));
    assert!(refusal(&sc, &fewer).contains("missing cell (0, (0, 0))"));
    let mut more = t;
    more.insert((9, vec![0, 0]), fr(1, 4));
    assert!(refusal(&sc, &more).contains("extra cells"));
}

#[test]
fn all_negative_controls_behave() {
    let controls = negative_controls().unwrap();
    assert_eq!(controls.len(), 13);
    assert!(controls.iter().any(|(n, _)| n.contains("right value but infeasible")));
    assert_eq!(controls.iter().filter(|(n, _)| n.contains("violating only column")).count(), 3);
    for (name, ok) in controls {
        assert!(ok, "{name}");
    }
}

// -- fixture --------------------------------------------------------------------------------

#[test]
fn fixture_regenerates_byte_identically() {
    // the five-setting entry is carried over from the stored certificates after exact
    // verification, so identity says nothing new about that entry (see the module text)
    let dir = scratch("regen");
    let path = dir.join("fixture.json");
    let mut out = Vec::new();
    let code = run(&Args { write_fixture: true, fixture: Some(path.clone()), ..Args::default() }, &mut out).unwrap();
    let fresh = std::fs::read(&path).unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    assert_eq!(code, 0, "{}", String::from_utf8_lossy(&out));
    assert!(!fresh.contains(&b'\r'));
    assert!(fresh.ends_with(b"\n"));
    let committed = String::from_utf8(std::fs::read(default_fixture()).unwrap()).unwrap().replace("\r\n", "\n");
    assert!(fresh == committed.as_bytes(), "regenerated fixture differs from the committed one");
}

// -- source hygiene -------------------------------------------------------------------------

#[test]
fn no_inexact_arithmetic_in_the_module() {
    let text = include_str!("../src/cf_negative_mass.rs");
    for word in ["f64", "f32", ["flo", "at"].concat().as_str()] {
        assert!(!text.contains(word), "{word}");
    }
    let claims = [["pro", "ve"].concat(), ["pro", "ves"].concat(), ["pro", "ved"].concat()];
    assert_eq!(find_phrase(text, &claims), None);
}
