//! DER-18 (WDP-CH06-MONOTONIC-NO-RETURN) and DER-93 (OMEGA-REGIME4-ADMISSION-ACYCLICITY).
//!
//! Lean modules mirrored on finite instances:
//! * `fm/lean/Studies/InternalMetatheory.lean`: `strict_measure_irrefl`, `strict_measure_asymm`,
//!   `strict_measure_plus_lt`, `strict_measure_no_return`, `regime4Measure_newDatum_lt`,
//!   `regime4Measure_newForm_lt`.
//! * `fm/lean/Studies/AdmissionAcyclicity.lean`: `applyItem4_keep_or_grow`, `applyDelta4_keep_or_grow`,
//!   `applyDelta4_cycle_eq`, `applyDelta4_return_prefix_fixed`, `properStep4_measure_lt`,
//!   `properStep4_no_return`, `applyItem4_retains_instance`, `applyDelta4_retains_instance`,
//!   `no_admission_reversal4`, `newInst_present_identity`, `repeated_newInst_fixture`.
//!   `Regime4`, `Item4`, `applyItem4`, `applyDelta4` are those of `fm/lean/Studies/MinimalSeparation.lean`.
//!
//! Legacy source: new, no legacy source (written from the Lean statements). A related
//! regime carrier exists at anomalon@cdbd787 `omega_engine/crates_rs/omega_ooutwire_primitives/src/regime.rs`;
//! it was not consulted for this kernel and nothing is ported from it.
//!
//! This is a mechanised mirror on finite instances, not a proof. The universal statements
//! are checked here only over the bounded item alphabets and trace lengths named in the tests.

/// `Inst4 := Nat × List Nat`.
pub type Inst4 = (u64, Vec<u64>);

/// `Regime4` of `MinimalSeparation.lean`.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Regime4 {
    pub data: u64,
    pub forms: Vec<u64>,
    pub insts: Vec<Inst4>,
    pub reqs: Vec<(u64, u64)>,
}

/// `Item4` of `MinimalSeparation.lean`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Item4 {
    NewDatum,
    NewForm(u64),
    NewInst(u64, Vec<u64>),
}

/// `regime4Measure r = data + |forms| + |insts| + |reqs|`.
pub fn regime4_measure(r: &Regime4) -> u64 {
    r.data + r.forms.len() as u64 + r.insts.len() as u64 + r.reqs.len() as u64
}

/// `applyItem4`: `None` is refusal.
pub fn apply_item4(r: &Regime4, it: &Item4) -> Option<Regime4> {
    match it {
        Item4::NewDatum => Some(Regime4 { data: r.data + 1, ..r.clone() }),
        Item4::NewForm(a) => {
            if *a >= 1 {
                let mut s = r.clone();
                s.forms.push(*a);
                Some(s)
            } else {
                None
            }
        }
        Item4::NewInst(f, args) => {
            let fi = *f as usize;
            let arity = r.forms.get(fi).copied().unwrap_or(0);
            if fi < r.forms.len() && args.len() as u64 == arity && args.iter().all(|x| *x < r.data) {
                let mut s = r.clone();
                let inst = (*f, args.clone());
                if !s.insts.contains(&inst) {
                    s.insts.push(inst);
                }
                Some(s)
            } else {
                None
            }
        }
    }
}

/// `applyDelta4 r δ = δ.foldlM applyItem4 r`.
pub fn apply_delta4(r: &Regime4, delta: &[Item4]) -> Option<Regime4> {
    let mut cur = r.clone();
    for it in delta {
        cur = apply_item4(&cur, it)?;
    }
    Some(cur)
}

/// `ProperStep4 r s`: some item is accepted at `r`, gives `s`, and `s ≠ r`.
/// Decided over the supplied finite item alphabet only.
pub fn proper_step4(r: &Regime4, s: &Regime4, alphabet: &[Item4]) -> bool {
    s != r && alphabet.iter().any(|it| apply_item4(r, it).as_ref() == Some(s))
}

/// `U0_4` of `MinimalSeparation.lean`.
pub fn u0_4() -> Regime4 {
    Regime4 { data: 2, forms: vec![1], insts: vec![(0, vec![0])], reqs: vec![(0, 1)] }
}

/// `U1_4` of `MinimalSeparation.lean`.
pub fn u1_4() -> Regime4 {
    Regime4 { data: 2, forms: vec![1], insts: vec![(0, vec![1])], reqs: vec![(0, 1)] }
}

/// Finite-instance check of `strict_measure_irrefl`, `strict_measure_asymm`,
/// `strict_measure_plus_lt` and `strict_measure_no_return` for a step relation given as an
/// edge list on `0..n` with a measure `mu`. Returns `None` when the hypothesis (every edge
/// strictly raises `mu`) fails; otherwise `Some(true)` exactly when no state has a loop, no
/// edge has a converse edge, every non-empty chain raises `mu`, and none returns to its start.
pub fn strict_measure_laws_hold(n: usize, edges: &[(usize, usize)], mu: &[u64]) -> Option<bool> {
    if edges.iter().any(|&(a, b)| mu[a] >= mu[b]) {
        return None;
    }
    let mut plus = vec![vec![false; n]; n];
    for &(a, b) in edges {
        plus[a][b] = true;
    }
    for k in 0..n {
        for i in 0..n {
            for j in 0..n {
                if plus[i][k] && plus[k][j] {
                    plus[i][j] = true;
                }
            }
        }
    }
    let irrefl = edges.iter().all(|&(a, b)| a != b);
    let asymm = edges.iter().all(|&(a, b)| !edges.contains(&(b, a)));
    let plus_lt = (0..n).all(|i| (0..n).all(|j| !plus[i][j] || mu[i] < mu[j]));
    let no_return = (0..n).all(|i| !plus[i][i]);
    Some(irrefl && asymm && plus_lt && no_return)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn alphabet() -> Vec<Item4> {
        vec![
            Item4::NewDatum,
            Item4::NewForm(0),
            Item4::NewForm(1),
            Item4::NewForm(2),
            Item4::NewInst(0, vec![0]),
            Item4::NewInst(0, vec![1]),
            Item4::NewInst(0, vec![2]),
            Item4::NewInst(1, vec![0, 1]),
            Item4::NewInst(1, vec![0]),
            Item4::NewInst(5, vec![]),
        ]
    }

    fn traces(len: usize) -> Vec<Vec<Item4>> {
        let a = alphabet();
        let mut out: Vec<Vec<Item4>> = vec![vec![]];
        let mut frontier: Vec<Vec<Item4>> = vec![vec![]];
        for _ in 0..len {
            let mut next = Vec::new();
            for t in &frontier {
                for it in &a {
                    let mut u = t.clone();
                    u.push(it.clone());
                    next.push(u);
                }
            }
            out.extend(next.iter().cloned());
            frontier = next;
        }
        out
    }

    #[test]
    fn strict_measure_laws_on_all_three_point_relations() {
        // Every relation on 3 points, every measure into {0,1,2}: whenever the hypothesis
        // holds, the four conclusions hold.
        let pairs: Vec<(usize, usize)> = (0..3).flat_map(|a| (0..3).map(move |b| (a, b))).collect();
        let mut hyp = 0u32;
        for mask in 0u32..(1 << 9) {
            let edges: Vec<(usize, usize)> =
                (0..9).filter(|i| mask >> i & 1 == 1).map(|i| pairs[i]).collect();
            for m in 0..27u64 {
                let mu = [m % 3, m / 3 % 3, m / 9];
                if let Some(ok) = strict_measure_laws_hold(3, &edges, &mu) {
                    hyp += 1;
                    assert!(ok);
                }
            }
        }
        assert!(hyp > 0);
        // A two-cycle admits no strictly rising measure.
        for m in 0..9u64 {
            assert_eq!(strict_measure_laws_hold(2, &[(0, 1), (1, 0)], &[m % 3, m / 3]), None);
        }
    }

    #[test]
    fn measure_rises_on_new_datum_and_new_form() {
        let r = u0_4();
        assert_eq!(regime4_measure(&r), 5);
        let d = apply_item4(&r, &Item4::NewDatum).unwrap();
        assert_eq!(regime4_measure(&d), 6);
        let f = apply_item4(&r, &Item4::NewForm(3)).unwrap();
        assert_eq!(regime4_measure(&f), 6);
        assert_eq!(apply_item4(&r, &Item4::NewForm(0)), None);
    }

    #[test]
    fn repeated_new_inst_fixture() {
        let u0 = u0_4();
        let i0 = Item4::NewInst(0, vec![0]);
        assert_eq!(apply_item4(&u0, &i0), Some(u0.clone()));
        assert_eq!(apply_delta4(&u0, &[i0.clone(), i0]), Some(u0.clone()));
        assert_eq!(
            apply_item4(&u0, &Item4::NewInst(0, vec![1])),
            Some(Regime4 {
                data: 2,
                forms: vec![1],
                insts: vec![(0, vec![0]), (0, vec![1])],
                reqs: vec![(0, 1)],
            })
        );
    }

    #[test]
    fn keep_or_grow_retention_and_prefix_fixed_on_bounded_traces() {
        // All traces of length <= 3 over a 10-item alphabet, from U0_4 and U1_4.
        for start in [u0_4(), u1_4()] {
            for t in traces(3) {
                let Some(s) = apply_delta4(&start, &t) else { continue };
                // applyDelta4_keep_or_grow
                assert!(s == start || regime4_measure(&start) < regime4_measure(&s));
                // applyDelta4_retains_instance
                assert!(start.insts.iter().all(|i| s.insts.contains(i)));
                // applyDelta4_return_prefix_fixed
                if s == start {
                    for n in 0..=t.len() {
                        assert_eq!(apply_delta4(&start, &t[..n]), Some(start.clone()));
                    }
                }
            }
        }
    }

    #[test]
    fn no_admission_reversal_and_cycle_eq_on_bounded_traces() {
        let (u0, u1) = (u0_4(), u1_4());
        let ts = traces(3);
        // no_admission_reversal4, bounded: no trace of length <= 3 takes U0_4 to U1_4.
        assert!(ts.iter().all(|t| apply_delta4(&u0, t).as_ref() != Some(&u1)));
        // The retained instance that the Lean proof uses.
        assert!(u0.insts.contains(&(0, vec![0])) && !u1.insts.contains(&(0, vec![0])));
        // applyDelta4_cycle_eq, bounded: forward then backward to the start forces equality.
        let short = traces(2);
        for f in &short {
            let Some(s) = apply_delta4(&u0, f) else { continue };
            for b in &short {
                if apply_delta4(&s, b).as_ref() == Some(&u0) {
                    assert_eq!(s, u0);
                }
            }
        }
    }

    #[test]
    fn proper_steps_raise_measure_and_never_return() {
        // properStep4_measure_lt and properStep4_no_return on the states reachable from
        // U0_4 in <= 3 accepted items.
        let a = alphabet();
        let mut states = vec![u0_4()];
        for t in traces(3) {
            if let Some(s) = apply_delta4(&u0_4(), &t) {
                if !states.contains(&s) {
                    states.push(s);
                }
            }
        }
        let n = states.len();
        let mut edges = Vec::new();
        for (i, r) in states.iter().enumerate() {
            for (j, s) in states.iter().enumerate() {
                if proper_step4(r, s, &a) {
                    assert!(regime4_measure(r) < regime4_measure(s));
                    edges.push((i, j));
                }
            }
        }
        assert!(!edges.is_empty());
        let mu: Vec<u64> = states.iter().map(regime4_measure).collect();
        assert_eq!(strict_measure_laws_hold(n, &edges, &mu), Some(true));
    }
}
