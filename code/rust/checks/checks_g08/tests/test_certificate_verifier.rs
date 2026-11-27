//! Milestone 9 sub-derivation 2 (DER-12902): an independent check of
//! `lean4/Computation/CertificateVerifier.lean`. FINITE_COMPUTATION at the stated bounds.
//!
//! This file does not use `code/rust/src/spine/certificate_verifier.rs`. It restates the unary
//! encoding and the counted checker, repeats the Lean swap fixture (accepted at cost 29, the
//! wrong target refused, the witness inside the cubic bit bound) and runs a census: every
//! natural below 20, every word of length at most 2 over marks below 4, and every one-rule
//! input with sides of length at most 1, words of length at most 2 and a certificate of length
//! at most 2 round-trips, and every counted check stays within `5 (|bits| + 1)^3`.

type Word = Vec<u32>;
type Rules = Vec<(Word, Word)>;
type Move = (u32, u32);

fn enc_nat(n: u32) -> Vec<bool> {
    let mut v = vec![false; n as usize];
    v.push(true);
    v
}

fn dec_nat(bits: &[bool]) -> Option<(u32, usize)> {
    let mut n = 0u32;
    for (i, b) in bits.iter().enumerate() {
        if *b {
            return Some((n, i + 1));
        }
        n = n.checked_add(1)?;
    }
    None
}

fn enc_list(w: &[u32]) -> Vec<bool> {
    let mut v = enc_nat(u32::try_from(w.len()).expect("word length fits u32"));
    for &a in w {
        v.extend(enc_nat(a));
    }
    v
}

fn dec_list(bits: &[bool]) -> Option<(Word, usize)> {
    let (n, mut i) = dec_nat(bits)?;
    let mut w = Word::new();
    for _ in 0..n {
        let (a, u) = dec_nat(&bits[i..])?;
        w.push(a);
        i += u;
    }
    Some((w, i))
}

fn enc_rules(rules: &Rules) -> Vec<bool> {
    let mut v = enc_nat(u32::try_from(rules.len()).expect("rules length fits u32"));
    for (l, r) in rules {
        v.extend(enc_list(l));
        v.extend(enc_list(r));
    }
    v
}

fn dec_rules(bits: &[bool]) -> Option<(Rules, usize)> {
    let (n, mut i) = dec_nat(bits)?;
    let mut rules = Rules::new();
    for _ in 0..n {
        let (l, u1) = dec_list(&bits[i..])?;
        i += u1;
        let (r, u2) = dec_list(&bits[i..])?;
        i += u2;
        rules.push((l, r));
    }
    Some((rules, i))
}

fn enc_cert(c: &[Move]) -> Vec<bool> {
    let mut v = enc_nat(u32::try_from(c.len()).expect("certificate length fits u32"));
    for &(i, k) in c {
        v.extend(enc_nat(i));
        v.extend(enc_nat(k));
    }
    v
}

fn dec_cert(bits: &[bool]) -> Option<Vec<Move>> {
    let (n, mut i) = dec_nat(bits)?;
    let mut c = Vec::new();
    for _ in 0..n {
        let (a, u1) = dec_nat(&bits[i..])?;
        i += u1;
        let (b, u2) = dec_nat(&bits[i..])?;
        i += u2;
        c.push((a, b));
    }
    if i == bits.len() { Some(c) } else { None }
}

fn enc_input(rules: &Rules, s: &[u32], t: &[u32], c: &[Move]) -> Vec<bool> {
    let mut v = enc_rules(rules);
    v.extend(enc_list(s));
    v.extend(enc_list(t));
    v.extend(enc_cert(c));
    v
}

fn dec_input(bits: &[bool]) -> Option<(Rules, Word, Word, Vec<Move>)> {
    let (rules, i1) = dec_rules(bits)?;
    let (s, i2) = dec_list(&bits[i1..])?;
    let (t, i3) = dec_list(&bits[i1 + i2..])?;
    let c = dec_cert(&bits[i1 + i2 + i3..])?;
    Some((rules, s, t, c))
}

fn check_counted(rules: &Rules, s: &[u32], t: &[u32], cert: &[Move]) -> (bool, u64) {
    let mut w = s.to_vec();
    let mut cost = 0u64;
    for &(i, k) in cert {
        let Some((l, r)) = rules.get(i as usize) else {
            return (false, cost + rules.len() as u64 + 1);
        };
        let mut step = i as u64 + 1;
        let k = (k as usize).min(w.len());
        step += k as u64;
        let rest = &w[k..];
        for (j, a) in l.iter().enumerate() {
            match rest.get(j) {
                None => {
                    cost += step;
                    return (false, cost);
                }
                Some(b) => {
                    step += 1;
                    if a != b {
                        cost += step;
                        return (false, cost);
                    }
                }
            }
        }
        let mut out = w[..k].to_vec();
        out.extend_from_slice(r);
        out.extend_from_slice(&rest[l.len()..]);
        step += out.len() as u64;
        cost += step;
        w = out;
    }
    let mut cmp = 1u64;
    for i in 0.. {
        match (w.get(i), t.get(i)) {
            (None, None) => return (true, cost + cmp),
            (Some(a), Some(b)) if a == b => cmp += 1,
            _ => return (false, cost + cmp),
        }
    }
    unreachable!()
}

fn verify(bits: &[bool]) -> (bool, u64) {
    if bits == [true] {
        return (true, 1);
    }
    match dec_input(bits) {
        Some((rules, s, t, c)) => check_counted(&rules, &s, &t, &c),
        None => (false, 1),
    }
}

fn budget(n: usize) -> u64 {
    let m = u64::try_from(n)
        .ok()
        .and_then(|v| v.checked_add(1))
        .expect("budget length fits u64");
    m.checked_mul(m)
        .and_then(|m2| m2.checked_mul(m))
        .and_then(|m3| 5u64.checked_mul(m3))
        .expect("budget fits u64")
}

#[test]
fn swap3_verifier_cost_is_29() {
    let rules = vec![(vec![1, 2], vec![2, 1])];
    let cert = [(0, 0), (0, 1), (0, 2)];
    let bits = enc_input(&rules, &[1, 2, 2, 2], &[2, 2, 2, 1], &cert);
    assert!(bits.len() >= 4);
    assert_ne!(bits, vec![true]);
    assert_eq!(verify(&bits), (true, 29));
    assert!(29 <= budget(bits.len()));
    let instance = {
        let mut v = enc_rules(&rules);
        v.extend(enc_list(&[1, 2, 2, 2]));
        v.extend(enc_list(&[2, 2, 2, 1]));
        v
    };
    let witness = enc_cert(&cert);
    assert!((witness.len() as u64) <= budget(instance.len()));
    let mut joined = instance;
    joined.extend_from_slice(&witness);
    assert_eq!(joined, bits);
}

#[test]
fn wrong_target_is_refused_and_the_token_is_separate() {
    let rules = vec![(vec![1, 2], vec![2, 1])];
    let cert = [(0, 0), (0, 1), (0, 2)];
    let bits = enc_input(&rules, &[1, 2, 2, 2], &[2, 1, 2, 2], &cert);
    assert_eq!(verify(&bits).0, false);
    assert_eq!(verify(&[true]), (true, 1));
    assert_eq!(verify(&[]), (false, 1));
    assert!(1 <= budget(0));
}

#[test]
fn encodings_round_trip_and_stay_in_budget() {
    for n in 0..20 {
        let bits = enc_nat(n);
        let (m, used) = dec_nat(&bits).unwrap();
        assert_eq!((m, used), (n, bits.len()));
    }
    let marks: Vec<u32> = (0..4).collect();
    let mut words = vec![vec![]];
    for &a in &marks {
        words.push(vec![a]);
        for &b in &marks {
            words.push(vec![a, b]);
        }
    }
    for w in &words {
        let bits = enc_list(w);
        let (back, used) = dec_list(&bits).unwrap();
        assert_eq!(&back, w);
        assert_eq!(used, bits.len());
    }
    let sides = [vec![], vec![1u32], vec![2]];
    for l in &sides {
        for r in &sides {
            let rules = vec![(l.clone(), r.clone())];
            for s in &words {
                if s.len() > 2 || s.iter().any(|m| *m == 0 || *m > 2) {
                    continue;
                }
                for t in &words {
                    if t.len() > 2 || t.iter().any(|m| *m == 0 || *m > 2) {
                        continue;
                    }
                    for n in 0..=2 {
                        let mut certs = vec![vec![]];
                        for _ in 0..n {
                            let mut next = Vec::new();
                            for c in &certs {
                                for k in 0..=2 {
                                    let mut d = c.clone();
                                    d.push((0, k));
                                    next.push(d);
                                }
                            }
                            certs = next;
                        }
                        for c in &certs {
                            let bits = enc_input(&rules, s, t, c);
                            let (rr, ss, tt, cc) = dec_input(&bits).unwrap();
                            assert_eq!(rr, rules);
                            assert_eq!(ss, *s);
                            assert_eq!(tt, *t);
                            assert_eq!(cc, *c);
                            let (ok, cost) = verify(&bits);
                            let (ok2, cost2) = check_counted(&rules, s, t, c);
                            assert_eq!((ok, cost), (ok2, cost2));
                            assert!(cost <= budget(bits.len()));
                            assert!(cost >= 1);
                        }
                    }
                }
            }
        }
    }
}
