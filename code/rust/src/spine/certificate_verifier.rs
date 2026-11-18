//! Milestone 9, sub-derivation 2 (DER-12902): the counted reach checker of DER-12900 as the
//! verifier of one declared cost model.
//!
//! A bit string is a length-prefixed unary encoding of a rule list, a start word, a target
//! word and a certificate. `verify` runs `check_search_cost::check_counted` on a successful
//! decode and returns that count. The string `[true]` is the composition token: accepted at
//! cost 1, and not an encoding. The cubic bound is `5 (|bits| + 1)^3`.
//!
//! Scope: this is one verifier in one model. A reachable target need not have a witness
//! inside the cubic bit bound (OWE-10900). Nothing here bears on P versus NP (OWE-51).
//! Integers only, no floats. New code; nothing is copied from a legacy repository.

use super::check_search_cost::check_counted;
use super::own_language::{Move, Rules, Word};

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

fn enc_marks(w: &[u32]) -> Vec<bool> {
    let mut v = Vec::new();
    for &a in w {
        v.extend(enc_nat(a));
    }
    v
}

fn dec_marks(n: u32, bits: &[bool]) -> Option<(Word, usize)> {
    let mut out = Word::new();
    let mut i = 0usize;
    for _ in 0..n {
        let (a, used) = dec_nat(&bits[i..])?;
        out.push(a);
        i += used;
    }
    Some((out, i))
}

fn enc_list(w: &[u32]) -> Vec<bool> {
    let mut v = enc_nat(w.len() as u32);
    v.extend(enc_marks(w));
    v
}

fn dec_list(bits: &[bool]) -> Option<(Word, usize)> {
    let (n, used) = dec_nat(bits)?;
    let (w, more) = dec_marks(n, &bits[used..])?;
    Some((w, used + more))
}

fn enc_rules(rules: &Rules) -> Vec<bool> {
    let mut v = enc_nat(rules.len() as u32);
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
    let mut v = enc_nat(c.len() as u32);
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

/// Rules, start, target and certificate.
pub fn enc_input(rules: &Rules, s: &[u32], t: &[u32], c: &[Move]) -> Vec<bool> {
    let mut v = enc_rules(rules);
    v.extend(enc_list(s));
    v.extend(enc_list(t));
    v.extend(enc_cert(c));
    v
}

/// The instance without the certificate. -/
pub fn enc_instance(rules: &Rules, s: &[u32], t: &[u32]) -> Vec<bool> {
    let mut v = enc_rules(rules);
    v.extend(enc_list(s));
    v.extend(enc_list(t));
    v
}

fn dec_input(bits: &[bool]) -> Option<(Rules, Word, Word, Vec<Move>)> {
    let (rules, i1) = dec_rules(bits)?;
    let (s, i2) = dec_list(&bits[i1..])?;
    let i = i1 + i2;
    let (t, i3) = dec_list(&bits[i..])?;
    let c = dec_cert(&bits[i + i3..])?;
    Some((rules, s, t, c))
}

/// The counted verifier. The token `[true]` is accepted at cost 1.
pub fn verify(bits: &[bool]) -> (bool, u64) {
    if bits == [true] {
        return (true, 1);
    }
    match dec_input(bits) {
        Some((rules, s, t, c)) => check_counted(&rules, &s, &t, &c),
        None => (false, 1),
    }
}

/// `5 (|bits| + 1)^3`.
pub fn cubic_budget(n: u64) -> u64 {
    let m = n + 1;
    5 * m * m * m
}

/// Accepted, and the witness bit length is at most the cubic budget of the instance.
pub fn has_short_witness(instance: &[bool], witness: &[bool]) -> bool {
    let bound = cubic_budget(instance.len() as u64);
    (witness.len() as u64) <= bound && {
        let mut bits = instance.to_vec();
        bits.extend_from_slice(witness);
        verify(&bits).0
    }
}
