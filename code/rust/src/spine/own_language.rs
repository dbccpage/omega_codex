//! Spine rung 7, own language: the reach-certificate checker of
//! `lean4/Computation/ReachCertificate.lean` (DER-702, DER-703), run outside Lean.
//!
//! Words are lists of marks (`u32` here, `Nat` in Lean). A rule system is a list of pairs of
//! words. A certificate is a list of moves `(rule index, offset)`. `check` runs the moves from
//! `s` and compares the result with `t`; Lean shows that an accepted certificate gives
//! `Reach` and that every `Reach` has one. `check_word` reads the whole input as one word in
//! the encoding of the Lean module (marks shifted up by one, `0` closes a word).
//!
//! Tests: the Lean fixtures with their exact words, the refusals, the encoding bounds, and a
//! bounded census (all one-rule systems at its bounds, a sample of two-rule systems) comparing
//! the words reached by breadth-first search with the words the checker accepts.
//!
//! Scope: sound and complete for the supplied rule system and certificate language. This is
//! not the Omega engine.
//! New code; nothing is copied from a legacy repository.

pub type Word = Vec<u32>;
pub type Rules = Vec<(Word, Word)>;
pub type Move = (u32, u32);

/// Remove `l` from the front of `w`, if `w` starts with `l`.
pub fn strip_prefix<'a>(l: &[u32], w: &'a [u32]) -> Option<&'a [u32]> {
    w.strip_prefix(l)
}

/// One move: rule `m.0` at offset `m.1`. Mirrors `applyMove`: an offset past the end
/// behaves as `List.drop` / `List.take` do (empty rest, whole word as prefix).
pub fn apply_move(rules: &Rules, w: &[u32], m: Move) -> Option<Word> {
    let (l, r) = rules.get(m.0 as usize)?;
    let k = (m.1 as usize).min(w.len());
    let rest = strip_prefix(l, &w[k..])?;
    let mut out = w[..k].to_vec();
    out.extend_from_slice(r);
    out.extend_from_slice(rest);
    Some(out)
}

pub fn run(rules: &Rules, s: &[u32], cert: &[Move]) -> Option<Word> {
    let mut w = s.to_vec();
    for &m in cert {
        w = apply_move(rules, &w, m)?;
    }
    Some(w)
}

pub fn check(rules: &Rules, s: &[u32], t: &[u32], cert: &[Move]) -> bool {
    run(rules, s, cert).as_deref() == Some(t)
}

// ---- Section 2: the inputs are words ----
//
// Lean's marks are `Nat`; here they are `u32`, so shifting a mark up by one can overflow.
// Every encoder is checked and refuses a mark it cannot shift, instead of wrapping into the
// separator `0`. Bounds, accounting for nesting:
// * `encode_words`, `encode_rules`, `encode_cert`: every mark (and every move entry) at most
//   `MAX_MARK_ONCE = u32::MAX - 1` (one shift);
// * `encode_input`: the words `s` and `t` at most `MAX_MARK_ONCE`, but rule marks and move
//   entries at most `MAX_MARK_NESTED = u32::MAX - 2`, because the rules and the certificate
//   are encoded once on their own and again as fields of the input (two shifts).
// Within these bounds every value round-trips; outside them the encoder returns an error.

/// Largest mark that one shift can carry.
pub const MAX_MARK_ONCE: u32 = u32::MAX - 1;
/// Largest rule mark or move entry that `encode_input` can carry (two shifts).
pub const MAX_MARK_NESTED: u32 = u32::MAX - 2;

/// A mark too large to encode, with where it was found.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EncodeError {
    pub mark: u32,
    pub bound: u32,
}

/// Encode a list of words: each word shifted up by one, then `0`. Refuses a mark above
/// `MAX_MARK_ONCE`.
pub fn encode_words(ws: &[Word]) -> Result<Word, EncodeError> {
    let mut out = Vec::new();
    for w in ws {
        for &a in w {
            out.push(a.checked_add(1).ok_or(EncodeError { mark: a, bound: MAX_MARK_ONCE })?);
        }
        out.push(0);
    }
    Ok(out)
}

pub fn decode_words(w: &[u32]) -> Option<Vec<Word>> {
    let mut out = Vec::new();
    let mut cur = Vec::new();
    for &a in w {
        if a == 0 {
            out.push(std::mem::take(&mut cur));
        } else {
            cur.push(a - 1);
        }
    }
    if cur.is_empty() { Some(out) } else { None }
}

pub fn encode_rules(rules: &Rules) -> Result<Word, EncodeError> {
    let ws: Vec<Word> = rules.iter().flat_map(|(l, r)| [l.clone(), r.clone()]).collect();
    encode_words(&ws)
}

pub fn decode_rules(w: &[u32]) -> Option<Rules> {
    let ws = decode_words(w)?;
    if ws.len() % 2 != 0 {
        return None;
    }
    Some(ws.chunks(2).map(|c| (c[0].clone(), c[1].clone())).collect())
}

pub fn encode_cert(cert: &[Move]) -> Result<Word, EncodeError> {
    let ws: Vec<Word> = cert.iter().map(|&(i, k)| vec![i, k]).collect();
    encode_words(&ws)
}

pub fn decode_cert(w: &[u32]) -> Option<Vec<Move>> {
    decode_words(w)?
        .into_iter()
        .map(|m| if m.len() == 2 { Some((m[0], m[1])) } else { None })
        .collect()
}

/// The whole input as one word. Refuses (with the bound that was exceeded) a rule mark or
/// move entry above `MAX_MARK_NESTED`, or a mark of `s` or `t` above `MAX_MARK_ONCE`.
pub fn encode_input(rules: &Rules, s: &[u32], t: &[u32], cert: &[Move]) -> Result<Word, EncodeError> {
    fn over(bound: u32, marks: impl IntoIterator<Item = u32>) -> Result<(), EncodeError> {
        match marks.into_iter().find(|&a| a > bound) {
            Some(mark) => Err(EncodeError { mark, bound }),
            None => Ok(()),
        }
    }
    over(MAX_MARK_NESTED, rules.iter().flat_map(|(l, r)| l.iter().chain(r.iter())).copied())?;
    over(MAX_MARK_NESTED, cert.iter().flat_map(|&(i, k)| [i, k]))?;
    over(MAX_MARK_ONCE, s.iter().chain(t.iter()).copied())?;
    encode_words(&[encode_rules(rules)?, s.to_vec(), t.to_vec(), encode_cert(cert)?])
}

pub fn check_word(input: &[u32]) -> bool {
    let Some(fields) = decode_words(input) else { return false };
    let [er, s, t, ec] = fields.as_slice() else { return false };
    match (decode_rules(er), decode_cert(ec)) {
        (Some(rules), Some(cert)) => check(&rules, s, t, &cert),
        _ => false,
    }
}

/// Every word reachable from `s` in at most `depth` steps, each with one certificate found
/// by breadth-first search over all moves.
pub fn reach_with_certificates(
    rules: &Rules,
    s: &[u32],
    depth: usize,
) -> std::collections::BTreeMap<Word, Vec<Move>> {
    use std::collections::BTreeMap;
    let mut seen: BTreeMap<Word, Vec<Move>> = BTreeMap::new();
    seen.insert(s.to_vec(), Vec::new());
    let mut frontier = vec![s.to_vec()];
    for _ in 0..depth {
        let mut next = Vec::new();
        for w in &frontier {
            let cert = seen[w].clone();
            for i in 0..rules.len() as u32 {
                for k in 0..=w.len() as u32 {
                    if let Some(w2) = apply_move(rules, w, (i, k)) {
                        if !seen.contains_key(&w2) {
                            let mut c = cert.clone();
                            c.push((i, k));
                            seen.insert(w2.clone(), c);
                            next.push(w2);
                        }
                    }
                }
            }
        }
        frontier = next;
    }
    seen
}

#[cfg(test)]
mod tests {
    use super::*;

    fn swap_rules() -> Rules {
        vec![(vec![1, 2], vec![2, 1])]
    }

    #[test]
    fn swap_certificate_accepted() {
        assert!(check(&swap_rules(), &[1, 2, 2], &[2, 2, 1], &[(0, 0), (0, 1)]));
    }

    #[test]
    fn refusals_match_lean_fixtures() {
        let r = swap_rules();
        assert_eq!(apply_move(&r, &[1, 2], (1, 0)), None); // move_past_rules_refused
        assert_eq!(apply_move(&r, &[1, 2], (0, 1)), None); // move_wrong_offset_refused
        assert!(!check(&r, &[1, 2, 2], &[2, 1, 2], &[(0, 0), (0, 1)])); // wrong_target_refused
        assert!(!check_word(&[5, 0])); // malformed_input_refused
    }

    #[test]
    fn swap_input_word_matches_lean() {
        let w = encode_input(&swap_rules(), &[1, 2, 2], &[2, 2, 1], &[(0, 0), (0, 1)]).unwrap();
        // The same word is stated in Lean as swap_input_word.
        assert_eq!(w, SWAP_INPUT_WORD.to_vec());
        assert!(check_word(&w));
    }

    pub const SWAP_INPUT_WORD: &[u32] = &[
        3, 4, 1, 4, 3, 1, 0, 2, 3, 3, 0, 3, 3, 2, 0, 2, 2, 1, 2, 3, 1, 0,
    ];

    #[test]
    fn round_trips() {
        let r: Rules = vec![(vec![], vec![0]), (vec![3, 0], vec![])];
        assert_eq!(decode_rules(&encode_rules(&r).unwrap()), Some(r));
        let c = vec![(0, 5), (2, 0)];
        assert_eq!(decode_cert(&encode_cert(&c).unwrap()), Some(c));
        let ws = vec![vec![], vec![0, 0], vec![7]];
        assert_eq!(decode_words(&encode_words(&ws).unwrap()), Some(ws));
    }

    // ---- 73-B: the encoders refuse marks they cannot shift ----

    #[test]
    fn one_shift_boundary() {
        // Reviewed: encode_words([[u32::MAX]]) wrapped to [0, 0], decoding as [[], []].
        assert_eq!(
            encode_words(&[vec![u32::MAX]]),
            Err(EncodeError { mark: u32::MAX, bound: MAX_MARK_ONCE })
        );
        let ws = vec![vec![MAX_MARK_ONCE, 0]];
        assert_eq!(decode_words(&encode_words(&ws).unwrap()), Some(ws));
        let r: Rules = vec![(vec![MAX_MARK_ONCE], vec![0])];
        assert_eq!(decode_rules(&encode_rules(&r).unwrap()), Some(r));
        let c = vec![(MAX_MARK_ONCE, 0)];
        assert_eq!(decode_cert(&encode_cert(&c).unwrap()), Some(c));
        assert!(encode_rules(&vec![(vec![u32::MAX], vec![])]).is_err());
        assert!(encode_cert(&[(0, u32::MAX)]).is_err());
    }

    #[test]
    fn nested_boundary_in_the_whole_input() {
        // Reviewed: rules [([u32::MAX - 1], [0])], start [u32::MAX - 1], target [0],
        // certificate [(0, 0)]: check accepted it while check_word on the wrapped encoding
        // refused it. Now the encoder refuses it instead of wrapping.
        let rules: Rules = vec![(vec![MAX_MARK_ONCE], vec![0])];
        let (s, t, c) = (vec![MAX_MARK_ONCE], vec![0], vec![(0, 0)]);
        assert!(check(&rules, &s, &t, &c));
        assert_eq!(
            encode_input(&rules, &s, &t, &c),
            Err(EncodeError { mark: MAX_MARK_ONCE, bound: MAX_MARK_NESTED })
        );
        // A move entry above the nested bound is refused the same way.
        assert!(encode_input(&vec![(vec![0], vec![])], &[0], &[], &[(0, MAX_MARK_ONCE)]).is_err());
        // A word mark above the one-shift bound is refused.
        assert!(encode_input(&vec![], &[u32::MAX], &[u32::MAX], &[]).is_err());
        // At the nested bound everything round-trips and check_word agrees with check.
        let rules: Rules = vec![(vec![MAX_MARK_NESTED], vec![0])];
        let (s, t, c) = (vec![MAX_MARK_ONCE, MAX_MARK_NESTED], vec![MAX_MARK_ONCE, 0], vec![(0, 1)]);
        assert!(check(&rules, &s, &t, &c));
        let w = encode_input(&rules, &s, &t, &c).unwrap();
        assert!(!w[..w.len() - 1].is_empty());
        assert!(check_word(&w));
        let fields = decode_words(&w).unwrap();
        assert_eq!(decode_rules(&fields[0]), Some(rules));
        assert_eq!(fields[1], s);
        assert_eq!(fields[2], t);
        assert_eq!(decode_cert(&fields[3]), Some(c));
    }

    /// Bounded census: over all 49 one-rule systems whose sides are words of length at most 2
    /// over marks {0, 1}, a sample of 70 two-rule systems (every fifth single rule paired
    /// with every seventh; not exhaustive over two-rule systems), and all 15 start words of
    /// length at most 3, every word
    /// found by search within 3 steps has an accepted certificate, also through `check_word`,
    /// and no certificate is accepted for a target the search does not reach.
    #[test]
    fn census_search_agrees_with_checker() {
        let mut words: Vec<Word> = vec![vec![]];
        for len in 1..=2 {
            let mut add = Vec::new();
            for code in 0..(1u32 << len) {
                add.push((0..len).map(|b| (code >> b) & 1).collect::<Word>());
            }
            words.extend(add);
        }
        let mut systems: Vec<Rules> = Vec::new();
        for l in &words {
            for r in &words {
                systems.push(vec![(l.clone(), r.clone())]);
            }
        }
        let singles = systems.clone();
        for a in singles.iter().step_by(5) {
            for b in singles.iter().step_by(7) {
                systems.push(vec![a[0].clone(), b[0].clone()]);
            }
        }
        let mut starts: Vec<Word> = vec![vec![]];
        for len in 1..=3 {
            for code in 0..(1u32 << len) {
                starts.push((0..len).map(|b| (code >> b) & 1).collect());
            }
        }
        let mut accepted = 0usize;
        for rules in &systems {
            for s in &starts {
                let reached = reach_with_certificates(rules, s, 3);
                for (t, cert) in &reached {
                    assert!(check(rules, s, t, cert));
                    assert!(check_word(&encode_input(rules, s, t, cert).unwrap()));
                    accepted += 1;
                }
                // A one-move certificate accepted for t means t is one step away.
                for i in 0..rules.len() as u32 {
                    for k in 0..=s.len() as u32 + 1 {
                        if let Some(t) = run(rules, s, &[(i, k)]) {
                            assert!(reached.contains_key(&t));
                        }
                    }
                }
            }
        }
        assert!(accepted > 1000, "census too small: {accepted}");
        println!("systems {} starts {} accepted {}", systems.len(), starts.len(), accepted);
    }
}
