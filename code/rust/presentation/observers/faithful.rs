//! DER-41, TFQ-0597, TFQ-0655 — `fm/lean/Math/WitnessedDifference/FaithfulRepresentation.lean`.
//! Mirrors `System`, `Sound`, `Coverage`, `Transport` (`identity`, `comp`),
//! `History`, `scan`, `Fair`, `enumerationPrefix`, `interleave`, `Anchor`,
//! `Frame`, `GuardedStep`, `Reentry`, and the theorems `transported_sound`,
//! `every_history_sound`, `solution_iff_certificate`, `reflected_exhaustion`,
//! `soundness_does_not_give_coverage`, `scan_sound`, `scan_none_iff`,
//! `finite_exhaustion`, `enumeration_prefix_contains`,
//! `fair_certificate_eventually_tested`, `fair_finite_prefix_discovery`,
//! `faithful_fair_search_complete`, `interleave_retains`,
//! `interleave_length_bound`, `reentry_invariants`, `reentry_budget_bound`,
//! `changed_anchor_refused`, `reentry_cannot_reset`,
//! `whole_space_repair_does_not_solve`, `realized_repair_is_sound`.
//!
//! Provenance: new. No Rust source for this module was found at the pinned
//! legacy revisions; the functions follow the Lean definitions on finite
//! witness carriers (`usize` witnesses and answers, Bool acceptance).
//!
//! Soundness and coverage are separate checks, as in Lean. Fuel counts
//! declared steps, not time.

use super::finite::{check_table, Res};

/// A witness system over answers `0..answers`: `accepts[w]`, `decode[w]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WitnessSystem {
    pub accepts: Vec<bool>,
    pub decode: Vec<usize>,
}

impl WitnessSystem {
    pub fn new(accepts: Vec<bool>, decode: Vec<usize>, answers: usize) -> Res<Self> {
        if accepts.len() != decode.len() {
            return Err("witness table shape refused");
        }
        check_table(&decode, answers)?;
        Ok(Self { accepts, decode })
    }
    pub fn witnesses(&self) -> usize {
        self.accepts.len()
    }
    pub fn has_certificate(&self) -> bool {
        self.accepts.iter().any(|&a| a)
    }
}

/// Lean `Sound good S`.
pub fn sound(good: &[bool], s: &WitnessSystem) -> Res<bool> {
    check_table(&s.decode, good.len())?;
    Ok((0..s.witnesses()).all(|w| !s.accepts[w] || good[s.decode[w]]))
}

/// Lean `Coverage good S` for a declared lift `answer -> witness`.
pub fn covers(good: &[bool], s: &WitnessSystem, lift: &[usize]) -> Res<bool> {
    if lift.len() != good.len() {
        return Err("lift shape refused");
    }
    check_table(lift, s.witnesses())?;
    Ok((0..good.len()).all(|x| !good[x] || (s.accepts[lift[x]] && s.decode[lift[x]] == x)))
}

/// Lean `Transport S T`: `back : T.Witness -> S.Witness`, `forth` the other way.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Transport {
    pub back: Vec<usize>,
    pub forth: Vec<usize>,
}

impl Transport {
    pub fn identity(witnesses: usize) -> Self {
        Self { back: (0..witnesses).collect(), forth: (0..witnesses).collect() }
    }
    /// Lean `Transport.comp a b` for `a : S -> T`, `b : T -> U`.
    pub fn comp(&self, b: &Transport) -> Res<Transport> {
        let back = b
            .back
            .iter()
            .map(|&w| self.back.get(w).copied().ok_or("transport composite refused"))
            .collect::<Res<Vec<_>>>()?;
        let forth = self
            .forth
            .iter()
            .map(|&w| b.forth.get(w).copied().ok_or("transport composite refused"))
            .collect::<Res<Vec<_>>>()?;
        Ok(Transport { back, forth })
    }
}

/// The four laws `back_valid`, `forth_valid`, `back_answer`, `forth_answer`.
pub fn is_transport(s: &WitnessSystem, t: &WitnessSystem, tr: &Transport) -> Res<bool> {
    if tr.back.len() != t.witnesses() || tr.forth.len() != s.witnesses() {
        return Err("transport shape refused");
    }
    check_table(&tr.back, s.witnesses())?;
    check_table(&tr.forth, t.witnesses())?;
    let back = (0..t.witnesses())
        .all(|w| !t.accepts[w] || (s.accepts[tr.back[w]] && s.decode[tr.back[w]] == t.decode[w]));
    let forth = (0..s.witnesses())
        .all(|w| !s.accepts[w] || (t.accepts[tr.forth[w]] && t.decode[tr.forth[w]] == s.decode[w]));
    Ok(back && forth)
}

/// Lean `History.transport`: check every step and compose them in order.
/// `systems` has one more entry than `steps`. Refused if a step is not a
/// transport between its neighbours.
pub fn history_transport(systems: &[WitnessSystem], steps: &[Transport]) -> Res<Transport> {
    if systems.is_empty() || systems.len() != steps.len() + 1 {
        return Err("history shape refused");
    }
    let mut total = Transport::identity(systems[0].witnesses());
    for (i, step) in steps.iter().enumerate() {
        if !is_transport(&systems[i], &systems[i + 1], step)? {
            return Err("history step is not a transport: refused");
        }
        total = total.comp(step)?;
    }
    Ok(total)
}

/// Lean `transported_coverage`: `forth` after the source lift.
pub fn transported_lift(lift: &[usize], tr: &Transport) -> Res<Vec<usize>> {
    lift.iter().map(|&w| tr.forth.get(w).copied().ok_or("lift outside transport refused")).collect()
}

/// Lean `scan`: the first accepted element, if any.
pub fn scan<W: Clone>(accept: impl Fn(&W) -> bool, xs: &[W]) -> Option<W> {
    xs.iter().find(|w| accept(w)).cloned()
}

/// Lean `enumerationPrefix`.
pub fn enumeration_prefix<W>(enumerate: impl Fn(usize) -> W, n: usize) -> Vec<W> {
    (0..n).map(enumerate).collect()
}

/// Lean `interleave`: at most one proposal before each canonical item.
pub fn interleave<W: Clone>(proposals: &[W], canonical: &[W]) -> Vec<W> {
    let mut out = Vec::with_capacity(canonical.len().saturating_mul(2));
    for (i, c) in canonical.iter().enumerate() {
        if let Some(p) = proposals.get(i) {
            out.push(p.clone());
        }
        out.push(c.clone());
    }
    out
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Anchor {
    pub problem: String,
    pub assumptions: Vec<String>,
    pub authorization: Vec<String>,
    pub witness_root: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Frame {
    pub anchor: Anchor,
    pub spent: u64,
    pub ceiling: u64,
}

/// Lean `GuardedStep a b`.
pub fn guarded_step(a: &Frame, b: &Frame) -> bool {
    b.anchor == a.anchor
        && b.ceiling == a.ceiling
        && a.spent.checked_add(1) == Some(b.spent)
        && b.spent <= b.ceiling
}

/// One guarded reentry from `a`; refused when the ceiling would be exceeded.
pub fn reenter(a: &Frame) -> Res<Frame> {
    let spent = a.spent.checked_add(1).ok_or("spent overflow refused")?;
    if spent > a.ceiling {
        return Err("reentry beyond ceiling refused");
    }
    Ok(Frame { anchor: a.anchor.clone(), spent, ceiling: a.ceiling })
}

/// Lean `Reentry a b n` along a declared chain of frames starting at `a`:
/// returns `n`, refused when a link is not a `GuardedStep`.
pub fn reentry_length(a: &Frame, chain: &[Frame]) -> Res<u64> {
    let mut current = a;
    let mut n: u64 = 0;
    for next in chain {
        if !guarded_step(current, next) {
            return Err("not a guarded step: refused");
        }
        current = next;
        n = n.checked_add(1).ok_or("length overflow refused")?;
    }
    Ok(n)
}

/// First half of `whole_space_repair_does_not_solve`: over all integers a
/// defect has a formal repair `b` with `defect - b = 0`.
pub fn formal_repair(defect: i128) -> Res<i128> {
    let b = defect;
    match defect.checked_sub(b) {
        Some(0) => Ok(b),
        _ => Err("repair arithmetic refused"),
    }
}

/// `realized_repair_is_sound`: decode a candidate only when its defect is
/// zero; with `sound` candidates the result is a good answer.
pub fn realized_answer(zero: &[bool], decode: &[usize], c: usize) -> Res<usize> {
    if zero.len() != decode.len() {
        return Err("candidate table shape refused");
    }
    match zero.get(c) {
        Some(true) => Ok(decode[c]),
        Some(false) => Err("candidate defect is not zero: refused"),
        None => Err("candidate outside carrier refused"),
    }
}
