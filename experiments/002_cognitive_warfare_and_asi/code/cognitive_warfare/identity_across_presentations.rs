//! Test civ slice 2 (DER-10604): identity across presentations.
//!
//! Rust twin of `fm/lean/CognitiveWarfare/TestCiv/IdentityAcrossPresentations.lean`.
//! A candidate identification maps participants of an earlier occurrence
//! (`0..a`) to participants of a later one (`0..b`), partially. [`check`]
//! returns the first listed term it breaks: partial injection, invariant key,
//! preserved relation, or the stated update of a changing feature. Exact
//! integers only.
//!
//! Shape terms (Lean: the fields share the carriers `Fin a` and `Fin b`): the
//! mapping has exactly one entry per earlier participant, `None` for one left
//! unmapped (omitting the index is not the same thing); `key_before` and
//! `feature_before` have that length; `key_after` and `feature_after` share the
//! later length. A table that breaks these is refused as `ShapeMismatch` before
//! anything is indexed.

/// Why an identification is refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The tables do not share the declared carriers.
    ShapeMismatch { what: &'static str, expected: usize, found: usize },
    /// A target outside the later carrier.
    Dangling { from: usize },
    /// Two participants identified with one.
    NotInjective { first: usize, second: usize },
    /// The invariant key changed.
    KeyChanged { from: usize },
    /// A preserved relation reads differently.
    RelationChanged { x: usize, y: usize },
    /// The changing feature does not follow its stated update.
    UpdateBroken { from: usize },
}

/// Terms of one identification.
pub struct Terms<'t> {
    pub key_before: &'t [u64],
    pub key_after: &'t [u64],
    pub rel_before: &'t dyn Fn(usize, usize) -> bool,
    pub rel_after: &'t dyn Fn(usize, usize) -> bool,
    pub feature_before: &'t [i64],
    pub feature_after: &'t [i64],
    /// Stated update: `update(before, after, later participant)`.
    pub update: &'t dyn Fn(i64, i64, usize) -> bool,
}

pub fn check(f: &[Option<usize>], t: &Terms) -> Result<(), Refusal> {
    let a = f.len();
    let b = t.key_after.len();
    for (what, found, expected) in [
        ("key_before", t.key_before.len(), a),
        ("feature_before", t.feature_before.len(), a),
        ("feature_after", t.feature_after.len(), b),
    ] {
        if found != expected {
            return Err(Refusal::ShapeMismatch { what, expected, found });
        }
    }
    for (x, y) in f.iter().enumerate() {
        if let Some(y) = *y {
            if y >= b {
                return Err(Refusal::Dangling { from: x });
            }
        }
    }
    for x in 0..f.len() {
        for x2 in x + 1..f.len() {
            if f[x].is_some() && f[x] == f[x2] {
                return Err(Refusal::NotInjective { first: x, second: x2 });
            }
        }
    }
    for (x, y) in f.iter().enumerate() {
        if let Some(y) = *y {
            if t.key_after[y] != t.key_before[x] {
                return Err(Refusal::KeyChanged { from: x });
            }
        }
    }
    for (x, fx) in f.iter().enumerate() {
        for (x2, fx2) in f.iter().enumerate() {
            if let (Some(y), Some(y2)) = (*fx, *fx2) {
                if (t.rel_before)(x, x2) != (t.rel_after)(y, y2) {
                    return Err(Refusal::RelationChanged { x, y: x2 });
                }
            }
        }
    }
    for (x, y) in f.iter().enumerate() {
        if let Some(y) = *y {
            if !(t.update)(t.feature_before[x], t.feature_after[y], y) {
                return Err(Refusal::UpdateBroken { from: x });
            }
        }
    }
    Ok(())
}

/// All total identifications of `0..a` into `0..b` that keep the key and are
/// injective: more than one means the key alone cannot decide (mistaken
/// identity is possible).
pub fn key_candidates(key_before: &[u64], key_after: &[u64]) -> Vec<Vec<usize>> {
    fn go(i: usize, kb: &[u64], ka: &[u64], cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if i == kb.len() {
            out.push(cur.clone());
            return;
        }
        for y in 0..ka.len() {
            if ka[y] == kb[i] && !cur.contains(&y) {
                cur.push(y);
                go(i + 1, kb, ka, cur, out);
                cur.pop();
            }
        }
    }
    let mut out = Vec::new();
    go(0, key_before, key_after, &mut Vec::new(), &mut out);
    out
}
