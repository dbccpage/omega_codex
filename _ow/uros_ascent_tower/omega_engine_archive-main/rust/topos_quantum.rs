// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l079__topos_quantum.rs bytes=11733 sha256=81c5aac6407ffd926f179ead64e14e22cec4a0bed9fd6c9728c569e7d5676161
//! --- yaml
//! title: topos_quantum
//! file_name: topos_quantum.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l079/topos_quantum.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: 9a6e00b5775b4500f2449b888e16d1673851b43b84f029b8d98ab28137d8485f
//! version: 1
//! ---
//! Topos Quantum Theory (Isham–Döring–Butterfield): context category V(N),
//! spectral presheaf Σ, daseinisation, and Heyting-valued verdicts for the FSP.

use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

use crate::ascent::lambdas::l096::heyting::{ContextTruth, HeytingValue};

// ---------------------------------------------------------------------------
// 1. Context category V(N) — commutative subalgebras as "classical snapshots"
// ---------------------------------------------------------------------------

/// A classical context: a set of commuting observables (e.g. fermionic mode operators).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Context {
    pub id: usize,
    pub label: String,
    /// Indices of observables that commute in this context.
    pub observables: Vec<usize>,
}

/// The poset of contexts: V_i ⊆ V_j encoded as inclusions.
#[derive(Clone, Debug, Default)]
pub struct ContextCategory {
    pub contexts: BTreeMap<usize, Context>,
    /// (i, j) => true if context i is included in context j (V_i ⊆ V_j).
    pub inclusions: BTreeMap<(usize, usize), bool>,
}

impl ContextCategory {
    pub fn new() -> Self {
        ContextCategory::default()
    }

    pub fn add_context(&mut self, ctx: Context) {
        self.contexts.insert(ctx.id, ctx);
    }

    pub fn add_inclusion(&mut self, smaller: usize, larger: usize) {
        self.inclusions.insert((smaller, larger), true);
    }

    /// All context ids (universe for ContextTruth).
    pub fn universe(&self) -> BTreeSet<usize> {
        self.contexts.keys().copied().collect()
    }

    pub fn get(&self, id: usize) -> Option<&Context> {
        self.contexts.get(&id)
    }
}

// ---------------------------------------------------------------------------
// 2. Spectrum — Gel'fand spectrum at a context (simplified)
// ---------------------------------------------------------------------------

/// A point in the Gel'fand spectrum: assignment of eigenvalues to observables in a context.
/// For finite dimensions we use discrete indices (eigenvalue index per observable).
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct Spectrum {
    /// observable_id -> eigenvalue index (0..dim).
    pub assignments: BTreeMap<usize, usize>,
}

impl Spectrum {
    pub fn new(assignments: BTreeMap<usize, usize>) -> Self {
        Spectrum { assignments }
    }

    /// Restrict to a subcontext (smaller set of observables).
    pub fn restrict(&self, observable_ids: &BTreeSet<usize>) -> Spectrum {
        let assignments: BTreeMap<usize, usize> = self
            .assignments
            .iter()
            .filter(|(k, _)| observable_ids.contains(k))
            .map(|(k, v)| (*k, *v))
            .collect();
        Spectrum { assignments }
    }
}

// ---------------------------------------------------------------------------
// 3. Spectral presheaf Σ: V(N)^op → Set
// ---------------------------------------------------------------------------

/// The spectral presheaf: to each context V assign its Gel'fand spectrum (set of characters).
#[derive(Clone, Debug)]
pub struct SpectralPresheaf {
    pub context_cat: ContextCategory,
    /// context_id -> list of spectrum points at that context.
    pub spectra: BTreeMap<usize, Vec<Spectrum>>,
}

impl SpectralPresheaf {
    pub fn new(context_cat: ContextCategory) -> Self {
        SpectralPresheaf {
            spectra: BTreeMap::new(),
            context_cat,
        }
    }

    pub fn set_spectrum(&mut self, context_id: usize, points: Vec<Spectrum>) {
        self.spectra.insert(context_id, points);
    }

    /// Restriction: Σ(V_j) → Σ(V_i) when V_i ⊆ V_j (forget extra observables).
    pub fn restrict(&self, from_context_id: usize, to_context_id: usize) -> Option<Vec<Spectrum>> {
        if !*self
            .context_cat
            .inclusions
            .get(&(to_context_id, from_context_id))
            .unwrap_or(&false)
        {
            return None;
        }
        let to_ctx = self.context_cat.get(to_context_id)?;
        let obs: BTreeSet<usize> = to_ctx.observables.iter().copied().collect();
        let from_points = self.spectra.get(&from_context_id)?;
        let restricted: Vec<Spectrum> = from_points.iter().map(|s| s.restrict(&obs)).collect();
        Some(restricted)
    }
}

// ---------------------------------------------------------------------------
// 4. Projection and daseinisation
// ---------------------------------------------------------------------------

/// A projection in the observable algebra (proposition).
/// Simplified: we identify with a set of observable indices and an eigenspace (subset of eigenvalues).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Projection {
    /// Observables this projection refers to.
    pub observables: Vec<usize>,
    /// For each observable, the set of eigenvalue indices that are in the support (e.g. 0 = "eigenvalue 0").
    pub eigenspace: BTreeMap<usize, BTreeSet<usize>>,
}

impl Projection {
    pub fn new(observables: Vec<usize>, eigenspace: BTreeMap<usize, BTreeSet<usize>>) -> Self {
        Projection {
            observables,
            eigenspace,
        }
    }

    /// Whether this projection is below another (P ≤ Q means P implies Q in the lattice).
    pub fn below(&self, other: &Projection) -> bool {
        {
            let mut __iter = (&other.eigenspace).into_iter();
            loop {
                match __iter.next() {
                    Some((obs, set)) => {
                        if let Some(self_set) = self.eigenspace.get(obs) {
                            if !self_set.is_subset(set) {
                                return false;
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        true
    }
}

/// Inner daseinisation: δⁱ(P)_V = greatest projection in context V that is below P.
/// In our finite setting: restrict P to observables in V and keep the same eigenspace for those.
pub fn inner_daseinise(projection: &Projection, context: &Context) -> Projection {
    let observables: Vec<usize> = projection
        .observables
        .iter()
        .filter(|o| context.observables.contains(o))
        .copied()
        .collect();
    let eigenspace: BTreeMap<usize, BTreeSet<usize>> = projection
        .eigenspace
        .iter()
        .filter(|(k, _)| context.observables.contains(k))
        .map(|(k, v)| (*k, v.clone()))
        .collect();
    Projection::new(observables, eigenspace)
}

// ---------------------------------------------------------------------------
// 5. Topos verdict — Heyting-valued replacement for Boolean verdicts
// ---------------------------------------------------------------------------

/// Verdict in the topos: truth per context and global Heyting value.
/// Replaces `is_stoquastic: bool` with context-dependent truth.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ToposVerdict {
    /// For each context id, whether the proposition (e.g. "stoquastic") holds.
    pub truth_value: BTreeMap<usize, bool>,
    /// Global Heyting value (Top = all contexts, Bot = none, Many = some).
    pub global_truth: HeytingValue,
    /// Context ids where the sign problem is obstructed (proposition false).
    pub obstructed_contexts: Vec<usize>,
}

impl ToposVerdict {
    pub fn new(truth_value: BTreeMap<usize, bool>, universe: &BTreeSet<usize>) -> Self {
        let true_in: BTreeSet<usize> = truth_value
            .iter()
            .filter(|(_, &v)| v)
            .map(|(&k, _)| k)
            .collect();
        let n_true = true_in.len();
        let n_total = universe.len();
        let global_truth = if n_true == 0 {
            HeytingValue::Bot
        } else if n_true == n_total {
            HeytingValue::Top
        } else {
            HeytingValue::Many
        };
        let obstructed_contexts: Vec<usize> = universe.difference(&true_in).copied().collect();
        ToposVerdict {
            truth_value,
            global_truth,
            obstructed_contexts,
        }
    }

    /// Build from ContextTruth.
    pub fn from_context_truth(ct: &ContextTruth) -> Self {
        let truth_value: BTreeMap<usize, bool> = ct
            .universe
            .iter()
            .map(|&id| (id, ct.true_in.contains(&id)))
            .collect();
        Self::new(truth_value, &ct.universe)
    }
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn context_category_universe() {
        let mut cat = ContextCategory::new();
        cat.add_context(Context {
            id: 0,
            label: "V0".into(),
            observables: vec![0, 1],
        });
        cat.add_context(Context {
            id: 1,
            label: "V1".into(),
            observables: vec![0, 1, 2],
        });
        cat.add_inclusion(0, 1);
        let u = cat.universe();
        assert!(u.contains(&0));
        assert!(u.contains(&1));
    }

    #[test]
    fn spectrum_restrict() {
        let mut a = BTreeMap::new();
        a.insert(0, 1);
        a.insert(1, 0);
        a.insert(2, 1);
        let s = Spectrum::new(a);
        let obs: BTreeSet<usize> = [0, 1].into_iter().collect();
        let r = s.restrict(&obs);
        assert_eq!(r.assignments.len(), 2);
        assert_eq!(r.assignments.get(&0), Some(&1));
        assert_eq!(r.assignments.get(&1), Some(&0));
    }

    #[test]
    fn inner_daseinise_restricts_to_context() {
        let p = Projection::new(
            vec![0, 1, 2],
            BTreeMap::from([
                (0, BTreeSet::from([0])),
                (1, BTreeSet::from([1])),
                (2, BTreeSet::from([0])),
            ]),
        );
        let ctx = Context {
            id: 0,
            label: "V".into(),
            observables: vec![0, 1],
        };
        let d = inner_daseinise(&p, &ctx);
        assert!(d.observables.iter().all(|o| ctx.observables.contains(o)));
        assert_eq!(d.eigenspace.len(), 2);
    }

    #[test]
    fn topos_verdict_from_truth() {
        let u: BTreeSet<usize> = [0, 1, 2].into_iter().collect();
        let truth_value = BTreeMap::from([(0, true), (1, false), (2, true)]);
        let v = ToposVerdict::new(truth_value, &u);
        assert_eq!(v.global_truth, HeytingValue::Many);
        assert_eq!(v.obstructed_contexts, vec![1]);
    }

    #[test]
    fn topos_verdict_from_context_truth() {
        let u: BTreeSet<usize> = [0, 1].into_iter().collect();
        let ct = ContextTruth::from_true_in(u.clone(), [0].into_iter().collect());
        let v = ToposVerdict::from_context_truth(&ct);
        assert_eq!(v.global_truth, HeytingValue::Many);
        assert_eq!(v.obstructed_contexts, vec![1]);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l079__topos_quantum.rs
// --- begin source: omega_engine_v0/topos_quantum.rs bytes=11342 sha256=626bbc8d78eef25fec82f13b068a235ec984644e89fec077d535cc7a470dd24f
//! --- yaml
//! title: topos_quantum
//! file_name: topos_quantum.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/topos_quantum.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//! Topos Quantum Theory (Isham–Döring–Butterfield): context category V(N),
//! spectral presheaf Σ, daseinisation, and Heyting-valued verdicts for the FSP.

use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

use crate::catkit::heyting::{ContextTruth, HeytingValue};

// ---------------------------------------------------------------------------
// 1. Context category V(N) — commutative subalgebras as "classical snapshots"
// ---------------------------------------------------------------------------

/// A classical context: a set of commuting observables (e.g. fermionic mode operators).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Context {
    pub id: usize,
    pub label: String,
    /// Indices of observables that commute in this context.
    pub observables: Vec<usize>,
}

/// The poset of contexts: V_i ⊆ V_j encoded as inclusions.
#[derive(Clone, Debug, Default)]
pub struct ContextCategory {
    pub contexts: BTreeMap<usize, Context>,
    /// (i, j) => true if context i is included in context j (V_i ⊆ V_j).
    pub inclusions: BTreeMap<(usize, usize), bool>,
}

impl ContextCategory {
    pub fn new() -> Self {
        ContextCategory::default()
    }

    pub fn add_context(&mut self, ctx: Context) {
        self.contexts.insert(ctx.id, ctx);
    }

    pub fn add_inclusion(&mut self, smaller: usize, larger: usize) {
        self.inclusions.insert((smaller, larger), true);
    }

    /// All context ids (universe for ContextTruth).
    pub fn universe(&self) -> BTreeSet<usize> {
        self.contexts.keys().copied().collect()
    }

    pub fn get(&self, id: usize) -> Option<&Context> {
        self.contexts.get(&id)
    }
}

// ---------------------------------------------------------------------------
// 2. Spectrum — Gel'fand spectrum at a context (simplified)
// ---------------------------------------------------------------------------

/// A point in the Gel'fand spectrum: assignment of eigenvalues to observables in a context.
/// For finite dimensions we use discrete indices (eigenvalue index per observable).
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct Spectrum {
    /// observable_id -> eigenvalue index (0..dim).
    pub assignments: BTreeMap<usize, usize>,
}

impl Spectrum {
    pub fn new(assignments: BTreeMap<usize, usize>) -> Self {
        Spectrum { assignments }
    }

    /// Restrict to a subcontext (smaller set of observables).
    pub fn restrict(&self, observable_ids: &BTreeSet<usize>) -> Spectrum {
        let assignments: BTreeMap<usize, usize> = self
            .assignments
            .iter()
            .filter(|(k, _)| observable_ids.contains(k))
            .map(|(k, v)| (*k, *v))
            .collect();
        Spectrum { assignments }
    }
}

// ---------------------------------------------------------------------------
// 3. Spectral presheaf Σ: V(N)^op → Set
// ---------------------------------------------------------------------------

/// The spectral presheaf: to each context V assign its Gel'fand spectrum (set of characters).
#[derive(Clone, Debug)]
pub struct SpectralPresheaf {
    pub context_cat: ContextCategory,
    /// context_id -> list of spectrum points at that context.
    pub spectra: BTreeMap<usize, Vec<Spectrum>>,
}

impl SpectralPresheaf {
    pub fn new(context_cat: ContextCategory) -> Self {
        SpectralPresheaf {
            spectra: BTreeMap::new(),
            context_cat,
        }
    }

    pub fn set_spectrum(&mut self, context_id: usize, points: Vec<Spectrum>) {
        self.spectra.insert(context_id, points);
    }

    /// Restriction: Σ(V_j) → Σ(V_i) when V_i ⊆ V_j (forget extra observables).
    pub fn restrict(&self, from_context_id: usize, to_context_id: usize) -> Option<Vec<Spectrum>> {
        if !*self.context_cat.inclusions.get(&(to_context_id, from_context_id)).unwrap_or(&false) {
            return None;
        }
        let to_ctx = self.context_cat.get(to_context_id)?;
        let obs: BTreeSet<usize> = to_ctx.observables.iter().copied().collect();
        let from_points = self.spectra.get(&from_context_id)?;
        let restricted: Vec<Spectrum> = from_points
            .iter()
            .map(|s| s.restrict(&obs))
            .collect();
        Some(restricted)
    }
}

// ---------------------------------------------------------------------------
// 4. Projection and daseinisation
// ---------------------------------------------------------------------------

/// A projection in the observable algebra (proposition).
/// Simplified: we identify with a set of observable indices and an eigenspace (subset of eigenvalues).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Projection {
    /// Observables this projection refers to.
    pub observables: Vec<usize>,
    /// For each observable, the set of eigenvalue indices that are in the support (e.g. 0 = "eigenvalue 0").
    pub eigenspace: BTreeMap<usize, BTreeSet<usize>>,
}

impl Projection {
    pub fn new(observables: Vec<usize>, eigenspace: BTreeMap<usize, BTreeSet<usize>>) -> Self {
        Projection {
            observables,
            eigenspace,
        }
    }

    /// Whether this projection is below another (P ≤ Q means P implies Q in the lattice).
    pub fn below(&self, other: &Projection) -> bool {
        for (obs, set) in &other.eigenspace {
            if let Some(self_set) = self.eigenspace.get(obs) {
                if !self_set.is_subset(set) {
                    return false;
                }
            }
        }
        true
    }
}

/// Inner daseinisation: δⁱ(P)_V = greatest projection in context V that is below P.
/// In our finite setting: restrict P to observables in V and keep the same eigenspace for those.
pub fn inner_daseinise(projection: &Projection, context: &Context) -> Projection {
    let observables: Vec<usize> = projection
        .observables
        .iter()
        .filter(|o| context.observables.contains(o))
        .copied()
        .collect();
    let eigenspace: BTreeMap<usize, BTreeSet<usize>> = projection
        .eigenspace
        .iter()
        .filter(|(k, _)| context.observables.contains(k))
        .map(|(k, v)| (*k, v.clone()))
        .collect();
    Projection::new(observables, eigenspace)
}

// ---------------------------------------------------------------------------
// 5. Topos verdict — Heyting-valued replacement for Boolean verdicts
// ---------------------------------------------------------------------------

/// Verdict in the topos: truth per context and global Heyting value.
/// Replaces `is_stoquastic: bool` with context-dependent truth.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ToposVerdict {
    /// For each context id, whether the proposition (e.g. "stoquastic") holds.
    pub truth_value: BTreeMap<usize, bool>,
    /// Global Heyting value (Top = all contexts, Bot = none, Many = some).
    pub global_truth: HeytingValue,
    /// Context ids where the sign problem is obstructed (proposition false).
    pub obstructed_contexts: Vec<usize>,
}

impl ToposVerdict {
    pub fn new(truth_value: BTreeMap<usize, bool>, universe: &BTreeSet<usize>) -> Self {
        let true_in: BTreeSet<usize> = truth_value
            .iter()
            .filter(|(_, &v)| v)
            .map(|(&k, _)| k)
            .collect();
        let n_true = true_in.len();
        let n_total = universe.len();
        let global_truth = if n_true == 0 {
            HeytingValue::Bot
        } else if n_true == n_total {
            HeytingValue::Top
        } else {
            HeytingValue::Many
        };
        let obstructed_contexts: Vec<usize> = universe
            .difference(&true_in)
            .copied()
            .collect();
        ToposVerdict {
            truth_value,
            global_truth,
            obstructed_contexts,
        }
    }

    /// Build from ContextTruth.
    pub fn from_context_truth(ct: &ContextTruth) -> Self {
        let truth_value: BTreeMap<usize, bool> = ct
            .universe
            .iter()
            .map(|&id| (id, ct.true_in.contains(&id)))
            .collect();
        Self::new(truth_value, &ct.universe)
    }
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn context_category_universe() {
        let mut cat = ContextCategory::new();
        cat.add_context(Context {
            id: 0,
            label: "V0".into(),
            observables: vec![0, 1],
        });
        cat.add_context(Context {
            id: 1,
            label: "V1".into(),
            observables: vec![0, 1, 2],
        });
        cat.add_inclusion(0, 1);
        let u = cat.universe();
        assert!(u.contains(&0));
        assert!(u.contains(&1));
    }

    #[test]
    fn spectrum_restrict() {
        let mut a = BTreeMap::new();
        a.insert(0, 1);
        a.insert(1, 0);
        a.insert(2, 1);
        let s = Spectrum::new(a);
        let obs: BTreeSet<usize> = [0, 1].into_iter().collect();
        let r = s.restrict(&obs);
        assert_eq!(r.assignments.len(), 2);
        assert_eq!(r.assignments.get(&0), Some(&1));
        assert_eq!(r.assignments.get(&1), Some(&0));
    }

    #[test]
    fn inner_daseinise_restricts_to_context() {
        let p = Projection::new(
            vec![0, 1, 2],
            BTreeMap::from([
                (0, BTreeSet::from([0])),
                (1, BTreeSet::from([1])),
                (2, BTreeSet::from([0])),
            ]),
        );
        let ctx = Context {
            id: 0,
            label: "V".into(),
            observables: vec![0, 1],
        };
        let d = inner_daseinise(&p, &ctx);
        assert!(d.observables.iter().all(|o| ctx.observables.contains(o)));
        assert_eq!(d.eigenspace.len(), 2);
    }

    #[test]
    fn topos_verdict_from_truth() {
        let u: BTreeSet<usize> = [0, 1, 2].into_iter().collect();
        let truth_value = BTreeMap::from([(0, true), (1, false), (2, true)]);
        let v = ToposVerdict::new(truth_value, &u);
        assert_eq!(v.global_truth, HeytingValue::Many);
        assert_eq!(v.obstructed_contexts, vec![1]);
    }

    #[test]
    fn topos_verdict_from_context_truth() {
        let u: BTreeSet<usize> = [0, 1].into_iter().collect();
        let ct = ContextTruth::from_true_in(u.clone(), [0].into_iter().collect());
        let v = ToposVerdict::from_context_truth(&ct);
        assert_eq!(v.global_truth, HeytingValue::Many);
        assert_eq!(v.obstructed_contexts, vec![1]);
    }
}
// --- end source: omega_engine_v0/topos_quantum.rs
