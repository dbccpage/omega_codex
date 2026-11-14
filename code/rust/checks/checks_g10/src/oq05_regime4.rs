//! Regime4 contexts, collapse and class count (OQ-05), as finite computations.
//!
//! This is a Rust rendering of the Regime4 functions of
//! `dag/derivations/01_pregenesis/der_19/evidence/minimal_chain/11_oq05_to_oq08_checks.py` (`all_wf_ctxs4`
//! through `step_fresh_unary4`), which the class-count tests exercise. It does
//! not include that file's `check_oq05` .. `check_oq08` drivers, and it is a
//! separate implementation: tests of this module say nothing about the audit
//! script itself or about the Lean development.
//!
//! A regime is `(data, forms, insts, reqs)`: a carrier `0..data`, form
//! arities, derivable instances `(form, args)` and requirement pairs. Two data
//! are collapsed when no well-formed context (a form with at least one hole)
//! distinguishes them by derivability after plugging.

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Regime4 {
    pub data: usize,
    pub forms: Vec<usize>,
    pub insts: Vec<(usize, Vec<usize>)>,
    pub reqs: Vec<(usize, usize)>,
}

impl Regime4 {
    pub fn new(data: usize, forms: &[usize], insts: &[(usize, &[usize])], reqs: &[(usize, usize)]) -> Self {
        Regime4 {
            data,
            forms: forms.to_vec(),
            insts: insts.iter().map(|(f, args)| (*f, args.to_vec())).collect(),
            reqs: reqs.to_vec(),
        }
    }
}

/// A form with slots; `None` is a hole.
pub type Ctx4 = (usize, Vec<Option<usize>>);

/// One update item. Arities and indices are signed so that out-of-range
/// values can be offered and refused.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Item4 {
    NewDatum,
    NewForm(i64),
    NewInst(usize, Vec<usize>),
    NewReq(usize, usize),
}

/// All well-formed contexts: for each form, every slot assignment over
/// `{hole} ∪ 0..data` with at least one hole, holes first in each slot.
pub fn all_wf_ctxs4(regime: &Regime4) -> Vec<Ctx4> {
    let mut options: Vec<Option<usize>> = vec![None];
    options.extend((0..regime.data).map(Some));
    let mut ctxs = Vec::new();
    for (f, &arity) in regime.forms.iter().enumerate() {
        // `options^arity` in lexicographic order, last slot fastest.
        let base = options.len();
        let total = base.checked_pow(arity as u32).expect("context count overflows");
        for n in 0..total {
            let mut slots = vec![None; arity];
            let mut rest = n;
            for slot in slots.iter_mut().rev() {
                *slot = options[rest % base];
                rest /= base;
            }
            if slots.contains(&None) {
                ctxs.push((f, slots));
            }
        }
    }
    ctxs
}

/// Fill every hole of `ctx` with `d`.
pub fn plug4(ctx: &Ctx4, d: usize) -> (usize, Vec<usize>) {
    (ctx.0, ctx.1.iter().map(|s| s.unwrap_or(d)).collect())
}

pub fn derivable4_bool(regime: &Regime4, inst: &(usize, Vec<usize>)) -> bool {
    regime.insts.contains(inst)
}

/// No well-formed context distinguishes `d1` from `d2`.
pub fn collapsed4_bool(regime: &Regime4, d1: usize, d2: usize) -> bool {
    all_wf_ctxs4(regime)
        .iter()
        .all(|ctx| derivable4_bool(regime, &plug4(ctx, d1)) == derivable4_bool(regime, &plug4(ctx, d2)))
}

/// `x` is the least element of its collapse class.
pub fn is_rep4(regime: &Regime4, x: usize) -> bool {
    (0..x).all(|y| !collapsed4_bool(regime, y, x))
}

pub fn regime_class_count4(regime: &Regime4) -> usize {
    (0..regime.data).filter(|&x| is_rep4(regime, x)).count()
}

/// The update "add a unary form and assert it of `target`".
pub fn fresh_unary_delta4(regime: &Regime4, target: usize) -> Vec<Item4> {
    vec![Item4::NewForm(1), Item4::NewInst(regime.forms.len(), vec![target])]
}

/// Apply one item; `None` when it is ill-formed for the regime.
pub fn apply_item4(regime: &Regime4, item: &Item4) -> Option<Regime4> {
    let mut next = regime.clone();
    match item {
        Item4::NewDatum => next.data += 1,
        Item4::NewForm(k) => {
            if *k < 1 {
                return None;
            }
            next.forms.push(usize::try_from(*k).ok()?);
        }
        Item4::NewInst(f, args) => {
            if *f >= regime.forms.len() || args.len() != regime.forms[*f] || args.iter().any(|&x| x >= regime.data) {
                return None;
            }
            let inst = (*f, args.clone());
            if !next.insts.contains(&inst) {
                next.insts.push(inst);
            }
        }
        Item4::NewReq(i, j) => {
            if *i >= regime.data || *j >= regime.data || i == j {
                return None;
            }
            if !next.reqs.contains(&(*i, *j)) {
                next.reqs.push((*i, *j));
            }
        }
    }
    Some(next)
}

/// Apply the items in order; `None` as soon as one is refused.
pub fn apply_delta4(regime: &Regime4, delta: &[Item4]) -> Option<Regime4> {
    let mut current = regime.clone();
    for item in delta {
        current = apply_item4(&current, item)?;
    }
    Some(current)
}

/// Add a unary form asserted of `target`, without range checks.
pub fn step_fresh_unary4(regime: &Regime4, target: usize) -> Regime4 {
    let mut next = regime.clone();
    let inst = (regime.forms.len(), vec![target]);
    next.forms.push(1);
    if !next.insts.contains(&inst) {
        next.insts.push(inst);
    }
    next
}
