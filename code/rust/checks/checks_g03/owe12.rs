//! Transition models of the OWE-12 cost replay: the represented world, the single-ledger
//! full world with gate costs, the dual-ledger and four-pool multi-ledger variants, the
//! replenishment protocol, and the simplified guarded HWorld.
//!
//! These are executable finite models written to match the definitions in
//! fm/lean/Studies/AdmissionReplay.lean and RetentionAndRefusal.lean by reading; nothing here checks
//! that correspondence. The tests in tests/test_owe12_cost_replay.rs compare the models
//! with each other on finite sweeps.

pub type View = Vec<usize>;
pub type Pair = (usize, usize);
/// (cSup, cAdm, cRet, cEv).
pub type Costs = (i64, i64, i64, i64);

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ev {
    AdmitTok(i64),
    Require(usize, usize),
    Mark(View, usize),
    AddView(View),
    Refuse(usize, usize),
    Note(i64),
    SetBudget(i64),
    SetAugLicense(bool),
}

/// Does view `col` separate tokens i and j.
pub fn sep_b(col: &[usize], i: usize, j: usize) -> bool {
    col.contains(&i) != col.contains(&j)
}

/// Is requirement (i, j) satisfied by at least one view.
pub fn sat_b(views: &[View], req: Pair) -> bool {
    views.iter().any(|c| sep_b(c, req.0, req.1))
}

/// Does `col` separate at least one pair no present view separates.
pub fn increase_b(data_len: usize, views: &[View], col: &[usize]) -> bool {
    (0..data_len).any(|i| (0..data_len).any(|j| i != j && sep_b(col, i, j) && !sat_b(views, (i, j))))
}

/// Guard of view addition: carrier bounded, novel, and separation-increasing.
pub fn aug_ok_b(data_len: usize, views: &[View], col: &[usize]) -> bool {
    col.iter().all(|&p| p < data_len) && !views.iter().any(|v| v == col) && increase_b(data_len, views, col)
}

/// Guard of requirement declaration: distinct indices, in-carrier, and novel.
pub fn req_ok_b(data_len: usize, reqs: &[Pair], i: usize, j: usize) -> bool {
    i != j && i < data_len && j < data_len && !reqs.contains(&(i, j))
}

/// Mark locus p on view v by prepending p.
pub fn mark_apply_views(views: &[View], v: &[usize], p: usize) -> Vec<View> {
    views.iter().map(|c| if c == v { [&[p][..], c].concat() } else { c.clone() }).collect()
}

/// Every requirement satisfied before the mark remains satisfied after it.
pub fn preserves_b(views: &[View], views_next: &[View], reqs: &[Pair]) -> bool {
    reqs.iter().all(|&r| !sat_b(views, r) || sat_b(views_next, r))
}

/// At least one unsatisfied requirement is discharged by the mark.
pub fn discharges_some_b(views: &[View], views_next: &[View], reqs: &[Pair]) -> bool {
    reqs.iter().any(|&r| !sat_b(views, r) && sat_b(views_next, r))
}

/// Guard of the mark: existing view, in-carrier novel locus, discharge, and preservation.
pub fn mark_ok_b(data_len: usize, views: &[View], reqs: &[Pair], v: &[usize], p: usize) -> bool {
    if !(views.iter().any(|c| c == v) && p < data_len && !v.contains(&p)) {
        return false;
    }
    let next = mark_apply_views(views, v, p);
    discharges_some_b(views, &next, reqs) && preserves_b(views, &next, reqs)
}

/// Guard of refusal: the requirement is declared, unsatisfied, and no valid mark repairs it.
pub fn obstructed_b(data_len: usize, views: &[View], reqs: &[Pair], r: Pair) -> bool {
    if !(reqs.contains(&r) && !sat_b(views, r)) {
        return false;
    }
    views.iter().all(|v| {
        (0..data_len).all(|p| !(mark_ok_b(data_len, views, reqs, v, p) && sat_b(&mark_apply_views(views, v, p), r)))
    })
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RepWorld {
    pub data: Vec<i64>,
    pub views: Vec<View>,
    pub reqs: Vec<Pair>,
    pub refusals: Vec<Pair>,
    pub budget: i64,
    pub aug_licensed: bool,
    pub notes: Vec<i64>,
}

impl RepWorld {
    pub fn empty(budget: i64) -> RepWorld {
        RepWorld { data: vec![], views: vec![], reqs: vec![], refusals: vec![], budget, aug_licensed: true, notes: vec![] }
    }
    /// The first four fields: data, views, requirements, refusals.
    pub fn core(&self) -> (&Vec<i64>, &Vec<View>, &Vec<Pair>, &Vec<Pair>) {
        (&self.data, &self.views, &self.reqs, &self.refusals)
    }
}

/// Transition of the represented world over all eight event constructors.
pub fn step_represented_world(w: &RepWorld, ev: &Ev) -> RepWorld {
    let mut n = w.clone();
    let len = w.data.len();
    match ev {
        Ev::AdmitTok(t) => {
            if !w.data.contains(t) {
                n.data.push(*t);
            }
        }
        Ev::Require(i, j) => {
            if req_ok_b(len, &w.reqs, *i, *j) {
                n.reqs.push((*i, *j));
            }
        }
        Ev::Mark(v, p) => {
            if mark_ok_b(len, &w.views, &w.reqs, v, *p) && w.budget > 0 {
                n.views = mark_apply_views(&w.views, v, *p);
                n.budget -= 1;
            }
        }
        Ev::AddView(c) => {
            if aug_ok_b(len, &w.views, c) && w.aug_licensed && w.budget > 0 {
                n.views.push(c.clone());
                n.budget -= 1;
            }
        }
        Ev::Refuse(i, j) => {
            if obstructed_b(len, &w.views, &w.reqs, (*i, *j)) && !w.refusals.contains(&(*i, *j)) {
                n.refusals.push((*i, *j));
            }
        }
        Ev::Note(x) => n.notes.push(*x),
        Ev::SetBudget(b) => n.budget = *b,
        Ev::SetAugLicense(l) => n.aug_licensed = *l,
    }
    n
}

pub fn replay_represented_world(trace: &[Ev], w: &RepWorld) -> RepWorld {
    trace.iter().fold(w.clone(), |cur, ev| step_represented_world(&cur, ev))
}

/// The shared part of the priced worlds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Carrier {
    pub sup: Vec<i64>,
    pub adm: Vec<i64>,
    pub views: Vec<View>,
    pub ret: Vec<Pair>,
    pub refusals: Vec<Pair>,
    pub aug_licensed: bool,
    pub notes: Vec<i64>,
    pub receipts: i64,
}

impl Carrier {
    pub fn empty() -> Carrier {
        Carrier::with_tokens(&[])
    }
    /// Supply and admitted carrier both holding `tokens`.
    pub fn with_tokens(tokens: &[i64]) -> Carrier {
        Carrier {
            sup: tokens.to_vec(),
            adm: tokens.to_vec(),
            views: vec![],
            ret: vec![],
            refusals: vec![],
            aug_licensed: true,
            notes: vec![],
            receipts: 0,
        }
    }
    fn project(&self, budget: i64) -> RepWorld {
        RepWorld {
            data: self.adm.clone(),
            views: self.views.clone(),
            reqs: self.ret.clone(),
            refusals: self.refusals.clone(),
            budget,
            aug_licensed: self.aug_licensed,
            notes: self.notes.clone(),
        }
    }
    /// Events that touch no ledger in any priced world. Returns false for the others.
    fn step_free(&mut self, ev: &Ev) -> bool {
        match ev {
            Ev::Refuse(i, j) => {
                if obstructed_b(self.adm.len(), &self.views, &self.ret, (*i, *j)) && !self.refusals.contains(&(*i, *j)) {
                    self.refusals.push((*i, *j));
                }
            }
            Ev::Note(x) => self.notes.push(*x),
            Ev::SetAugLicense(l) => self.aug_licensed = *l,
            _ => return false,
        }
        true
    }
    /// The guard of a separation event (mark or view addition), without the price.
    fn separation_guard(&self, ev: &Ev) -> bool {
        match ev {
            Ev::Mark(v, p) => mark_ok_b(self.adm.len(), &self.views, &self.ret, v, *p),
            Ev::AddView(c) => aug_ok_b(self.adm.len(), &self.views, c) && self.aug_licensed,
            _ => false,
        }
    }
    fn apply_separation(&mut self, ev: &Ev) {
        match ev {
            Ev::Mark(v, p) => self.views = mark_apply_views(&self.views, v, *p),
            Ev::AddView(c) => self.views.push(c.clone()),
            _ => return,
        }
        self.receipts += 1;
    }
}

/// Single-ledger full world.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FullWorld {
    pub c: Carrier,
    pub ledger: i64,
}

impl FullWorld {
    pub fn empty(ledger: i64) -> FullWorld {
        FullWorld { c: Carrier::empty(), ledger }
    }
}

/// Forgetful projection from the full world to the represented world.
pub fn proj_to_represented_world(w: &FullWorld) -> RepWorld {
    w.c.project(w.ledger)
}

/// Full-world transition enforcing the gate costs and the represented guards.
pub fn step_full_wdp_world(costs: Costs, w: &FullWorld, ev: &Ev) -> FullWorld {
    let (c_sup, c_adm, c_ret, c_ev) = costs;
    let mut n = w.clone();
    if n.c.step_free(ev) {
        return n;
    }
    match ev {
        Ev::AdmitTok(t) => {
            let cost = c_sup + c_adm;
            if w.ledger >= cost {
                if !w.c.adm.contains(t) {
                    n.c.adm.push(*t);
                }
                n.c.sup.push(*t);
                n.ledger -= cost;
            }
        }
        Ev::Require(i, j) => {
            if w.ledger >= c_ret && req_ok_b(w.c.adm.len(), &w.c.ret, *i, *j) {
                n.c.ret.push((*i, *j));
                n.ledger -= c_ret;
            }
        }
        Ev::Mark(..) | Ev::AddView(..) => {
            if w.c.separation_guard(ev) && w.ledger >= c_ev {
                n.c.apply_separation(ev);
                n.ledger -= c_ev;
            }
        }
        Ev::SetBudget(b) => n.ledger = *b,
        _ => {}
    }
    n
}

pub fn replay_full_wdp_world(costs: Costs, trace: &[Ev], w: &FullWorld) -> FullWorld {
    trace.iter().fold(w.clone(), |cur, ev| step_full_wdp_world(costs, &cur, ev))
}

fn start(b0: i64, w0: Option<&RepWorld>) -> RepWorld {
    match w0 {
        None => RepWorld::empty(b0),
        Some(w) => RepWorld { budget: b0, notes: w.notes.clone(), ..w.clone() },
    }
}

/// Compensated initial budget reconciling unit costs with the nominal budget b0:
/// b0 + cSup nSup + cAdm nAdm + cRet nRet + (cEv - 1) nEv, the counts taken along the
/// represented replay of the trace (the arithmetic of positive_cost_budget_compensation_iff).
pub fn compute_compensated_budget(b0: i64, costs: Costs, trace: &[Ev], w0: Option<&RepWorld>) -> i64 {
    let (c_sup, c_adm, c_ret, c_ev) = costs;
    let mut w = start(b0, w0);
    let (mut n_adm, mut n_ret, mut n_ev) = (0, 0, 0);
    for ev in trace {
        let len = w.data.len();
        let counted = match ev {
            Ev::AdmitTok(_) => {
                n_adm += 1;
                true
            }
            Ev::Require(i, j) => {
                let ok = req_ok_b(len, &w.reqs, *i, *j);
                n_ret += ok as i64;
                ok
            }
            Ev::AddView(c) => {
                let ok = aug_ok_b(len, &w.views, c) && w.aug_licensed && w.budget > 0;
                n_ev += ok as i64;
                ok
            }
            Ev::Mark(v, p) => {
                let ok = mark_ok_b(len, &w.views, &w.reqs, v, *p) && w.budget > 0;
                n_ev += ok as i64;
                ok
            }
            _ => true,
        };
        if counted {
            w = step_represented_world(&w, ev);
        }
    }
    let n_sup = n_adm;
    b0 + c_sup * n_sup + c_adm * n_adm + c_ret * n_ret + (c_ev - 1) * n_ev
}

/// Segregated initial budgets (ledger_aux, ledger_ev) of the dual-ledger replay:
/// ledger_aux = cSup nSup + cAdm nAdm + cRet nRet, ledger_ev = cEv b0.
pub fn compute_dual_ledger_budgets(b0: i64, costs: Costs, trace: &[Ev], w0: Option<&RepWorld>) -> (i64, i64) {
    let (c_sup, c_adm, c_ret, c_ev) = costs;
    let mut w = start(b0, w0);
    let (mut n_adm, mut n_ret) = (0, 0);
    for ev in trace {
        match ev {
            Ev::AdmitTok(_) => n_adm += 1,
            Ev::Require(i, j) => n_ret += req_ok_b(w.data.len(), &w.reqs, *i, *j) as i64,
            _ => {}
        }
        w = step_represented_world(&w, ev);
    }
    (c_sup * n_adm + c_adm * n_adm + c_ret * n_ret, c_ev * b0)
}

/// Dual-ledger full world: an auxiliary pool and a separation-event pool.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DualWorld {
    pub c: Carrier,
    pub ledger_aux: i64,
    pub ledger_ev: i64,
}

impl DualWorld {
    pub fn empty(ledger_aux: i64, ledger_ev: i64) -> DualWorld {
        DualWorld { c: Carrier::empty(), ledger_aux, ledger_ev }
    }
}

pub fn step_dual_ledger_wdp_world(costs: Costs, w: &DualWorld, ev: &Ev) -> DualWorld {
    let (c_sup, c_adm, c_ret, c_ev) = costs;
    let mut n = w.clone();
    if n.c.step_free(ev) {
        return n;
    }
    match ev {
        Ev::AdmitTok(t) => {
            let cost = c_sup + c_adm;
            if w.ledger_aux >= cost {
                if !w.c.adm.contains(t) {
                    n.c.adm.push(*t);
                }
                n.c.sup.push(*t);
                n.ledger_aux -= cost;
            }
        }
        Ev::Require(i, j) => {
            if w.ledger_aux >= c_ret && req_ok_b(w.c.adm.len(), &w.c.ret, *i, *j) {
                n.c.ret.push((*i, *j));
                n.ledger_aux -= c_ret;
            }
        }
        Ev::Mark(..) | Ev::AddView(..) => {
            if w.c.separation_guard(ev) && w.ledger_ev >= c_ev {
                n.c.apply_separation(ev);
                n.ledger_ev -= c_ev;
            }
        }
        Ev::SetBudget(b) => n.ledger_ev = c_ev * b,
        _ => {}
    }
    n
}

pub fn replay_dual_ledger_wdp_world(costs: Costs, trace: &[Ev], w: &DualWorld) -> DualWorld {
    trace.iter().fold(w.clone(), |cur, ev| step_dual_ledger_wdp_world(costs, &cur, ev))
}

fn nominal(ledger_ev: i64, c_ev: i64) -> i64 {
    if c_ev > 0 {
        ledger_ev.div_euclid(c_ev)
    } else {
        ledger_ev
    }
}

pub fn proj_dual_ledger_to_represented_world(w: &DualWorld, c_ev: i64) -> RepWorld {
    w.c.project(nominal(w.ledger_ev, c_ev))
}

/// Four gate-separated initial budgets (sup, adm, ret, ev): every supply ingress, novel
/// admissions only, novel valid requirements only, and cEv b0.
pub fn compute_multi_ledger_budgets(b0: i64, costs: Costs, trace: &[Ev], w0: Option<&RepWorld>) -> (i64, i64, i64, i64) {
    let (c_sup, c_adm, c_ret, c_ev) = costs;
    let mut w = start(b0, w0);
    let (mut n_sup, mut n_adm, mut n_ret) = (0, 0, 0);
    for ev in trace {
        match ev {
            Ev::AdmitTok(t) => {
                n_sup += 1;
                n_adm += !w.data.contains(t) as i64;
            }
            Ev::Require(i, j) => n_ret += req_ok_b(w.data.len(), &w.reqs, *i, *j) as i64,
            _ => {}
        }
        w = step_represented_world(&w, ev);
    }
    (c_sup * n_sup, c_adm * n_adm, c_ret * n_ret, c_ev * b0)
}

/// Four-pool full world: supply, admission, retention and separation-event ledgers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MultiWorld {
    pub c: Carrier,
    pub ledger_sup: i64,
    pub ledger_adm: i64,
    pub ledger_ret: i64,
    pub ledger_ev: i64,
}

impl MultiWorld {
    pub fn empty(ledgers: (i64, i64, i64, i64)) -> MultiWorld {
        MultiWorld { c: Carrier::empty(), ledger_sup: ledgers.0, ledger_adm: ledgers.1, ledger_ret: ledgers.2, ledger_ev: ledgers.3 }
    }
    pub fn aux(&self) -> (i64, i64, i64) {
        (self.ledger_sup, self.ledger_adm, self.ledger_ret)
    }
}

/// Gate 1 debits c_sup on every accepted supply ingress; gate 2 debits c_adm only when a
/// novel token is admitted; both must be funded or neither is debited.
pub fn step_multi_ledger_wdp_world(costs: Costs, w: &MultiWorld, ev: &Ev) -> MultiWorld {
    let (c_sup, c_adm, c_ret, c_ev) = costs;
    let mut n = w.clone();
    if n.c.step_free(ev) {
        return n;
    }
    match ev {
        Ev::AdmitTok(t) => {
            let novel = !w.c.adm.contains(t);
            let adm_cost = if novel { c_adm } else { 0 };
            if w.ledger_sup >= c_sup && w.ledger_adm >= adm_cost {
                if novel {
                    n.c.adm.push(*t);
                }
                n.c.sup.push(*t);
                n.ledger_sup -= c_sup;
                n.ledger_adm -= adm_cost;
            }
        }
        Ev::Require(i, j) => {
            if w.ledger_ret >= c_ret && req_ok_b(w.c.adm.len(), &w.c.ret, *i, *j) {
                n.c.ret.push((*i, *j));
                n.ledger_ret -= c_ret;
            }
        }
        Ev::Mark(..) | Ev::AddView(..) => {
            if w.c.separation_guard(ev) && w.ledger_ev >= c_ev {
                n.c.apply_separation(ev);
                n.ledger_ev -= c_ev;
            }
        }
        Ev::SetBudget(b) => n.ledger_ev = c_ev * b,
        _ => {}
    }
    n
}

pub fn replay_multi_ledger_wdp_world(costs: Costs, trace: &[Ev], w: &MultiWorld) -> MultiWorld {
    trace.iter().fold(w.clone(), |cur, ev| step_multi_ledger_wdp_world(costs, &cur, ev))
}

pub fn proj_multi_ledger_to_represented_world(w: &MultiWorld, c_ev: i64) -> RepWorld {
    w.c.project(nominal(w.ledger_ev, c_ev))
}

/// Adds (d_sup, d_adm, d_ret) to the auxiliary pools and changes nothing else.
pub fn replenish_aux_pools(d_sup: i64, d_adm: i64, d_ret: i64, w: &MultiWorld) -> MultiWorld {
    MultiWorld {
        ledger_sup: w.ledger_sup + d_sup,
        ledger_adm: w.ledger_adm + d_adm,
        ledger_ret: w.ledger_ret + d_ret,
        ..w.clone()
    }
}

/// Credits the exact auxiliary shortfall an admitTok or require needs, before its gates.
pub fn replenish_shortfall_for_event(costs: Costs, w: &MultiWorld, ev: &Ev) -> MultiWorld {
    let (c_sup, c_adm, c_ret, _) = costs;
    match ev {
        Ev::AdmitTok(t) => {
            let adm_cost = if w.c.adm.contains(t) { 0 } else { c_adm };
            replenish_aux_pools((c_sup - w.ledger_sup).max(0), (adm_cost - w.ledger_adm).max(0), 0, w)
        }
        Ev::Require(..) => replenish_aux_pools(0, 0, (c_ret - w.ledger_ret).max(0), w),
        _ => w.clone(),
    }
}

pub fn step_replenished_multi_ledger_wdp_world(costs: Costs, w: &MultiWorld, ev: &Ev) -> MultiWorld {
    step_multi_ledger_wdp_world(costs, &replenish_shortfall_for_event(costs, w, ev), ev)
}

pub fn replay_replenished_multi_ledger_wdp_world(costs: Costs, trace: &[Ev], w: &MultiWorld) -> MultiWorld {
    trace.iter().fold(w.clone(), |cur, ev| step_replenished_multi_ledger_wdp_world(costs, &cur, ev))
}

/// Simplified guarded HWorld of RetentionAndRefusal.lean: (tokens, requirements, views, budget).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HWorld {
    pub toks: Vec<i64>,
    pub reqs: Vec<Pair>,
    pub views: Vec<usize>,
    pub budget: i64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HEv {
    AdmitTok(i64),
    Require(usize, usize),
    AddView(usize),
    SetBudget(i64),
}

pub fn step_hworld_guarded(hw: &HWorld, ev: &HEv) -> HWorld {
    let mut n = hw.clone();
    match ev {
        HEv::AdmitTok(t) => {
            if !hw.toks.contains(t) {
                n.toks.push(*t);
            }
        }
        HEv::Require(i, j) => {
            if *i < hw.toks.len() && *j < hw.toks.len() && i != j && !hw.reqs.contains(&(*i, *j)) {
                n.reqs.push((*i, *j));
            }
        }
        HEv::AddView(v) => {
            if hw.budget >= 1 && *v < hw.toks.len() {
                if !hw.views.contains(v) {
                    n.views.push(*v);
                }
                n.budget -= 1;
            }
        }
        HEv::SetBudget(b) => n.budget = *b,
    }
    n
}

/// A small deterministic generator (SplitMix64) for the randomized sweeps of the tests.
pub struct SplitMix(pub u64);

impl SplitMix {
    pub fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    /// An integer in lo..=hi (the small modulo bias does not matter for a sweep).
    pub fn randint(&mut self, lo: i64, hi: i64) -> i64 {
        lo + (self.next_u64() % (hi - lo + 1) as u64) as i64
    }
}
