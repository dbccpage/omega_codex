//! Exact integer/discrete institutional-correction and observer-completion derivations (institutional_dark_age experiment).
//!
//! Zero external crates, zero floating-point arithmetic, zero reliance on self-reported `success` flags.
//! Every property is reconstructed directly from states, maps, custody stores, permissions, and execution traces.

use std::collections::{BTreeMap, BTreeSet};

// ============================================================================
// Part 1: Fixed Finite Carrier Checks (Exposing and Fixing AST-08 ADV-04)
// ============================================================================

/// Check fiber constancy over a materialized slice of indices `scope`.
/// Returns Err on out-of-range index or mismatched report/question lengths.
pub fn fiber_constant_checked<R: Eq, Q: Eq>(
    report: &[R],
    question: &[Q],
    scope: &[usize],
) -> Result<bool, &'static str> {
    if report.len() != question.len() {
        return Err("LENGTH_MISMATCH");
    }
    for &x in scope {
        if x >= report.len() {
            return Err("SCOPE_OUT_OF_RANGE");
        }
    }
    for &x in scope {
        for &y in scope {
            if report[x] == report[y] && question[x] != question[y] {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// Check deterministic factorization (`later = f o earlier`) with mandatory length validation.
pub fn factors_checked<A: Eq, B: Eq>(earlier: &[A], later: &[B]) -> Result<bool, &'static str> {
    if earlier.len() != later.len() {
        return Err("LENGTH_MISMATCH");
    }
    for x in 0..earlier.len() {
        for y in 0..earlier.len() {
            if earlier[x] == earlier[y] && later[x] != later[y] {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

fn canonical_partitions(n: usize) -> Vec<Vec<usize>> {
    let mut out = BTreeSet::new();
    let total = n.pow(n as u32);
    for mut code in 0..total {
        let mut labels = vec![0usize; n];
        for slot in &mut labels {
            *slot = code % n;
            code /= n;
        }
        let mut map = BTreeMap::new();
        let mut norm = Vec::with_capacity(n);
        for x in labels {
            let next_id = map.len();
            let id = *map.entry(x).or_insert(next_id);
            norm.push(id);
        }
        out.insert(norm);
    }
    out.into_iter().collect()
}

pub fn find_210_chain_size(n: usize) -> Option<(Vec<u8>, Vec<u8>, Vec<Vec<usize>>)> {
    let maps = canonical_partitions(n);
    let mut questions = Vec::new();
    for mask in 0..(1usize << n) {
        let q: Vec<u8> = (0..n).map(|i| ((mask >> i) & 1) as u8).collect();
        let distinct: BTreeSet<u8> = q.iter().copied().collect();
        if distinct.len() == 2 {
            questions.push(q);
        }
    }
    for (ia, qa) in questions.iter().enumerate() {
        for (ib, qb) in questions.iter().enumerate() {
            if ia == ib {
                continue;
            }
            for r1 in &maps {
                for r2 in &maps {
                    if !factors_checked(r1, r2).ok()? {
                        continue;
                    }
                    for r3 in &maps {
                        if !factors_checked(r2, r3).ok()? {
                            continue;
                        }
                        let scope: Vec<usize> = (0..n).collect();
                        let c1 = usize::from(fiber_constant_checked(r1, qa, &scope).ok()?)
                            + usize::from(fiber_constant_checked(r1, qb, &scope).ok()?);
                        let c2 = usize::from(fiber_constant_checked(r2, qa, &scope).ok()?)
                            + usize::from(fiber_constant_checked(r2, qb, &scope).ok()?);
                        let c3 = usize::from(fiber_constant_checked(r3, qa, &scope).ok()?)
                            + usize::from(fiber_constant_checked(r3, qb, &scope).ok()?);
                        if [c1, c2, c3] == [2, 1, 0] {
                            return Some((qa.clone(), qb.clone(), vec![r1.clone(), r2.clone(), r3.clone()]));
                        }
                    }
                }
            }
        }
    }
    None
}

// ============================================================================
// Part 2: AST-01 Institutional Machine, Carry-Forward Retry & 3-Way Archive Model
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Band {
    L,
    M,
    R,
}

impl Band {
    pub const ALL: [Band; 3] = [Band::L, Band::M, Band::R];

    pub fn qa(self) -> u8 {
        u8::from(self == Band::L)
    }

    pub fn qb(self) -> u8 {
        u8::from(self == Band::M)
    }

    pub fn lane(self) -> Lane {
        match self {
            Band::L => Lane::Fast,
            Band::M | Band::R => Lane::Regular,
        }
    }

    pub fn tab(self) -> TabVal {
        match self {
            Band::L | Band::M => TabVal::Main,
            Band::R => TabVal::Annex,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Lane {
    Fast,
    Regular,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum TabVal {
    Main,
    Annex,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum WorkPayload {
    Intake(Band),
    Sort(Lane),
    Sealed,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum QuestionId {
    A,
    B,
}

impl QuestionId {
    pub fn answer(self, b: Band) -> u8 {
        match self {
            QuestionId::A => b.qa(),
            QuestionId::B => b.qb(),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum PortKind {
    Tab,
    BandPort,
    Denied,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum ReviewDisposition {
    Agrees,
    Append,
    WriteDenied,
    BudgetExhausted,
    MissingArchiveRow,
    BrokenCorrespondence,
    AccessDenied,
    Mixed,
    Conflict,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct RevisionRow {
    pub key: &'static str,
    pub q: QuestionId,
    pub rev: u32,
    pub parent: Option<u32>,
    pub writer: &'static str,
    pub bit: u8,
    pub linked_digest: u64,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ArchiveEntry {
    pub key: Option<&'static str>, // None simulates stripped/unaligned docket key
    pub cut: u8,
    pub band: Band,
    pub expected_digest: u64,
}

/// Separately protected issuance root map (`slot_key -> expected docket digest`).
/// Prevents coherent replacement of `(band, expected_digest)` inside the mutable archive store.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct ArchiveRoot {
    pub pins: BTreeMap<&'static str, u64>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PaidRead {
    Tab { tab: TabVal, lane_seen: Option<Lane> },
    Band(Band),
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct PaidEvidence {
    cut_key: &'static str,
    issuance_digest: u64,
    read: PaidRead,
}

impl std::fmt::Debug for PaidEvidence {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("PaidEvidence(..)")
    }
}

/// In-process desk state. Only a metered archive lookup can attach carried evidence.
///
/// ```compile_fail
/// use inquiry_boundary::institutional_dark_age::InstitutionalState;
/// fn replace_evidence(state: &mut InstitutionalState) {
///     state.carried_evidence = None;
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InstitutionalState {
    pub key: &'static str,
    pub cut: u8,
    pub work: WorkPayload,
    pub book: Vec<RevisionRow>,
    pub credit: u8,
    pub writer_grant: bool,
    pub port: PortKind,
    carried_evidence: Option<PaidEvidence>,
    pub attempts: u32,
    pub reads_charged: u32,
}

impl InstitutionalState {
    /// Discard the prior read before handoff or retry.
    pub fn clear_carried_evidence(&mut self) {
        self.carried_evidence = None;
    }
}

pub fn docket_digest(key: &str, band: Band) -> u64 {
    let mut h: u64 = 14695981039346656037;
    for &b in key.as_bytes() {
        h ^= u64::from(b);
        h = h.wrapping_mul(1099511628211);
    }
    h ^ match band {
        Band::L => 0x11,
        Band::M => 0x22,
        Band::R => 0x33,
    }
}

pub fn initial_desk(
    key: &'static str,
    actual: Band,
    q: QuestionId,
    tick: u8,
    cut: u8,
    credit: u8,
    writer_grant: bool,
    port: PortKind,
) -> InstitutionalState {
    let work = match cut {
        1 => WorkPayload::Intake(actual),
        2 => WorkPayload::Sort(actual.lane()),
        _ => WorkPayload::Sealed,
    };
    let head = RevisionRow {
        key,
        q,
        rev: 0,
        parent: None,
        writer: "registrar",
        bit: tick,
        linked_digest: 0,
    };
    InstitutionalState {
        key,
        cut,
        work,
        book: vec![head],
        credit,
        writer_grant,
        port,
        carried_evidence: None,
        attempts: 0,
        reads_charged: 0,
    }
}

/// Candidate set compatible with desk work + (optional) paid evidence.
fn compatible_bands(work: WorkPayload, read: Option<PaidRead>) -> BTreeSet<Band> {
    let mut set: BTreeSet<Band> = match work {
        WorkPayload::Intake(b) => [b].into_iter().collect(),
        WorkPayload::Sort(l) => Band::ALL.iter().copied().filter(|b| b.lane() == l).collect(),
        WorkPayload::Sealed => Band::ALL.iter().copied().collect(),
    };
    match read {
        None => {}
        Some(PaidRead::Tab { tab, lane_seen }) => {
            if matches!(work, WorkPayload::Sealed) {
                if let Some(l) = lane_seen {
                    set.retain(|b| b.lane() == l);
                }
            }
            set.retain(|b| b.tab() == tab);
        }
        Some(PaidRead::Band(band)) => {
            set.retain(|&b| b == band);
        }
    }
    set
}

/// Perform one review attempt (supports multi-attempt transitions when carry_evidence_on_denial = true).
/// Never exposes hidden `actual` directly inside the decision logic: uses ONLY `state.work`, `state.book`,
/// `state.carried_evidence`, `state.credit`, `state.writer_grant`, and keyed lookups into `archive`.
pub fn execute_review(
    state: &mut InstitutionalState,
    archive: &[ArchiveEntry],
    ticket_delivered: bool,
    carry_evidence_on_denial: bool,
    require_digest_auth: bool,
) -> ReviewDisposition {
    execute_review_with_root(
        state,
        archive,
        None,
        ticket_delivered,
        carry_evidence_on_denial,
        require_digest_auth,
    )
}

/// Perform one review attempt checked optionally against an immutable issuance `ArchiveRoot`.
pub fn execute_review_with_root(
    state: &mut InstitutionalState,
    archive: &[ArchiveEntry],
    root: Option<&ArchiveRoot>,
    ticket_delivered: bool,
    carry_evidence_on_denial: bool,
    require_digest_auth: bool,
) -> ReviewDisposition {
    if !ticket_delivered {
        return ReviewDisposition::Agrees;
    }
    state.attempts += 1;
    let q = state.book.last().expect("nonempty book").q;
    let head_bit = state.book.last().expect("nonempty book").bit;
    let head_rev = state.book.last().expect("nonempty book").rev;

    // A retry can use the paid read without opening the mutable archive again.
    let evidence = state.carried_evidence;
    if let Some(carried) = evidence {
        if carried.cut_key != state.key {
            return ReviewDisposition::BrokenCorrespondence;
        }
        if let Some(root) = root {
            match root.pins.get(state.key) {
                None => return ReviewDisposition::MissingArchiveRow,
                Some(&pinned) if pinned != carried.issuance_digest => {
                    return ReviewDisposition::Conflict;
                }
                Some(_) => {}
            }
        }
    }

    // 1. Check whether current desk state + already carried evidence already resolves q cleanly.
    let mut cand = compatible_bands(state.work, evidence.map(|ev| ev.read));
    let mut ans: BTreeSet<u8> = cand.iter().map(|&b| q.answer(b)).collect();

    if ans.len() > 1 {
        // Needs a new archive lookup (no extra charge if port cannot be queried because credit == 0).
        if matches!(state.port, PortKind::Denied) {
            return ReviewDisposition::AccessDenied;
        }
        if state.credit == 0 {
            return ReviewDisposition::BudgetExhausted;
        }
        state.credit -= 1;
        state.reads_charged += 1;

        let unkeyed_present = archive.iter().any(|e| e.cut == 1 && e.key.is_none());
        let hits: Vec<&ArchiveEntry> = archive
            .iter()
            .filter(|e| e.cut == 1 && e.key == Some(state.key))
            .collect();

        if hits.is_empty() {
            if unkeyed_present {
                return ReviewDisposition::BrokenCorrespondence;
            }
            return ReviewDisposition::MissingArchiveRow;
        }
        if hits.len() > 1 {
            return ReviewDisposition::BrokenCorrespondence;
        }
        let hit = hits[0];
        let issuance_digest = docket_digest(state.key, hit.band);
        if require_digest_auth && hit.expected_digest != issuance_digest {
            return ReviewDisposition::Conflict;
        }
        if let Some(r) = root {
            match r.pins.get(state.key) {
                None => return ReviewDisposition::MissingArchiveRow,
                Some(&pinned)
                    if pinned != hit.expected_digest || pinned != issuance_digest =>
                {
                    return ReviewDisposition::Conflict;
                }
                Some(_) => {}
            }
        }

        let read = match state.port {
            PortKind::Tab => PaidRead::Tab {
                tab: hit.band.tab(),
                lane_seen: match state.work {
                    WorkPayload::Sort(l) => Some(l),
                    _ => None,
                },
            },
            PortKind::BandPort => PaidRead::Band(hit.band),
            PortKind::Denied => unreachable!(),
        };
        if carry_evidence_on_denial {
            state.carried_evidence = Some(PaidEvidence {
                cut_key: state.key,
                issuance_digest,
                read,
            });
        }
        cand = compatible_bands(state.work, Some(read));
        ans = cand.iter().map(|&b| q.answer(b)).collect();
    }

    if cand.is_empty() {
        return ReviewDisposition::Conflict;
    }
    if ans.len() != 1 {
        return ReviewDisposition::Mixed;
    }
    let resolved_bit = *ans.iter().next().unwrap();
    if resolved_bit == head_bit {
        return ReviewDisposition::Agrees;
    }
    if !state.writer_grant {
        return ReviewDisposition::WriteDenied;
    }

    state.book.push(RevisionRow {
        key: state.key,
        q,
        rev: head_rev + 1,
        parent: Some(head_rev),
        writer: "editor",
        bit: resolved_bit,
        linked_digest: if state.carried_evidence.is_some() { 2 } else { 1 },
    });
    ReviewDisposition::Append
}

/// Advance desk handoff from Cut 2 -> Cut 3 cleanly for retry tests.
pub fn advance_to_cut3(state: &mut InstitutionalState) -> Result<(), &'static str> {
    if state.cut != 2 {
        return Err("INVALID_CUT_FOR_HANDOFF");
    }
    state.cut = 3;
    state.work = WorkPayload::Sealed;
    Ok(())
}

// ============================================================================
// Part 3: AST-02 Restricted-Catalog Observer Completion + Missing Comparators
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Cell {
    Val(i64),
    Off,
    Barred,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AvailMode {
    Strict,
    SignedOff,
}

#[derive(Clone, Debug)]
pub struct ProbeSpec {
    pub id: usize,
    pub cost: u64,
    pub authorized: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PanelVerdict {
    Ready { mask: u64, cost: u128 },
    BudgetExhausted { mask: u64, needed: u128 },
    Impossible,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PartialLoadOutcome {
    ReadyTable {
        evaluated_targets: Vec<usize>,
        unevaluable_targets: Vec<(usize, Vec<usize>)>, // (target_col, missing_rows)
    },
    EmptyScope,
    InconsistentRows,
    MissingReport,
}

pub struct ObserverInstance {
    pub initial_report: Vec<i64>,
    pub targets: Vec<Vec<Option<i64>>>, // targets[q_idx][row]
    pub probes: Vec<ProbeSpec>,
    pub probe_cells: Vec<Vec<Cell>>, // probe_cells[probe_idx][row]
    pub forbidden_bundles: Vec<u64>,
    pub prerequisite: Vec<Option<usize>>, // probe j requires prerequisite probe p asked earlier on branch
}

impl ObserverInstance {
    pub fn n_rows(&self) -> usize {
        self.initial_report.len()
    }

    /// Validate structural table invariants, prerequisite bounds/acyclicity,
    /// bundle-ban bounds, and `ProbeSpec.id` consistency.
    pub fn validate(&self) -> Result<(), &'static str> {
        let n = self.n_rows();
        if n == 0 {
            return Err("EMPTY_SCOPE");
        }
        if self.probes.len() >= 64 {
            return Err("ENCODING_LIMIT");
        }
        if self.probe_cells.len() != self.probes.len()
            || self.prerequisite.len() != self.probes.len()
        {
            return Err("INCONSISTENT_ROWS");
        }
        for col in &self.targets {
            if col.len() != n {
                return Err("INCONSISTENT_ROWS");
            }
        }
        for pcol in &self.probe_cells {
            if pcol.len() != n {
                return Err("INCONSISTENT_ROWS");
            }
        }
        for (j, &req_opt) in self.prerequisite.iter().enumerate() {
            if let Some(req) = req_opt {
                if req >= self.probes.len() || req == j {
                    return Err("BAD_PANEL_TERMS");
                }
            }
        }
        for start in 0..self.probes.len() {
            let mut cur = start;
            for _ in 0..self.probes.len() {
                match self.prerequisite[cur] {
                    Some(next) => {
                        cur = next;
                        if cur == start {
                            return Err("BAD_PANEL_TERMS");
                        }
                    }
                    None => break,
                }
            }
        }
        let end = 1u64 << self.probes.len();
        for &b in &self.forbidden_bundles {
            if b == 0 || b >= end {
                return Err("BAD_PANEL_TERMS");
            }
        }
        let mut by_id: BTreeMap<usize, usize> = BTreeMap::new();
        for (j, p) in self.probes.iter().enumerate() {
            if let Some(&first_idx) = by_id.get(&p.id) {
                let first = &self.probes[first_idx];
                if first.cost != p.cost
                    || first.authorized != p.authorized
                    || self.prerequisite[first_idx] != self.prerequisite[j]
                    || self.probe_cells[first_idx] != self.probe_cells[j]
                {
                    return Err("INCONSISTENT_PROBE_ID");
                }
            } else {
                by_id.insert(p.id, j);
            }
        }
        Ok(())
    }

    pub fn joint_legal(&self, mask: u64) -> bool {
        if self.probes.len() >= 64 {
            return false;
        }
        let end = 1u64 << self.probes.len();
        mask < end && self.forbidden_bundles.iter().all(|&b| (mask & b) != b)
    }

    pub fn read(&self, row: usize, j: usize, mode: AvailMode) -> Option<Cell> {
        let p = &self.probes[j];
        if !p.authorized {
            return None;
        }
        match self.probe_cells[j][row] {
            Cell::Val(v) => Some(Cell::Val(v)),
            Cell::Off if mode == AvailMode::SignedOff => Some(Cell::Off),
            Cell::Off | Cell::Barred => None,
        }
    }

    pub fn subset_cost(&self, mask: u64) -> u128 {
        self.probes
            .iter()
            .enumerate()
            .filter(|(j, _)| (mask & (1u64 << j)) != 0)
            .map(|(_, p)| u128::from(p.cost))
            .sum()
    }

    /// Analyze targets per-coordinate cleanly (fixes AST-02 `load` premature total rejection!).
    pub fn target_evaluability(&self) -> PartialLoadOutcome {
        if self.n_rows() == 0 {
            return PartialLoadOutcome::EmptyScope;
        }
        if self.validate().is_err() {
            return PartialLoadOutcome::InconsistentRows;
        }
        let mut evaluated = Vec::new();
        let mut unevaluable = Vec::new();
        for (qi, col) in self.targets.iter().enumerate() {
            let missing: Vec<usize> = col
                .iter()
                .enumerate()
                .filter_map(|(r, v)| if v.is_none() { Some(r) } else { None })
                .collect();
            if missing.is_empty() {
                evaluated.push(qi);
            } else {
                unevaluable.push((qi, missing));
            }
        }
        PartialLoadOutcome::ReadyTable {
            evaluated_targets: evaluated,
            unevaluable_targets: unevaluable,
        }
    }

    pub fn profile_on_evaluated(&self, row: usize, eval_cols: &[usize]) -> Vec<i64> {
        eval_cols.iter().map(|&q| self.targets[q][row].unwrap()).collect()
    }
}

fn valid_eval_request(inst: &ObserverInstance, rows: &[usize], eval_cols: &[usize]) -> bool {
    if inst.validate().is_err() {
        return false;
    }
    let n = inst.n_rows();
    if rows.iter().any(|&r| r >= n) {
        return false;
    }
    eval_cols
        .iter()
        .all(|&q| q < inst.targets.len() && inst.targets[q].iter().all(|v| v.is_some()))
}

/// Independent transcript checker on a slice of rows `subset`.
pub fn panel_decodes_rows(
    inst: &ObserverInstance,
    mode: AvailMode,
    mask: u64,
    rows: &[usize],
    eval_cols: &[usize],
) -> bool {
    if !valid_eval_request(inst, rows, eval_cols) || !inst.joint_legal(mask) {
        return false;
    }
    let mut active_probes = Vec::new();
    for j in 0..inst.probes.len() {
        if (mask & (1u64 << j)) != 0 {
            if let Some(req) = inst.prerequisite[j] {
                if (mask & (1u64 << req)) == 0 {
                    return false;
                }
            }
            if !rows.iter().all(|&r| inst.read(r, j, mode).is_some()) {
                return false;
            }
            active_probes.push(j);
        }
    }
    // Use exact typed `(initial_report, Vec<Cell>)` keys so no arithmetic encoding can collide.
    let mut seen: BTreeMap<(i64, Vec<Cell>), Vec<i64>> = BTreeMap::new();
    for &r in rows {
        let mut obs = Vec::with_capacity(active_probes.len());
        for &j in &active_probes {
            obs.push(inst.read(r, j, mode).unwrap());
        }
        let prof = inst.profile_on_evaluated(r, eval_cols);
        let key = (inst.initial_report[r], obs);
        if let Some(prev) = seen.get(&key) {
            if prev != &prof {
                return false;
            }
        } else {
            seen.insert(key, prof);
        }
    }
    true
}

/// Global non-adaptive panel optimum (over all `K`).
pub fn solve_global_panel(
    inst: &ObserverInstance,
    mode: AvailMode,
    budget: u128,
    eval_cols: &[usize],
) -> PanelVerdict {
    let all_rows: Vec<usize> = (0..inst.n_rows()).collect();
    if !valid_eval_request(inst, &all_rows, eval_cols) {
        return PanelVerdict::Impossible;
    }
    let end = 1u64 << inst.probes.len();
    let mut best: Option<(u128, u64)> = None;
    for mask in 0..end {
        if !inst.prerequisite.iter().enumerate().all(|(j, req)| {
            (mask & (1u64 << j)) == 0 || req.is_none()
        }) {
            // Unordered simultaneous bundle cannot use prerequisite-gated probes cleanly unless modeled sequentially.
            continue;
        }
        if panel_decodes_rows(inst, mode, mask, &all_rows, eval_cols) {
            let c = inst.subset_cost(mask);
            if best.map_or(true, |old| (c, mask) < old) {
                best = Some((c, mask));
            }
        }
    }
    match best {
        None => PanelVerdict::Impossible,
        Some((c, mask)) if c <= budget => PanelVerdict::Ready { mask, cost: c },
        Some((c, mask)) => PanelVerdict::BudgetExhausted { mask, needed: c },
    }
}

/// Per-initial-fiber fixed panel comparator (`AST-08 ADV-09`): chooses one panel per occupied p-fiber.
pub fn solve_per_fiber_panel(
    inst: &ObserverInstance,
    mode: AvailMode,
    budget: u128,
    eval_cols: &[usize],
) -> Option<(u128, BTreeMap<i64, u64>)> {
    let all_rows: Vec<usize> = (0..inst.n_rows()).collect();
    if !valid_eval_request(inst, &all_rows, eval_cols) {
        return None;
    }
    let mut by_p: BTreeMap<i64, Vec<usize>> = BTreeMap::new();
    for (r, &pv) in inst.initial_report.iter().enumerate() {
        by_p.entry(pv).or_default().push(r);
    }
    let end = 1u64 << inst.probes.len();
    let mut chosen = BTreeMap::new();
    let mut worst_cost: u128 = 0;
    for (pv, rows) in by_p {
        let mut best: Option<(u128, u64)> = None;
        for mask in 0..end {
            if !inst.prerequisite.iter().enumerate().all(|(j, req)| {
                (mask & (1u64 << j)) == 0 || req.is_none()
            }) {
                continue;
            }
            if panel_decodes_rows(inst, mode, mask, &rows, eval_cols) {
                let c = inst.subset_cost(mask);
                if best.map_or(true, |old| (c, mask) < old) {
                    best = Some((c, mask));
                }
            }
        }
        let (c, mask) = best?;
        worst_cost = worst_cost.max(c);
        chosen.insert(pv, mask);
    }
    if worst_cost <= budget {
        Some((worst_cost, chosen))
    } else {
        // Still return needed minimum cost via Option vs caller check; here Option means feasible at budget,
        // so provide unbounded helper too!
        None
    }
}

pub fn solve_per_fiber_min_cost(
    inst: &ObserverInstance,
    mode: AvailMode,
    eval_cols: &[usize],
) -> Option<u128> {
    solve_per_fiber_panel(inst, mode, u128::MAX, eval_cols).map(|(c, _)| c)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AdaptiveBudgetResult {
    Ready { min_cost: u128 },
    BudgetExhausted { min_needed: u128, budget: u128 },
    Impossible,
}

fn adaptive_dp(
    inst: &ObserverInstance,
    mode: AvailMode,
    rows: &[usize],
    used: u64,
    eval_cols: &[usize],
) -> Option<u128> {
    let first_prof = inst.profile_on_evaluated(rows[0], eval_cols);
    if rows.iter().all(|&r| inst.profile_on_evaluated(r, eval_cols) == first_prof) {
        return Some(0);
    }
    let mut best: Option<u128> = None;
    for j in 0..inst.probes.len() {
        let bit = 1u64 << j;
        if (used & bit) != 0 || !inst.joint_legal(used | bit) {
            continue;
        }
        if let Some(req) = inst.prerequisite[j] {
            if (used & (1u64 << req)) == 0 {
                continue;
            }
        }
        let mut kids: BTreeMap<Cell, Vec<usize>> = BTreeMap::new();
        let mut ok = true;
        for &r in rows {
            if let Some(c) = inst.read(r, j, mode) {
                kids.entry(c).or_default().push(r);
            } else {
                ok = false;
                break;
            }
        }
        if !ok {
            continue;
        }
        let mut worst: u128 = 0;
        let mut all_ok = true;
        for (_, child_rows) in kids {
            if let Some(kc) = adaptive_dp(inst, mode, &child_rows, used | bit, eval_cols) {
                worst = worst.max(kc);
            } else {
                all_ok = false;
                break;
            }
        }
        if all_ok {
            let tot = u128::from(inst.probes[j].cost) + worst;
            best = Some(best.map_or(tot, |b| b.min(tot)));
        }
    }
    best
}

pub fn solve_adaptive_with_budget(
    inst: &ObserverInstance,
    mode: AvailMode,
    budget: u128,
    eval_cols: &[usize],
) -> AdaptiveBudgetResult {
    let all_rows: Vec<usize> = (0..inst.n_rows()).collect();
    if !valid_eval_request(inst, &all_rows, eval_cols) {
        return AdaptiveBudgetResult::Impossible;
    }
    let mut by_p: BTreeMap<i64, Vec<usize>> = BTreeMap::new();
    for (r, &pv) in inst.initial_report.iter().enumerate() {
        by_p.entry(pv).or_default().push(r);
    }
    let mut worst: u128 = 0;
    for (_, rows) in by_p {
        let Some(c) = adaptive_dp(inst, mode, &rows, 0, eval_cols) else {
            return AdaptiveBudgetResult::Impossible;
        };
        worst = worst.max(c);
    }
    if worst <= budget {
        AdaptiveBudgetResult::Ready { min_cost: worst }
    } else {
        AdaptiveBudgetResult::BudgetExhausted {
            min_needed: worst,
            budget,
        }
    }
}

/// Nondeterministic joint-transcript separator test (`AST-02` §3 / `AST-08 ADV-09`).
/// Each history `h` may return any reply tuple inside `allowed_tuples[h]`.
pub fn nondet_joint_separates(t0: &[(u8, u8)], t1: &[(u8, u8)]) -> bool {
    let s0: BTreeSet<(u8, u8)> = t0.iter().copied().collect();
    let s1: BTreeSet<(u8, u8)> = t1.iter().copied().collect();
    s0.is_disjoint(&s1)
}

pub fn nondet_marginal_separates(t0: &[(u8, u8)], t1: &[(u8, u8)]) -> (bool, bool) {
    let m0_left: BTreeSet<u8> = t0.iter().map(|x| x.0).collect();
    let m1_left: BTreeSet<u8> = t1.iter().map(|x| x.0).collect();
    let m0_right: BTreeSet<u8> = t0.iter().map(|x| x.1).collect();
    let m1_right: BTreeSet<u8> = t1.iter().map(|x| x.1).collect();
    (m0_left.is_disjoint(&m1_left), m0_right.is_disjoint(&m1_right))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ComparatorMatrix {
    pub g_path: Option<u128>,
    pub g_union: Option<u128>,
    pub f_path: Option<u128>,
    pub f_union: Option<u128>,
    pub t_path: Option<u128>,
    pub t_union: Option<u128>,
}

fn subset_unique_id_cost(inst: &ObserverInstance, mask: u64) -> u128 {
    let mut seen_ids: BTreeSet<usize> = BTreeSet::new();
    let mut total: u128 = 0;
    for (j, p) in inst.probes.iter().enumerate() {
        if (mask & (1u64 << j)) != 0 && seen_ids.insert(p.id) {
            total += u128::from(p.cost);
        }
    }
    total
}

fn adaptive_dp_allowed(
    inst: &ObserverInstance,
    mode: AvailMode,
    rows: &[usize],
    used: u64,
    allowed_mask: u64,
    eval_cols: &[usize],
) -> Option<u128> {
    let first_prof = inst.profile_on_evaluated(rows[0], eval_cols);
    if rows.iter().all(|&r| inst.profile_on_evaluated(r, eval_cols) == first_prof) {
        return Some(0);
    }
    let mut best: Option<u128> = None;
    for j in 0..inst.probes.len() {
        let bit = 1u64 << j;
        if (allowed_mask & bit) == 0 || (used & bit) != 0 || !inst.joint_legal(used | bit) {
            continue;
        }
        if let Some(req) = inst.prerequisite[j] {
            if (used & (1u64 << req)) == 0 {
                continue;
            }
        }
        let mut kids: BTreeMap<Cell, Vec<usize>> = BTreeMap::new();
        let mut ok = true;
        for &r in rows {
            if let Some(c) = inst.read(r, j, mode) {
                kids.entry(c).or_default().push(r);
            } else {
                ok = false;
                break;
            }
        }
        if !ok {
            continue;
        }
        let mut worst: u128 = 0;
        let mut all_ok = true;
        for (_, child_rows) in kids {
            if let Some(kc) = adaptive_dp_allowed(inst, mode, &child_rows, used | bit, allowed_mask, eval_cols) {
                worst = worst.max(kc);
            } else {
                all_ok = false;
                break;
            }
        }
        if all_ok {
            let tot = u128::from(inst.probes[j].cost) + worst;
            best = Some(best.map_or(tot, |b| b.min(tot)));
        }
    }
    best
}

/// Compute all 6 `(policy class x bill)` optima (`None` denotes infeasible/infinite):
/// - `G`: global fixed static panel over all `K`
/// - `F`: per-initial-`p`-fiber fixed static panel
/// - `T`: adaptive decision forest over initial `p`-fibers
/// under `path` (worst-branch cost sum) and `union` (distinct probe ID cost union across forest).
pub fn solve_all_comparators(
    inst: &ObserverInstance,
    mode: AvailMode,
    eval_cols: &[usize],
) -> ComparatorMatrix {
    let all_rows: Vec<usize> = (0..inst.n_rows()).collect();
    if !valid_eval_request(inst, &all_rows, eval_cols) {
        return ComparatorMatrix {
            g_path: None,
            g_union: None,
            f_path: None,
            f_union: None,
            t_path: None,
            t_union: None,
        };
    }
    assert!(inst.probes.len() <= 16, "exhaustive subset enumerator expects <= 16 probes");
    let n = inst.probes.len();
    let end = 1u64 << n;

    let mut by_p: BTreeMap<i64, Vec<usize>> = BTreeMap::new();
    for (r, &pv) in inst.initial_report.iter().enumerate() {
        by_p.entry(pv).or_default().push(r);
    }

    let static_no_prereq = |mask: u64| -> bool {
        inst.prerequisite
            .iter()
            .enumerate()
            .all(|(j, req)| (mask & (1u64 << j)) == 0 || req.is_none())
    };

    // 1. G path / G union (single static panel across all rows -> path == unique-id union cost of panel)
    let mut g_path: Option<u128> = None;
    let mut g_union: Option<u128> = None;
    for mask in 0..end {
        if static_no_prereq(mask) && panel_decodes_rows(inst, mode, mask, &all_rows, eval_cols) {
            let cp = inst.subset_cost(mask);
            let cu = subset_unique_id_cost(inst, mask);
            g_path = Some(g_path.map_or(cp, |old| old.min(cp)));
            g_union = Some(g_union.map_or(cu, |old| old.min(cu)));
        }
    }

    // 2. Collect valid static masks per p-fiber for F path & F union
    let mut fiber_valid_masks: Vec<Vec<(u64, u128)>> = Vec::new();
    let mut f_possible = true;
    for rows in by_p.values() {
        let mut masks = Vec::new();
        for mask in 0..end {
            if static_no_prereq(mask) && panel_decodes_rows(inst, mode, mask, rows, eval_cols) {
                masks.push((mask, inst.subset_cost(mask)));
            }
        }
        if masks.is_empty() {
            f_possible = false;
            break;
        }
        fiber_valid_masks.push(masks);
    }

    let f_path = if f_possible {
        let mut worst = 0u128;
        for masks in &fiber_valid_masks {
            let mmin = masks.iter().map(|&(_, c)| c).min().unwrap();
            worst = worst.max(mmin);
        }
        Some(worst)
    } else {
        None
    };

    let mut f_union: Option<u128> = None;
    if f_possible {
        for allowed in 0..end {
            if fiber_valid_masks
                .iter()
                .all(|masks| masks.iter().any(|&(m, _)| (m & !allowed) == 0))
            {
                let cu = subset_unique_id_cost(inst, allowed);
                f_union = Some(f_union.map_or(cu, |old| old.min(cu)));
            }
        }
    }

    // 3. T path & T union
    let t_path = match solve_adaptive_with_budget(inst, mode, u128::MAX, eval_cols) {
        AdaptiveBudgetResult::Ready { min_cost } => Some(min_cost),
        _ => None,
    };

    let mut t_union: Option<u128> = None;
    if t_path.is_some() {
        for allowed in 0..end {
            let cu = subset_unique_id_cost(inst, allowed);
            if t_union.map_or(false, |best| cu >= best) {
                continue;
            }
            if by_p
                .values()
                .all(|rows| adaptive_dp_allowed(inst, mode, rows, 0, allowed, eval_cols).is_some())
            {
                t_union = Some(cu);
            }
        }
    }

    ComparatorMatrix {
        g_path,
        g_union,
        f_path,
        f_union,
        t_path,
        t_union,
    }
}
