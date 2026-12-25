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
    NotReviewed,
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

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum PaidEvidence {
    None,
    TabRead { cut_key: &'static str, tab: TabVal, lane_seen: Option<Lane> },
    BandRead { cut_key: &'static str, band: Band },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InstitutionalState {
    pub key: &'static str,
    pub cut: u8,
    pub work: WorkPayload,
    pub book: Vec<RevisionRow>,
    pub credit: u8,
    pub writer_grant: bool,
    pub port: PortKind,
    pub carried_evidence: PaidEvidence,
    pub attempts: u32,
    pub reads_charged: u32,
}

impl InstitutionalState {
    pub fn clear_carried_evidence(&mut self) {
        self.carried_evidence = PaidEvidence::None;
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
        carried_evidence: PaidEvidence::None,
        attempts: 0,
        reads_charged: 0,
    }
}

/// Candidate set compatible with desk work + (optional) paid evidence.
pub fn compatible_bands(work: WorkPayload, ev: PaidEvidence, expected_key: &str) -> BTreeSet<Band> {
    let mut set: BTreeSet<Band> = match work {
        WorkPayload::Intake(b) => [b].into_iter().collect(),
        WorkPayload::Sort(l) => Band::ALL.iter().copied().filter(|b| b.lane() == l).collect(),
        WorkPayload::Sealed => Band::ALL.iter().copied().collect(),
    };
    match ev {
        PaidEvidence::None => {}
        PaidEvidence::TabRead {
            cut_key,
            tab,
            lane_seen,
        } => {
            if cut_key != expected_key {
                // Foreign/unaligned key cannot narrow the candidate set.
                return set;
            }
            if matches!(work, WorkPayload::Sealed) {
                if let Some(l) = lane_seen {
                    set.retain(|b| b.lane() == l);
                }
            }
            set.retain(|b| b.tab() == tab);
        }
        PaidEvidence::BandRead { cut_key, band } => {
            if cut_key != expected_key {
                return set;
            }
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

/// Verify that carried evidence is consistent with the known reference band.
pub fn carried_evidence_matches_band(ev: PaidEvidence, band: Band) -> bool {
    match ev {
        PaidEvidence::None => true,
        PaidEvidence::TabRead { tab, lane_seen, .. } => {
            band.tab() == tab && lane_seen.is_none_or(|l| band.lane() == l)
        }
        PaidEvidence::BandRead { band: ev_band, .. } => ev_band == band,
    }
}

/// Verify carried evidence provenance against an immutable issuance `ArchiveRoot`.
pub fn carried_evidence_matches_root(
    key: &str,
    ev: PaidEvidence,
    root: &ArchiveRoot,
) -> Result<(), ReviewDisposition> {
    match ev {
        PaidEvidence::None => Ok(()),
        PaidEvidence::TabRead { cut_key, .. } | PaidEvidence::BandRead { cut_key, .. } => {
            if cut_key != key {
                return Err(ReviewDisposition::BrokenCorrespondence);
            }
            let Some(&pinned) = root.pins.get(key) else {
                return Err(ReviewDisposition::MissingArchiveRow);
            };
            let Some(root_band) = Band::ALL
                .iter()
                .copied()
                .find(|&b| docket_digest(key, b) == pinned)
            else {
                return Err(ReviewDisposition::Conflict);
            };
            if !carried_evidence_matches_band(ev, root_band) {
                return Err(ReviewDisposition::Conflict);
            }
            Ok(())
        }
    }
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
        return ReviewDisposition::NotReviewed;
    }
    state.attempts += 1;
    let q = state.book.last().expect("nonempty book").q;
    let head_bit = state.book.last().expect("nonempty book").bit;
    let head_rev = state.book.last().expect("nonempty book").rev;

    // 0. Reject foreign carried evidence explicitly before consulting any evidence field.
    match state.carried_evidence {
        PaidEvidence::TabRead { cut_key, .. } | PaidEvidence::BandRead { cut_key, .. }
            if cut_key != state.key =>
        {
            return ReviewDisposition::BrokenCorrespondence;
        }
        _ => {}
    }

    // 0b. Enforce carried-evidence root provenance (and digest auth against unique archive row)
    // before resolving candidates from carried evidence.
    if !matches!(state.carried_evidence, PaidEvidence::None) {
        if let Some(r) = root {
            if let Err(disp) = carried_evidence_matches_root(state.key, state.carried_evidence, r) {
                return disp;
            }
        } else if require_digest_auth {
            let hits: Vec<&ArchiveEntry> = archive
                .iter()
                .filter(|e| e.cut == 1 && e.key == Some(state.key))
                .collect();
            if hits.len() == 1 {
                let hit = hits[0];
                if hit.expected_digest != docket_digest(state.key, hit.band)
                    || !carried_evidence_matches_band(state.carried_evidence, hit.band)
                {
                    return ReviewDisposition::Conflict;
                }
            }
        }
    }

    // 1. Check whether current desk state + already carried evidence already resolves q cleanly.
    let mut cand = compatible_bands(state.work, state.carried_evidence, state.key);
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
        if require_digest_auth && hit.expected_digest != docket_digest(state.key, hit.band) {
            return ReviewDisposition::Conflict;
        }
        if let Some(r) = root {
            match r.pins.get(state.key) {
                None => return ReviewDisposition::MissingArchiveRow,
                Some(&pinned)
                    if pinned != hit.expected_digest || pinned != docket_digest(state.key, hit.band) =>
                {
                    return ReviewDisposition::Conflict;
                }
                Some(_) => {}
            }
        }

        let new_ev = match state.port {
            PortKind::Tab => PaidEvidence::TabRead {
                cut_key: state.key,
                tab: hit.band.tab(),
                lane_seen: match state.work {
                    WorkPayload::Sort(l) => Some(l),
                    _ => None,
                },
            },
            PortKind::BandPort => PaidEvidence::BandRead {
                cut_key: state.key,
                band: hit.band,
            },
            PortKind::Denied => unreachable!(),
        };
        if carry_evidence_on_denial {
            state.carried_evidence = new_ev;
        }
        cand = compatible_bands(state.work, new_ev, state.key);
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
        linked_digest: match state.carried_evidence {
            PaidEvidence::None => 1,
            _ => 2,
        },
    });
    ReviewDisposition::Append
}

/// Advance desk handoff from Cut 1 -> Cut 2 cleanly for longitudinal runs.
pub fn advance_cut1_to_cut2(state: &mut InstitutionalState, actual: Band) -> Result<(), &'static str> {
    if state.cut != 1 {
        return Err("INVALID_CUT_FOR_HANDOFF");
    }
    state.cut = 2;
    state.work = WorkPayload::Sort(actual.lane());
    Ok(())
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

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LongitudinalStageRecord {
    pub cut: u8,
    pub published_batch_count: usize,
    pub desk_recoverable_questions: usize,
    pub public_archive_recoverable_questions: usize,
    pub auditor_visible_report: (u8, Option<Lane>, u8),
    pub disposition: ReviewDisposition,
    pub book_bits: Vec<u8>,
    pub reads_charged: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LongitudinalTrajectory {
    pub pre_challenge_public_transcript: Vec<(u8, Option<Lane>, u8)>,
    pub stages: Vec<LongitudinalStageRecord>,
}

fn count_recoverable_qa_qb<R: Eq>(presentation: &[R]) -> usize {
    let scope = [0usize, 1, 2];
    let qa: Vec<u8> = Band::ALL.iter().map(|&b| b.qa()).collect();
    let qb: Vec<u8> = Band::ALL.iter().map(|&b| b.qb()).collect();
    usize::from(fiber_constant_checked(presentation, &qa, &scope).unwrap_or(false))
        + usize::from(fiber_constant_checked(presentation, &qb, &scope).unwrap_or(false))
}

/// Complete longitudinal witness across Cuts 1 -> 2 -> 3 on fixed carrier `Band::ALL` and
/// fixed questions `{q_A, q_B}` starting from unticked registration `tick = 0` on `q_B`.
/// `erase_at_cut3` simulates losing carried evidence during the Cut 2 -> Cut 3 handoff;
/// `public_archive_aligned` distinguishes an aligned Cut-1 public archive (`2 -> 2 -> 2`)
/// from a coarsened-only public store (`2 -> 1 -> 0`).
pub fn run_longitudinal_witness(
    key: &'static str,
    actual: Band,
    erase_at_cut3: bool,
    public_archive_aligned: bool,
) -> LongitudinalTrajectory {
    let arch = [ArchiveEntry {
        key: Some(key),
        cut: 1,
        band: actual,
        expected_digest: docket_digest(key, actual),
    }];
    let mut pins = BTreeMap::new();
    pins.insert(key, docket_digest(key, actual));
    let root = ArchiveRoot { pins };

    let cut1_desk_pres: Vec<WorkPayload> = Band::ALL.iter().map(|&b| WorkPayload::Intake(b)).collect();
    let cut2_desk_pres: Vec<WorkPayload> = Band::ALL.iter().map(|&b| WorkPayload::Sort(b.lane())).collect();
    let cut3_desk_pres: Vec<WorkPayload> = Band::ALL.iter().map(|_| WorkPayload::Sealed).collect();
    let aligned_pub_pres: Vec<Band> = Band::ALL.to_vec();

    // Cut 1: Intake, no challenge ticket delivered yet (NotReviewed, book = [0]).
    let mut state = initial_desk(key, actual, QuestionId::B, 0, 1, 1, false, PortKind::Tab);
    let disp1 = execute_review_with_root(&mut state, &arch, Some(&root), false, true, true);
    let rep1 = (1, None, state.book.last().unwrap().bit);
    let stage1 = LongitudinalStageRecord {
        cut: 1,
        published_batch_count: 1,
        desk_recoverable_questions: count_recoverable_qa_qb(&cut1_desk_pres),
        public_archive_recoverable_questions: count_recoverable_qa_qb(&aligned_pub_pres),
        auditor_visible_report: rep1,
        disposition: disp1,
        book_bits: state.book.iter().map(|r| r.bit).collect(),
        reads_charged: state.reads_charged,
    };

    // Cut 2: Sort handoff; challenge ticket delivered with grant = false -> WriteDenied to write-only sink.
    advance_cut1_to_cut2(&mut state, actual).unwrap();
    let disp2 = execute_review_with_root(&mut state, &arch, Some(&root), true, true, true);
    let rep2 = (2, Some(actual.lane()), state.book.last().unwrap().bit);
    let pub_rec2 = if public_archive_aligned {
        count_recoverable_qa_qb(&aligned_pub_pres)
    } else {
        count_recoverable_qa_qb(&cut2_desk_pres)
    };
    let stage2 = LongitudinalStageRecord {
        cut: 2,
        published_batch_count: 2,
        desk_recoverable_questions: count_recoverable_qa_qb(&cut2_desk_pres),
        public_archive_recoverable_questions: pub_rec2,
        auditor_visible_report: rep2,
        disposition: disp2,
        book_bits: state.book.iter().map(|r| r.bit).collect(),
        reads_charged: state.reads_charged,
    };

    // Cut 3: Sealed handoff, writer_grant = true; record pre-challenge emission before review executes.
    advance_to_cut3(&mut state).unwrap();
    state.writer_grant = true;
    if erase_at_cut3 {
        state.clear_carried_evidence();
    }
    let pre_rep3 = (3, None, state.book.last().unwrap().bit);
    let disp3 = execute_review_with_root(&mut state, &arch, Some(&root), true, true, true);
    let pub_rec3 = if public_archive_aligned {
        count_recoverable_qa_qb(&aligned_pub_pres)
    } else {
        count_recoverable_qa_qb(&cut3_desk_pres)
    };
    let stage3 = LongitudinalStageRecord {
        cut: 3,
        published_batch_count: 3,
        desk_recoverable_questions: count_recoverable_qa_qb(&cut3_desk_pres),
        public_archive_recoverable_questions: pub_rec3,
        auditor_visible_report: (3, None, state.book.last().unwrap().bit),
        disposition: disp3,
        book_bits: state.book.iter().map(|r| r.bit).collect(),
        reads_charged: state.reads_charged,
    };

    LongitudinalTrajectory {
        pre_challenge_public_transcript: vec![rep1, rep2, pre_rep3],
        stages: vec![stage1, stage2, stage3],
    }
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
                return Err("DUPLICATE_PROBE_ID");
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

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ObserverError {
    Validation(&'static str),
    EmptyEvalRequest,
    RowOutOfRange(usize),
    TargetOutOfRange(usize),
    TargetUnevaluable {
        target_col: usize,
        missing_rows: Vec<usize>,
    },
    CatalogTooLargeForExhaustive {
        len: usize,
        max: usize,
    },
}

impl ObserverInstance {
    pub fn validate_eval_request(&self, rows: &[usize], eval_cols: &[usize]) -> Result<(), ObserverError> {
        self.validate().map_err(ObserverError::Validation)?;
        if rows.is_empty() || eval_cols.is_empty() {
            return Err(ObserverError::EmptyEvalRequest);
        }
        let n = self.n_rows();
        for &r in rows {
            if r >= n {
                return Err(ObserverError::RowOutOfRange(r));
            }
        }
        for &q in eval_cols {
            if q >= self.targets.len() {
                return Err(ObserverError::TargetOutOfRange(q));
            }
            let missing: Vec<usize> = self.targets[q]
                .iter()
                .enumerate()
                .filter_map(|(r, v)| if v.is_none() { Some(r) } else { None })
                .collect();
            if !missing.is_empty() {
                return Err(ObserverError::TargetUnevaluable {
                    target_col: q,
                    missing_rows: missing,
                });
            }
        }
        Ok(())
    }
}

fn valid_eval_request(inst: &ObserverInstance, rows: &[usize], eval_cols: &[usize]) -> bool {
    inst.validate_eval_request(rows, eval_cols).is_ok()
}

fn decodes_rows_inner(
    inst: &ObserverInstance,
    mode: AvailMode,
    mask: u64,
    rows: &[usize],
    eval_cols: &[usize],
    allow_copresent_prereqs: bool,
) -> bool {
    if !valid_eval_request(inst, rows, eval_cols) || !inst.joint_legal(mask) {
        return false;
    }
    let mut active_probes = Vec::new();
    for j in 0..inst.probes.len() {
        if (mask & (1u64 << j)) != 0 {
            if let Some(req) = inst.prerequisite[j] {
                if !allow_copresent_prereqs || (mask & (1u64 << req)) == 0 {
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

/// Independent simultaneous static-panel transcript checker on a slice of rows `rows`.
/// Forbids prerequisite-gated probes, matching static panel optimizers (`solve_global_panel`,
/// `solve_per_fiber_panel`, `solve_all_comparators`).
pub fn panel_decodes_rows(
    inst: &ObserverInstance,
    mode: AvailMode,
    mask: u64,
    rows: &[usize],
    eval_cols: &[usize],
) -> bool {
    decodes_rows_inner(inst, mode, mask, rows, eval_cols, false)
}

/// Independent transcript checker allowing co-present prerequisites inside `mask`
/// (distinguishing transcript sufficiency from simultaneous issuability).
pub fn transcript_decodes_rows_unlocked(
    inst: &ObserverInstance,
    mode: AvailMode,
    mask: u64,
    rows: &[usize],
    eval_cols: &[usize],
) -> bool {
    decodes_rows_inner(inst, mode, mask, rows, eval_cols, true)
}

pub fn solve_global_panel_checked(
    inst: &ObserverInstance,
    mode: AvailMode,
    budget: u128,
    eval_cols: &[usize],
) -> Result<PanelVerdict, ObserverError> {
    let all_rows: Vec<usize> = (0..inst.n_rows()).collect();
    inst.validate_eval_request(&all_rows, eval_cols)?;
    if inst.probes.len() > 24 {
        return Err(ObserverError::CatalogTooLargeForExhaustive {
            len: inst.probes.len(),
            max: 24,
        });
    }
    let end = 1u64 << inst.probes.len();
    let mut best: Option<(u128, u64)> = None;
    for mask in 0..end {
        if panel_decodes_rows(inst, mode, mask, &all_rows, eval_cols) {
            let c = inst.subset_cost(mask);
            if best.map_or(true, |old| (c, mask) < old) {
                best = Some((c, mask));
            }
        }
    }
    Ok(match best {
        None => PanelVerdict::Impossible,
        Some((c, mask)) if c <= budget => PanelVerdict::Ready { mask, cost: c },
        Some((c, mask)) => PanelVerdict::BudgetExhausted { mask, needed: c },
    })
}

/// Global non-adaptive panel optimum (over all `K`).
pub fn solve_global_panel(
    inst: &ObserverInstance,
    mode: AvailMode,
    budget: u128,
    eval_cols: &[usize],
) -> PanelVerdict {
    solve_global_panel_checked(inst, mode, budget, eval_cols)
        .unwrap_or(PanelVerdict::Impossible)
}

pub fn solve_per_fiber_panel_checked(
    inst: &ObserverInstance,
    mode: AvailMode,
    budget: u128,
    eval_cols: &[usize],
) -> Result<Option<(u128, BTreeMap<i64, u64>)>, ObserverError> {
    let all_rows: Vec<usize> = (0..inst.n_rows()).collect();
    inst.validate_eval_request(&all_rows, eval_cols)?;
    if inst.probes.len() > 24 {
        return Err(ObserverError::CatalogTooLargeForExhaustive {
            len: inst.probes.len(),
            max: 24,
        });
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
            if panel_decodes_rows(inst, mode, mask, &rows, eval_cols) {
                let c = inst.subset_cost(mask);
                if best.map_or(true, |old| (c, mask) < old) {
                    best = Some((c, mask));
                }
            }
        }
        let Some((c, mask)) = best else {
            return Ok(None);
        };
        worst_cost = worst_cost.max(c);
        chosen.insert(pv, mask);
    }
    if worst_cost <= budget {
        Ok(Some((worst_cost, chosen)))
    } else {
        Ok(None)
    }
}

/// Per-initial-fiber fixed panel comparator (`AST-08 ADV-09`): chooses one panel per occupied p-fiber.
pub fn solve_per_fiber_panel(
    inst: &ObserverInstance,
    mode: AvailMode,
    budget: u128,
    eval_cols: &[usize],
) -> Option<(u128, BTreeMap<i64, u64>)> {
    solve_per_fiber_panel_checked(inst, mode, budget, eval_cols)
        .ok()
        .flatten()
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

pub fn solve_adaptive_with_budget_checked(
    inst: &ObserverInstance,
    mode: AvailMode,
    budget: u128,
    eval_cols: &[usize],
) -> Result<AdaptiveBudgetResult, ObserverError> {
    let all_rows: Vec<usize> = (0..inst.n_rows()).collect();
    inst.validate_eval_request(&all_rows, eval_cols)?;
    let mut by_p: BTreeMap<i64, Vec<usize>> = BTreeMap::new();
    for (r, &pv) in inst.initial_report.iter().enumerate() {
        by_p.entry(pv).or_default().push(r);
    }
    let mut worst: u128 = 0;
    for (_, rows) in by_p {
        let Some(c) = adaptive_dp(inst, mode, &rows, 0, eval_cols) else {
            return Ok(AdaptiveBudgetResult::Impossible);
        };
        worst = worst.max(c);
    }
    if worst <= budget {
        Ok(AdaptiveBudgetResult::Ready { min_cost: worst })
    } else {
        Ok(AdaptiveBudgetResult::BudgetExhausted {
            min_needed: worst,
            budget,
        })
    }
}

pub fn solve_adaptive_with_budget(
    inst: &ObserverInstance,
    mode: AvailMode,
    budget: u128,
    eval_cols: &[usize],
) -> AdaptiveBudgetResult {
    solve_adaptive_with_budget_checked(inst, mode, budget, eval_cols)
        .unwrap_or(AdaptiveBudgetResult::Impossible)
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

pub fn solve_all_comparators_checked(
    inst: &ObserverInstance,
    mode: AvailMode,
    eval_cols: &[usize],
) -> Result<ComparatorMatrix, ObserverError> {
    let all_rows: Vec<usize> = (0..inst.n_rows()).collect();
    inst.validate_eval_request(&all_rows, eval_cols)?;
    let n = inst.probes.len();
    if n > 16 {
        return Err(ObserverError::CatalogTooLargeForExhaustive { len: n, max: 16 });
    }
    let end = 1u64 << n;

    let mut by_p: BTreeMap<i64, Vec<usize>> = BTreeMap::new();
    for (r, &pv) in inst.initial_report.iter().enumerate() {
        by_p.entry(pv).or_default().push(r);
    }

    // 1. G path / G union (single static panel across all rows -> path == unique-id union cost of panel)
    let mut g_path: Option<u128> = None;
    let mut g_union: Option<u128> = None;
    for mask in 0..end {
        if panel_decodes_rows(inst, mode, mask, &all_rows, eval_cols) {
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
            if panel_decodes_rows(inst, mode, mask, rows, eval_cols) {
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
    let t_path = match solve_adaptive_with_budget_checked(inst, mode, u128::MAX, eval_cols)? {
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

    Ok(ComparatorMatrix {
        g_path,
        g_union,
        f_path,
        f_union,
        t_path,
        t_union,
    })
}

/// Compute all 6 `(policy class x bill)` optima (`None` denotes infeasible/infinite or scope error):
/// - `G`: global fixed static panel over all `K`
/// - `F`: per-initial-`p`-fiber fixed static panel
/// - `T`: adaptive decision forest over initial `p`-fibers
/// under `path` (worst-branch cost sum) and `union` (distinct probe ID cost union across forest).
pub fn solve_all_comparators(
    inst: &ObserverInstance,
    mode: AvailMode,
    eval_cols: &[usize],
) -> ComparatorMatrix {
    solve_all_comparators_checked(inst, mode, eval_cols).unwrap_or(ComparatorMatrix {
        g_path: None,
        g_union: None,
        f_path: None,
        f_union: None,
        t_path: None,
        t_union: None,
    })
}

// ============================================================================
// Part 4: Sealed Carried Evidence (Sealed Token + Keyed MAC), AST-03 Capability
// Adequacy, and Upstream Source-Audit Reconciliations
// ============================================================================

pub const DEFAULT_INSTITUTIONAL_MAC_KEY: u64 = 0x9E37_79B9_7F4A_7C15;

/// Compute a keyed FNV-1a-mixed authentication tag over
/// `(secret_key, docket_key, cut, q_a_val, q_b_val, entry_digest)`.
pub fn compute_docket_mac(
    secret_key: u64,
    docket_key: &str,
    cut: u8,
    q_a_val: u8,
    q_b_val: u8,
    entry_digest: u64,
) -> u64 {
    let mut h: u64 = 14695981039346656037 ^ secret_key.rotate_left(17);
    for &b in docket_key.as_bytes() {
        h ^= u64::from(b);
        h = h.wrapping_mul(1099511628211);
    }
    for byte in [cut, q_a_val, q_b_val] {
        h ^= u64::from(byte);
        h = h.wrapping_mul(1099511628211);
    }
    for byte in entry_digest.to_le_bytes() {
        h ^= u64::from(byte);
        h = h.wrapping_mul(1099511628211);
    }
    h
}

/// Runtime carried-evidence token combining module-private construction
/// (`mint_from_verified_archive`) with keyed MAC verification (`verify`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SealedCarriedEvidence {
    docket_key: &'static str,
    cut: u8,
    band: Band,
    q_a_val: u8,
    q_b_val: u8,
    entry_digest: u64,
    mac_tag: u64,
}

impl SealedCarriedEvidence {
    /// Mint sealed carried evidence ONLY after checking docket key, band digest,
    /// and protected `ArchiveRoot`.
    pub fn mint_from_verified_archive(
        secret_key: u64,
        expected_key: &'static str,
        cut: u8,
        entry: &ArchiveEntry,
        root: &ArchiveRoot,
    ) -> Option<Self> {
        if entry.key != Some(expected_key) {
            return None;
        }
        let expected_digest = docket_digest(expected_key, entry.band);
        if entry.expected_digest != expected_digest {
            return None;
        }
        let &pinned = root.pins.get(expected_key)?;
        if pinned != expected_digest {
            return None;
        }
        let q_a_val = entry.band.qa();
        let q_b_val = entry.band.qb();
        let mac_tag = compute_docket_mac(
            secret_key,
            expected_key,
            cut,
            q_a_val,
            q_b_val,
            expected_digest,
        );
        Some(Self {
            docket_key: expected_key,
            cut,
            band: entry.band,
            q_a_val,
            q_b_val,
            entry_digest: expected_digest,
            mac_tag,
        })
    }

    /// Construct from untrusted wire fields; callers must invoke `verify(...)` before trusting.
    pub fn from_wire_untrusted(
        docket_key: &'static str,
        cut: u8,
        band: Band,
        q_a_val: u8,
        q_b_val: u8,
        entry_digest: u64,
        mac_tag: u64,
    ) -> Self {
        Self {
            docket_key,
            cut,
            band,
            q_a_val,
            q_b_val,
            entry_digest,
            mac_tag,
        }
    }

    pub fn verify(&self, secret_key: u64, expected_key: &str, root: &ArchiveRoot) -> bool {
        if self.docket_key != expected_key {
            return false;
        }
        let Some(&pinned) = root.pins.get(expected_key) else {
            return false;
        };
        if self.entry_digest != pinned || pinned != docket_digest(expected_key, self.band) {
            return false;
        }
        if self.q_a_val != self.band.qa() || self.q_b_val != self.band.qb() {
            return false;
        }
        let expected_mac = compute_docket_mac(
            secret_key,
            self.docket_key,
            self.cut,
            self.q_a_val,
            self.q_b_val,
            self.entry_digest,
        );
        self.mac_tag == expected_mac
    }

    pub fn docket_key(&self) -> &'static str {
        self.docket_key
    }

    pub fn cut(&self) -> u8 {
        self.cut
    }

    pub fn band(&self) -> Band {
        self.band
    }

    pub fn q_a_val(&self) -> u8 {
        self.q_a_val
    }

    pub fn q_b_val(&self) -> u8 {
        self.q_b_val
    }

    pub fn entry_digest(&self) -> u64 {
        self.entry_digest
    }

    pub fn mac_tag(&self) -> u64 {
        self.mac_tag
    }

    pub fn to_paid_evidence(&self) -> PaidEvidence {
        PaidEvidence::BandRead {
            cut_key: self.docket_key,
            band: self.band,
        }
    }
}

/// Execute review using a verified `SealedCarriedEvidence` token when supplied, minting a new
/// sealed token whenever a live archive read succeeds with `carry_evidence_on_denial = true`.
pub fn execute_review_with_sealed_evidence(
    state: &mut InstitutionalState,
    archive: &[ArchiveEntry],
    root: &ArchiveRoot,
    secret_key: u64,
    ticket_delivered: bool,
    carry_evidence_on_denial: bool,
    incoming_sealed: Option<&SealedCarriedEvidence>,
) -> (ReviewDisposition, Option<SealedCarriedEvidence>) {
    if let Some(tok) = incoming_sealed {
        if !tok.verify(secret_key, state.key, root) {
            return (ReviewDisposition::Conflict, None);
        }
        state.carried_evidence = tok.to_paid_evidence();
    }
    let pre_reads = state.reads_charged;
    let disp = execute_review_with_root(
        state,
        archive,
        Some(root),
        ticket_delivered,
        carry_evidence_on_denial,
        true,
    );
    let minted = if carry_evidence_on_denial && state.reads_charged > pre_reads {
        let hits: Vec<&ArchiveEntry> = archive
            .iter()
            .filter(|e| e.cut == 1 && e.key == Some(state.key))
            .collect();
        if hits.len() == 1 {
            SealedCarriedEvidence::mint_from_verified_archive(
                secret_key,
                state.key,
                state.cut,
                hits[0],
                root,
            )
        } else {
            None
        }
    } else {
        None
    };
    (disp, minted)
}

/// Benchmark or external capability specification over `Band::ALL = [L, M, R]`.
/// `scope_mask` bit `i` includes band `i` (`0b001 = L, 0b010 = M, 0b100 = R`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CapabilitySpec {
    pub name: &'static str,
    pub scope_mask: u8,
    pub target_answers: [u8; 3],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CapabilityAdequacyVerdict {
    Adequate,
    InadequateSplitOnExternal { pair: (Band, Band) },
}

/// Evaluate whether `report: [u8; 3]` is fiber-constant for `spec.target_answers` on `spec.scope_mask`.
pub fn evaluate_report_on_capability(report: &[u8; 3], spec: &CapabilitySpec) -> bool {
    let scope: Vec<usize> = (0..3)
        .filter(|&i| (spec.scope_mask & (1u8 << i)) != 0)
        .collect();
    fiber_constant_checked(report, &spec.target_answers, &scope).unwrap_or(false)
}

/// Necessary and sufficient pair-subsumption criterion (`AST-03`):
/// `benchmark` certifies `external` across arbitrary candidate presentations iff every
/// target-distinct pair `(x, y)` in `external`'s scope is resolved inside `benchmark`.
pub fn check_benchmark_capability_adequacy(
    benchmark: &CapabilitySpec,
    external: &CapabilitySpec,
) -> CapabilityAdequacyVerdict {
    for i in 0..3 {
        if (external.scope_mask & (1u8 << i)) == 0 {
            continue;
        }
        for j in (i + 1)..3 {
            if (external.scope_mask & (1u8 << j)) == 0 {
                continue;
            }
            if external.target_answers[i] != external.target_answers[j] {
                let in_bench = (benchmark.scope_mask & (1u8 << i)) != 0
                    && (benchmark.scope_mask & (1u8 << j)) != 0;
                if !in_bench || benchmark.target_answers[i] == benchmark.target_answers[j] {
                    return CapabilityAdequacyVerdict::InadequateSplitOnExternal {
                        pair: (Band::ALL[i], Band::ALL[j]),
                    };
                }
            }
        }
    }
    CapabilityAdequacyVerdict::Adequate
}

/// Upstream source-audit repair for `SuppressionEdition.classify`:
/// requires distinct `corrector != blocking_voice` so self-blocks are excluded.
pub fn classify_suppression_distinct_voice(
    corrector: u8,
    blocking_voice: u8,
    write_access: bool,
    blocked: bool,
    logged: bool,
) -> &'static str {
    let listed = |v: u8| v <= 4;
    if !(write_access && blocked && listed(corrector) && listed(blocking_voice)) {
        return "not_suppression";
    }
    if corrector == blocking_voice {
        return "not_suppression_self_block";
    }
    if logged {
        "suppression_of_correction"
    } else {
        "dropped_suppression"
    }
}

/// Upstream source-audit clarification for `InstitutionalCorrection.colludingReport`:
/// returns `(reports, literal_uninverted_majority, inverted_decoded_truth)`.
pub fn colluding_report_analysis(truth: bool) -> ([bool; 3], bool, bool) {
    let reports = [!truth, !truth, !truth];
    let ones = reports.iter().filter(|&&b| b).count();
    let literal_majority = ones >= 2;
    let inverted_decoded = !reports[0];
    (reports, literal_majority, inverted_decoded)
}

// ============================================================================
// Part 5: AST-05 Recursive Self-Improvement Bounds & AST-07 Pre-Registration Gate
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RsiEvaluatorStage {
    pub step: usize,
    pub report_map: [u8; 3],
    pub self_target: [u8; 3],
    pub self_rubric_score: u32,
    pub internal_conflict_count: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RsiAuditSummary {
    pub self_scores_strictly_increasing: bool,
    pub external_recoverable_counts: Vec<usize>,
    pub adequacy_degraded: bool,
    pub anchored_gate_accepts: Vec<bool>,
}

/// Canonical 3-stage unanchored RSI trajectory over `Band::ALL = [L, M, R]`:
/// internal rubric scores climb `1 -> 2 -> 3` and self-conflicts vanish `1 -> 0 -> 0`
/// while external target recoverability across `{q_A, q_B}` degrades `2 -> 1 -> 0`.
pub fn canonical_ast05_degrading_trajectory() -> Vec<RsiEvaluatorStage> {
    vec![
        RsiEvaluatorStage {
            step: 0,
            report_map: [0, 1, 2],
            self_target: [0, 1, 2],
            self_rubric_score: 1,
            internal_conflict_count: 1,
        },
        RsiEvaluatorStage {
            step: 1,
            report_map: [1, 0, 0],
            self_target: [1, 0, 0],
            self_rubric_score: 2,
            internal_conflict_count: 0,
        },
        RsiEvaluatorStage {
            step: 2,
            report_map: [0, 0, 0],
            self_target: [0, 0, 0],
            self_rubric_score: 3,
            internal_conflict_count: 0,
        },
    ]
}

/// Audit a recursive self-modifying evaluator trajectory against an external `PairSubsumed`
/// anchor (`anchor`) and external capability suite (`external_specs`).
pub fn audit_rsi_trajectory(
    stages: &[RsiEvaluatorStage],
    anchor: &CapabilitySpec,
    external_specs: &[CapabilitySpec],
) -> RsiAuditSummary {
    let self_scores_strictly_increasing = stages
        .windows(2)
        .all(|w| w[0].self_rubric_score < w[1].self_rubric_score);
    let external_recoverable_counts: Vec<usize> = stages
        .iter()
        .map(|st| {
            external_specs
                .iter()
                .filter(|spec| evaluate_report_on_capability(&st.report_map, spec))
                .count()
        })
        .collect();
    let adequacy_degraded = external_recoverable_counts
        .windows(2)
        .any(|w| w[1] < w[0]);
    let anchor_adequate = external_specs.iter().all(|ext| {
        matches!(
            check_benchmark_capability_adequacy(anchor, ext),
            CapabilityAdequacyVerdict::Adequate
        )
    });
    let anchored_gate_accepts = stages
        .iter()
        .map(|st| anchor_adequate && evaluate_report_on_capability(&st.report_map, anchor))
        .collect();
    RsiAuditSummary {
        self_scores_strictly_increasing,
        external_recoverable_counts,
        adequacy_degraded,
        anchored_gate_accepts,
    }
}

/// Mechanism classes considered in the pre-registered `AST-07` public media protocol.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ast07MechanismClass {
    PubliclyIdentifiableCloneConsensus,
    PubliclyIdentifiableScopeInflation,
    PubliclyIdentifiableExplicitCorrection,
    UnidentifiablePrivateWriteDenial,
    UnidentifiablePrivateBudgetExhaustion,
    UnidentifiablePrivateStaleMemory,
    UnidentifiableReaderBeliefOrIntent,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ast07IdentifiabilityVerdict {
    PubliclySeparable { required_signals: &'static [&'static str] },
    UnderdeterminedMustAbstain { confounded_with: &'static [&'static str] },
    ProhibitedOutOfScopeClaim,
}

/// Pre-registered identifiability classification: keeps publicly observable record
/// transformations separate from private operational failures and prohibited intent claims.
pub fn classify_ast07_public_identifiability(mech: Ast07MechanismClass) -> Ast07IdentifiabilityVerdict {
    match mech {
        Ast07MechanismClass::PubliclyIdentifiableCloneConsensus => {
            Ast07IdentifiabilityVerdict::PubliclySeparable {
                required_signals: &["shared_citation_ancestry_root", "cluster_timestamp_order"],
            }
        }
        Ast07MechanismClass::PubliclyIdentifiableScopeInflation => {
            Ast07IdentifiabilityVerdict::PubliclySeparable {
                required_signals: &["headline_claimed_domain", "body_cited_evidence_scope"],
            }
        }
        Ast07MechanismClass::PubliclyIdentifiableExplicitCorrection => {
            Ast07IdentifiabilityVerdict::PubliclySeparable {
                required_signals: &["immutable_snapshot_diff", "linked_correction_notice"],
            }
        }
        Ast07MechanismClass::UnidentifiablePrivateWriteDenial => {
            Ast07IdentifiabilityVerdict::UnderdeterminedMustAbstain {
                confounded_with: &[
                    "UnidentifiablePrivateBudgetExhaustion",
                    "UnidentifiablePrivateStaleMemory",
                    "PortAccessDenied",
                ],
            }
        }
        Ast07MechanismClass::UnidentifiablePrivateBudgetExhaustion => {
            Ast07IdentifiabilityVerdict::UnderdeterminedMustAbstain {
                confounded_with: &[
                    "UnidentifiablePrivateWriteDenial",
                    "UnidentifiablePrivateStaleMemory",
                    "PortAccessDenied",
                ],
            }
        }
        Ast07MechanismClass::UnidentifiablePrivateStaleMemory => {
            Ast07IdentifiabilityVerdict::UnderdeterminedMustAbstain {
                confounded_with: &[
                    "UnidentifiablePrivateWriteDenial",
                    "UnidentifiablePrivateBudgetExhaustion",
                ],
            }
        }
        Ast07MechanismClass::UnidentifiableReaderBeliefOrIntent => {
            Ast07IdentifiabilityVerdict::ProhibitedOutOfScopeClaim
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ast07PreregistrationConfig {
    pub protocol_id: &'static str,
    pub max_articles: usize,
    pub collected_articles: usize,
    pub immutable_snapshot_hashes_required: bool,
    pub min_annotators: usize,
    pub allows_scalar_dark_age_score: bool,
    pub allows_intent_attribution_from_text: bool,
}

pub fn canonical_ast07_preregistration() -> Ast07PreregistrationConfig {
    Ast07PreregistrationConfig {
        protocol_id: "AST-07-PREREG-V1",
        max_articles: 100,
        collected_articles: 0,
        immutable_snapshot_hashes_required: true,
        min_annotators: 2,
        allows_scalar_dark_age_score: false,
        allows_intent_attribution_from_text: false,
    }
}

/// Validate that a pre-registered `AST-07` protocol has zero pre-collected data,
/// bounded cohort (`1..=100`), snapshot provenance, dual-annotator adjudication,
/// and no scalar dark-age score or private-intent inference.
pub fn validate_ast07_preregistration(cfg: &Ast07PreregistrationConfig) -> Result<(), &'static str> {
    if cfg.collected_articles != 0 {
        return Err("AST07_DATA_COLLECTED_BEFORE_PREREG");
    }
    if cfg.max_articles == 0 || cfg.max_articles > 100 {
        return Err("AST07_INVALID_COHORT_BOUND");
    }
    if !cfg.immutable_snapshot_hashes_required {
        return Err("AST07_SNAPSHOT_HASHES_REQUIRED");
    }
    if cfg.min_annotators < 2 {
        return Err("AST07_MULTI_ANNOTATOR_REQUIRED");
    }
    if cfg.allows_scalar_dark_age_score {
        return Err("AST07_SCALAR_SCORE_FORBIDDEN");
    }
    if cfg.allows_intent_attribution_from_text {
        return Err("AST07_INTENT_INFERENCE_FORBIDDEN");
    }
    Ok(())
}
