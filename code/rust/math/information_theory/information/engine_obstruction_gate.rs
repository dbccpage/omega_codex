//! DER-15050: Wave 2 Test 4 (`H_transfer`) Lean adapter mirror, exact `F_2` parity
//! solution/dual-mask certifier, and pinned cross-repository provenance record linking
//! `anomalon` PR `#1715` (`bf2add110785df7065f454e35776774e0c5346c9`) back to
//! `omega_codex` derivations `DER-14502` and `DER-13002..13004`.
//!
//! Lean module mirrored:
//! - `WitnessedDifference.EngineObstructionGate`
//!   (`fm/lean/WitnessedDifference/EngineObstructionGate.lean`)
//!
//! Exact integers and booleans only; zero floats; zero `unwrap`/`expect`/`panic!`;
//! 100% checked arithmetic and bounds-checked slice lookups returning typed [`Refused`].
//! AuthorityEffect: None.

/// Maximum finite inventory size accepted by the adapter checks.
pub const MAX_RECORDS: usize = 4_096;
/// Maximum `F_2` parity matrix row count.
pub const MAX_PARITY_ROWS: usize = 64;
/// Maximum `F_2` parity matrix column count.
pub const MAX_PARITY_COLS: usize = 64;

/// Pinned `anomalon` PR URL implementing the live Woland + Hella gate (`H_transfer`).
pub const ANOMALON_DRAFT_PR_URL: &str = "https://github.com/dbccpage/anomalon/pull/1715";
/// Pinned `anomalon` commit SHA audited PASS on `feat/test4-descent-obstruction-gate`.
pub const ANOMALON_COMMIT_SHA: &str = "bf2add110785df7065f454e35776774e0c5346c9";
/// Pinned pre-link `omega_codex@17dab78b` `dag/derivation_dag.json` SHA-256 digest.
pub const PINNED_DERIVATION_DAG_SHA256: &str =
    "ad9b0b08a0c6b45d9cd47a03ab0bfe4577712a1827e242fbb05373707484a640";
/// Pinned frozen 60-case held-out benchmark input manifest SHA-256 digest.
pub const FROZEN_BENCHMARK_MANIFEST_SHA256: &str =
    "984ead269fb5079c8a9cf7d0fb97592c8a5e11de8512239185ab28f308f222a8";
/// Pinned minimum passing Rust test count recorded on `anomalon#1715`.
pub const PINNED_MIN_RUST_TESTS: usize = 544;
/// Pinned minimum passing Python test count recorded on `anomalon#1715`.
pub const PINNED_MIN_PYTHON_TESTS: usize = 72;

/// Enum-enforced `AuthorityEffect: None` marker.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AuthorityEffect {
    None,
}

impl AuthorityEffect {
    pub const fn as_str(self) -> &'static str {
        match self {
            AuthorityEffect::None => "None",
        }
    }
}

/// Typed refusal returned on arithmetic overflow, capacity cap violation, or malformed inputs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    Overflow {
        op: &'static str,
    },
    DomainBound {
        param: &'static str,
        given: usize,
        max: usize,
    },
    InvalidModel {
        reason: &'static str,
    },
}

pub fn ck_add_usize(a: usize, b: usize, op: &'static str) -> Result<usize, Refused> {
    a.checked_add(b).ok_or(Refused::Overflow { op })
}

pub fn ck_get<'a, T>(slice: &'a [T], idx: usize, reason: &'static str) -> Result<&'a T, Refused> {
    slice.get(idx).ok_or(Refused::InvalidModel { reason })
}

pub fn ck_get_mut<'a, T>(
    slice: &'a mut [T],
    idx: usize,
    reason: &'static str,
) -> Result<&'a mut T, Refused> {
    slice.get_mut(idx).ok_or(Refused::InvalidModel { reason })
}

fn validate_record_count(n: usize) -> Result<(), Refused> {
    if n > MAX_RECORDS {
        return Err(Refused::DomainBound {
            param: "n",
            given: n,
            max: MAX_RECORDS,
        });
    }
    Ok(())
}

// ============================================================================
// 1. Stage A / Stage B Report-Descent Mirror (`Factor` vs `MinResidue`)
// ============================================================================

/// Explicit Stage A refusal reasons (strictly separated from Stage B semantic residues).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StageARefusal {
    MissingScope,
    DigestMismatch,
    SlotTransplant,
    InvalidTerms,
    CapacityExceeded,
}

/// Image-scoped factor certificate (`rows` in deterministic first-occurrence order;
/// `rows = []` on validated `n = 0`; `lookup` returns `None` outside observed image).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FactorWitness<Q, A> {
    pub inventory_len: usize,
    pub rows: Vec<(Q, A)>,
    pub authority_effect: AuthorityEffect,
}

impl<Q: Eq, A> FactorWitness<Q, A> {
    pub fn lookup(&self, key: &Q) -> Option<&A> {
        for (k, v) in &self.rows {
            if k == key {
                return Some(v);
            }
        }
        None
    }
}

/// Lexicographically first colliding pair `(i, j)` (`i < j`, `q[i] == q[j]`, `a[i] != a[j]`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MinResidueWitness<Q, A> {
    pub i: usize,
    pub j: usize,
    pub report: Q,
    pub readout_i: A,
    pub readout_j: A,
    pub authority_effect: AuthorityEffect,
}

/// Total Stage B outcome for a validated finite table `(reports, readouts)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TableDecision<Q, A> {
    Factor(FactorWitness<Q, A>),
    MinResidue(MinResidueWitness<Q, A>),
}

/// Strict 3-way authoritative gate outcome enforcing Stage A before Stage B precedence.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GateDecision<Q, A> {
    StageARefused(StageARefusal),
    StageBFactor(FactorWitness<Q, A>),
    StageBResidue(MinResidueWitness<Q, A>),
}

/// Constructive Rust mirror of `EngineObstructionGate.decideTable`.
///
/// Requires total equivalence (`Eq`) on both `Q` and `A` so partial/non-reflexive
/// types (such as floating-point wrappers) cannot satisfy the finite table boundary:
///
/// ```compile_fail
/// use omega_codex_kernels::spine::information::engine_obstruction_gate::decide_table;
/// #[derive(Clone, PartialEq)]
/// struct PartialOnly(u8);
/// let _ = decide_table(&[PartialOnly(0)], &[0u8]);
/// ```
pub fn decide_table<Q: Clone + Eq, A: Clone + Eq>(
    reports: &[Q],
    readouts: &[A],
) -> Result<TableDecision<Q, A>, Refused> {
    if reports.len() != readouts.len() {
        return Err(Refused::InvalidModel {
            reason: "table_len_mismatch",
        });
    }
    let n = reports.len();
    validate_record_count(n)?;
    for i in 0..n {
        let qi = ck_get(reports, i, "dec_qi")?;
        let ai = ck_get(readouts, i, "dec_ai")?;
        let start_j = ck_add_usize(i, 1, "dec_next_j")?;
        for j in start_j..n {
            let qj = ck_get(reports, j, "dec_qj")?;
            let aj = ck_get(readouts, j, "dec_aj")?;
            if qi == qj && ai != aj {
                return Ok(TableDecision::MinResidue(MinResidueWitness {
                    i,
                    j,
                    report: qi.clone(),
                    readout_i: ai.clone(),
                    readout_j: aj.clone(),
                    authority_effect: AuthorityEffect::None,
                }));
            }
        }
    }
    let mut rows: Vec<(Q, A)> = Vec::new();
    for i in 0..n {
        let qi = ck_get(reports, i, "fac_qi")?;
        let ai = ck_get(readouts, i, "fac_ai")?;
        if !rows.iter().any(|(k, _)| k == qi) {
            rows.push((qi.clone(), ai.clone()));
        }
    }
    Ok(TableDecision::Factor(FactorWitness {
        inventory_len: n,
        rows,
        authority_effect: AuthorityEffect::None,
    }))
}

/// Constructive Rust mirror of `EngineObstructionGate.evaluateGate` (Stage A before Stage B).
pub fn evaluate_gate<Q: Clone + Eq, A: Clone + Eq>(
    stage_a_error: Option<StageARefusal>,
    reports: &[Q],
    readouts: &[A],
) -> Result<GateDecision<Q, A>, Refused> {
    if let Some(err) = stage_a_error {
        return Ok(GateDecision::StageARefused(err));
    }
    match decide_table(reports, readouts)? {
        TableDecision::Factor(w) => Ok(GateDecision::StageBFactor(w)),
        TableDecision::MinResidue(r) => Ok(GateDecision::StageBResidue(r)),
    }
}

/// Independent checker verifying a [`FactorWitness`] against raw `(reports, readouts)`.
pub fn verify_factor_witness<Q: Eq, A: Eq>(
    reports: &[Q],
    readouts: &[A],
    witness: &FactorWitness<Q, A>,
) -> Result<bool, Refused> {
    validate_record_count(reports.len())?;
    validate_record_count(readouts.len())?;
    if witness.rows.len() > MAX_RECORDS {
        return Err(Refused::DomainBound {
            param: "factor_rows",
            given: witness.rows.len(),
            max: MAX_RECORDS,
        });
    }
    if reports.len() != readouts.len() || witness.inventory_len != reports.len() {
        return Ok(false);
    }
    // Keys must be pairwise distinct and every row must correspond to an observed record.
    for idx in 0..witness.rows.len() {
        let (ki, vi) = ck_get(&witness.rows, idx, "vf_ki")?;
        let next = ck_add_usize(idx, 1, "vf_next")?;
        for jdx in next..witness.rows.len() {
            let (kj, _) = ck_get(&witness.rows, jdx, "vf_kj")?;
            if ki == kj {
                return Ok(false);
            }
        }
        let mut observed = false;
        for r in 0..reports.len() {
            if ck_get(reports, r, "vf_r")? == ki && ck_get(readouts, r, "vf_a")? == vi {
                observed = true;
                break;
            }
        }
        if !observed {
            return Ok(false);
        }
    }
    for r in 0..reports.len() {
        let qr = ck_get(reports, r, "vf_hit_q")?;
        let ar = ck_get(readouts, r, "vf_hit_a")?;
        if witness.lookup(qr) != Some(ar) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Independent checker verifying a lex-first [`MinResidueWitness`] against raw `(reports, readouts)`.
pub fn verify_min_residue_witness<Q: Eq, A: Eq>(
    reports: &[Q],
    readouts: &[A],
    witness: &MinResidueWitness<Q, A>,
) -> Result<bool, Refused> {
    validate_record_count(reports.len())?;
    validate_record_count(readouts.len())?;
    if reports.len() != readouts.len() {
        return Ok(false);
    }
    let n = reports.len();
    if witness.i >= witness.j || witness.j >= n {
        return Ok(false);
    }
    let qi = ck_get(reports, witness.i, "vmr_qi")?;
    let qj = ck_get(reports, witness.j, "vmr_qj")?;
    let ai = ck_get(readouts, witness.i, "vmr_ai")?;
    let aj = ck_get(readouts, witness.j, "vmr_aj")?;
    if qi != &witness.report
        || qj != &witness.report
        || ai != &witness.readout_i
        || aj != &witness.readout_j
        || ai == aj
        || witness.authority_effect != AuthorityEffect::None
    {
        return Ok(false);
    }
    // Verify lexicographic minimality: no colliding pair (p, q) precedes (witness.i, witness.j).
    for p in 0..=witness.i {
        let qp = ck_get(reports, p, "vmr_qp")?;
        let ap = ck_get(readouts, p, "vmr_ap")?;
        let start_q = ck_add_usize(p, 1, "vmr_next_q")?;
        let end_q = if p == witness.i { witness.j } else { n };
        for q in start_q..end_q {
            if ck_get(reports, q, "vmr_qq")? == qp && ck_get(readouts, q, "vmr_aq")? != ap {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

// ============================================================================
// 2. Exact `F_2` Parity Solution / Dual-Mask Certifier and Conjunction Gate
// ============================================================================

/// Finite `F_2` parity system `A x = b` (`rows` has `m` rows of length `k`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct F2ParitySystem {
    pub num_vars: usize,
    pub rows: Vec<Vec<bool>>,
    pub rhs: Vec<bool>,
}

/// Positive `F_2` solution witness (`A x = b`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParitySolutionWitness {
    pub x: Vec<bool>,
    pub authority_effect: AuthorityEffect,
}

/// Negative `F_2` dual-mask witness (`w^T A = 0` and `w^T b = 1`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParityDualMaskWitness {
    pub w: Vec<bool>,
    pub authority_effect: AuthorityEffect,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ParityDecision {
    Solution(ParitySolutionWitness),
    DualMask(ParityDualMaskWitness),
}

impl F2ParitySystem {
    pub fn validate(&self) -> Result<(), Refused> {
        if self.rows.len() > MAX_PARITY_ROWS {
            return Err(Refused::DomainBound {
                param: "parity_rows",
                given: self.rows.len(),
                max: MAX_PARITY_ROWS,
            });
        }
        if self.num_vars > MAX_PARITY_COLS {
            return Err(Refused::DomainBound {
                param: "parity_cols",
                given: self.num_vars,
                max: MAX_PARITY_COLS,
            });
        }
        if self.rows.len() != self.rhs.len() {
            return Err(Refused::InvalidModel {
                reason: "parity_rhs_len_mismatch",
            });
        }
        for row in &self.rows {
            if row.len() != self.num_vars {
                return Err(Refused::InvalidModel {
                    reason: "parity_row_width_mismatch",
                });
            }
        }
        Ok(())
    }

    pub fn verify_solution(&self, x: &[bool]) -> Result<bool, Refused> {
        self.validate()?;
        if x.len() != self.num_vars {
            return Ok(false);
        }
        for r in 0..self.rows.len() {
            let row = ck_get(&self.rows, r, "ps_row")?;
            let mut acc = false;
            for c in 0..self.num_vars {
                acc ^= *ck_get(row, c, "ps_cell")? && *ck_get(x, c, "ps_x")?;
            }
            if acc != *ck_get(&self.rhs, r, "ps_rhs")? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub fn verify_dual_mask(&self, w: &[bool]) -> Result<bool, Refused> {
        self.validate()?;
        if w.len() != self.rows.len() {
            return Ok(false);
        }
        for c in 0..self.num_vars {
            let mut acc = false;
            for r in 0..self.rows.len() {
                let row = ck_get(&self.rows, r, "pd_row")?;
                acc ^= *ck_get(w, r, "pd_w")? && *ck_get(row, c, "pd_cell")?;
            }
            if acc {
                return Ok(false);
            }
        }
        let mut rhs_acc = false;
        for r in 0..self.rows.len() {
            rhs_acc ^= *ck_get(w, r, "pd_wb")? && *ck_get(&self.rhs, r, "pd_b")?;
        }
        Ok(rhs_acc)
    }

    /// Exact `GF(2)` elimination tracking row-combination masks to emit either a verified
    /// solution `A x = b` or a verified dual mask `w^T A = 0, w^T b = 1`.
    pub fn solve_or_dual_mask(&self) -> Result<ParityDecision, Refused> {
        self.validate()?;
        let m = self.rows.len();
        let k = self.num_vars;

        let mut mat: Vec<Vec<bool>> = self.rows.clone();
        let mut b: Vec<bool> = self.rhs.clone();
        let mut masks: Vec<Vec<bool>> = Vec::with_capacity(m);
        for r in 0..m {
            let mut row_mask = vec![false; m];
            *ck_get_mut(&mut row_mask, r, "mask_init")? = true;
            masks.push(row_mask);
        }

        let mut pivot_row = 0usize;
        let mut pivot_cols: Vec<(usize, usize)> = Vec::new();
        for col in 0..k {
            if pivot_row >= m {
                break;
            }
            let mut found: Option<usize> = None;
            for r in pivot_row..m {
                let row_ref = ck_get(&mat, r, "elim_find_row")?;
                if *ck_get(row_ref, col, "elim_find_col")? {
                    found = Some(r);
                    break;
                }
            }
            let Some(p) = found else {
                continue;
            };
            if p != pivot_row {
                let tmp_row = ck_get(&mat, pivot_row, "swap_r1")?.clone();
                let p_row = ck_get(&mat, p, "swap_r2")?.clone();
                *ck_get_mut(&mut mat, pivot_row, "swap_w1")? = p_row;
                *ck_get_mut(&mut mat, p, "swap_w2")? = tmp_row;

                let tmp_b = *ck_get(&b, pivot_row, "swap_b1")?;
                let p_b = *ck_get(&b, p, "swap_b2")?;
                *ck_get_mut(&mut b, pivot_row, "swap_bw1")? = p_b;
                *ck_get_mut(&mut b, p, "swap_bw2")? = tmp_b;

                let tmp_m = ck_get(&masks, pivot_row, "swap_m1")?.clone();
                let p_m = ck_get(&masks, p, "swap_m2")?.clone();
                *ck_get_mut(&mut masks, pivot_row, "swap_mw1")? = p_m;
                *ck_get_mut(&mut masks, p, "swap_mw2")? = tmp_m;
            }

            let piv_row_clone = ck_get(&mat, pivot_row, "piv_clone")?.clone();
            let piv_b = *ck_get(&b, pivot_row, "piv_b")?;
            let piv_mask_clone = ck_get(&masks, pivot_row, "piv_m")?.clone();

            for r in 0..m {
                if r == pivot_row {
                    continue;
                }
                let need_xor = *ck_get(ck_get(&mat, r, "xor_chk_r")?, col, "xor_chk_c")?;
                if need_xor {
                    let target_row = ck_get_mut(&mut mat, r, "xor_t_row")?;
                    for c in 0..k {
                        let cell = ck_get_mut(target_row, c, "xor_t_c")?;
                        *cell ^= *ck_get(&piv_row_clone, c, "xor_p_c")?;
                    }
                    let tb = ck_get_mut(&mut b, r, "xor_tb")?;
                    *tb ^= piv_b;
                    let target_mask = ck_get_mut(&mut masks, r, "xor_tm")?;
                    for idx in 0..m {
                        let mc = ck_get_mut(target_mask, idx, "xor_tm_c")?;
                        *mc ^= *ck_get(&piv_mask_clone, idx, "xor_pm_c")?;
                    }
                }
            }
            pivot_cols.push((pivot_row, col));
            pivot_row = ck_add_usize(pivot_row, 1, "piv_inc")?;
        }

        // Check for any zero row with rhs = true -> immediate verified dual mask!
        for r in pivot_row..m {
            if *ck_get(&b, r, "chk_b")? {
                let w = ck_get(&masks, r, "dual_mask_r")?.clone();
                if !self.verify_dual_mask(&w)? {
                    return Err(Refused::InvalidModel {
                        reason: "dual_mask_self_check_failed",
                    });
                }
                return Ok(ParityDecision::DualMask(ParityDualMaskWitness {
                    w,
                    authority_effect: AuthorityEffect::None,
                }));
            }
        }

        let mut x = vec![false; k];
        for &(r, col) in &pivot_cols {
            *ck_get_mut(&mut x, col, "sol_set")? = *ck_get(&b, r, "sol_b")?;
        }
        if !self.verify_solution(&x)? {
            return Err(Refused::InvalidModel {
                reason: "parity_solution_self_check_failed",
            });
        }
        Ok(ParityDecision::Solution(ParitySolutionWitness {
            x,
            authority_effect: AuthorityEffect::None,
        }))
    }
}

/// Declared conjunction certificate requiring BOTH positive witnesses.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConjunctionWitness<Q, A> {
    pub factor: FactorWitness<Q, A>,
    pub parity: ParitySolutionWitness,
    pub authority_effect: AuthorityEffect,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConjunctionDecision<Q, A> {
    Admitted(ConjunctionWitness<Q, A>),
    RefusedReportResidue(MinResidueWitness<Q, A>),
    RefusedParityDualMask(ParityDualMaskWitness),
}

pub fn evaluate_conjunction<Q: Clone + Eq, A: Clone + Eq>(
    reports: &[Q],
    readouts: &[A],
    parity: &F2ParitySystem,
) -> Result<ConjunctionDecision<Q, A>, Refused> {
    let factor = match decide_table(reports, readouts)? {
        TableDecision::Factor(w) => w,
        TableDecision::MinResidue(r) => return Ok(ConjunctionDecision::RefusedReportResidue(r)),
    };
    let sol = match parity.solve_or_dual_mask()? {
        ParityDecision::Solution(s) => s,
        ParityDecision::DualMask(d) => return Ok(ConjunctionDecision::RefusedParityDualMask(d)),
    };
    Ok(ConjunctionDecision::Admitted(ConjunctionWitness {
        factor,
        parity: sol,
        authority_effect: AuthorityEffect::None,
    }))
}

// ============================================================================
// 3. Pinned Cross-Repository Test 4 Provenance Receipt (`anomalon#1715`)
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CrossRepoTest4Provenance {
    pub anomalon_pr_url: &'static str,
    pub anomalon_commit_sha: &'static str,
    pub pinned_derivation_dag_sha256: &'static str,
    pub frozen_benchmark_manifest_sha256: &'static str,
    pub total_cases: usize,
    pub true_positives: usize,
    pub true_negatives: usize,
    pub false_positives: usize,
    pub false_negatives: usize,
    pub rust_tests_passed: usize,
    pub python_tests_passed: usize,
    pub anomalon_pr_is_draft: bool,
    pub authority_effect: AuthorityEffect,
}

pub fn is_lowercase_hex_of_len(s: &str, expected_len: usize) -> bool {
    s.len() == expected_len
        && s.bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

pub fn is_nonzero_lowercase_hex_of_len(s: &str, expected_len: usize) -> bool {
    is_lowercase_hex_of_len(s, expected_len) && s.bytes().any(|b| b != b'0')
}

pub const fn pinned_test4_provenance() -> CrossRepoTest4Provenance {
    CrossRepoTest4Provenance {
        anomalon_pr_url: ANOMALON_DRAFT_PR_URL,
        anomalon_commit_sha: ANOMALON_COMMIT_SHA,
        pinned_derivation_dag_sha256: PINNED_DERIVATION_DAG_SHA256,
        frozen_benchmark_manifest_sha256: FROZEN_BENCHMARK_MANIFEST_SHA256,
        total_cases: 60,
        true_positives: 21,
        true_negatives: 39,
        false_positives: 0,
        false_negatives: 0,
        rust_tests_passed: PINNED_MIN_RUST_TESTS,
        python_tests_passed: PINNED_MIN_PYTHON_TESTS,
        anomalon_pr_is_draft: false,
        authority_effect: AuthorityEffect::None,
    }
}

/// Structural format validation for any `CrossRepoTest4Provenance` metadata record:
/// checks PR URL format, non-zero lowercase hex SHA lengths, confusion-matrix sum &
/// zero error counts, positive Rust/Python test counts, and `AuthorityEffect::None`.
pub fn validate_provenance_metadata(p: &CrossRepoTest4Provenance) -> Result<(), Refused> {
    let Some(pr_num) = p
        .anomalon_pr_url
        .strip_prefix("https://github.com/dbccpage/anomalon/pull/")
    else {
        return Err(Refused::InvalidModel {
            reason: "invalid_anomalon_pr_url",
        });
    };
    if pr_num.is_empty() || !pr_num.bytes().all(|b| b.is_ascii_digit()) {
        return Err(Refused::InvalidModel {
            reason: "invalid_anomalon_pr_url",
        });
    }
    if !is_nonzero_lowercase_hex_of_len(p.anomalon_commit_sha, 40) {
        return Err(Refused::InvalidModel {
            reason: "invalid_anomalon_commit_sha",
        });
    }
    if !is_nonzero_lowercase_hex_of_len(p.pinned_derivation_dag_sha256, 64) {
        return Err(Refused::InvalidModel {
            reason: "invalid_pinned_dag_sha256",
        });
    }
    if !is_nonzero_lowercase_hex_of_len(p.frozen_benchmark_manifest_sha256, 64) {
        return Err(Refused::InvalidModel {
            reason: "invalid_benchmark_manifest_sha256",
        });
    }
    let scored = ck_add_usize(
        ck_add_usize(p.true_positives, p.true_negatives, "prov_tp_tn")?,
        ck_add_usize(p.false_positives, p.false_negatives, "prov_fp_fn")?,
        "prov_total",
    )?;
    if scored != p.total_cases || p.total_cases < 48 {
        return Err(Refused::InvalidModel {
            reason: "invalid_confusion_matrix_total",
        });
    }
    if p.false_positives != 0 || p.false_negatives != 0 {
        return Err(Refused::InvalidModel {
            reason: "nonzero_fp_or_fn",
        });
    }
    if p.rust_tests_passed == 0 || p.python_tests_passed == 0 {
        return Err(Refused::InvalidModel {
            reason: "zero_test_count",
        });
    }
    if p.authority_effect != AuthorityEffect::None {
        return Err(Refused::InvalidModel {
            reason: "invalid_authority_effect",
        });
    }
    Ok(())
}

/// Pinned metadata comparison: enforces [`validate_provenance_metadata`] AND exact
/// agreement with the pinned `anomalon#1715` PR URL, commit SHA, pinned DAG/manifest digests,
/// exact `60 / 21 / 39 / 0 / 0` held-out confusion matrix, pinned Rust/Python test floors,
/// and the recorded non-draft PR flag. This does not read artifacts, execute the
/// foreign tests, authenticate the supplied counts, or query current PR status.
/// In particular, `verify_provenance_receipt(&pinned_test4_provenance())` checks
/// agreement between local constants; it is not independent runtime evidence.
pub fn verify_provenance_receipt(p: &CrossRepoTest4Provenance) -> Result<(), Refused> {
    validate_provenance_metadata(p)?;
    if p.anomalon_pr_url != ANOMALON_DRAFT_PR_URL {
        return Err(Refused::InvalidModel {
            reason: "anomalon_pr_url_mismatch",
        });
    }
    if p.anomalon_commit_sha != ANOMALON_COMMIT_SHA {
        return Err(Refused::InvalidModel {
            reason: "anomalon_commit_sha_mismatch",
        });
    }
    if p.pinned_derivation_dag_sha256 != PINNED_DERIVATION_DAG_SHA256 {
        return Err(Refused::InvalidModel {
            reason: "pinned_dag_sha256_mismatch",
        });
    }
    if p.frozen_benchmark_manifest_sha256 != FROZEN_BENCHMARK_MANIFEST_SHA256 {
        return Err(Refused::InvalidModel {
            reason: "benchmark_manifest_sha256_mismatch",
        });
    }
    if p.total_cases != 60
        || p.true_positives != 21
        || p.true_negatives != 39
        || p.false_positives != 0
        || p.false_negatives != 0
    {
        return Err(Refused::InvalidModel {
            reason: "pinned_confusion_matrix_mismatch",
        });
    }
    if p.rust_tests_passed < PINNED_MIN_RUST_TESTS
        || p.python_tests_passed < PINNED_MIN_PYTHON_TESTS
    {
        return Err(Refused::InvalidModel {
            reason: "test_count_below_pinned_floor",
        });
    }
    if p.anomalon_pr_is_draft {
        return Err(Refused::InvalidModel {
            reason: "anomalon_pr_still_draft",
        });
    }
    Ok(())
}
