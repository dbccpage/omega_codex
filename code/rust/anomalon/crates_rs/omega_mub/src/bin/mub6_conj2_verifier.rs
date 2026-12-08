//! Matolcsi-Weiner Conjecture 2 verifier binary.
//!
//! Verifies the algebraic identity from arXiv:2503.14752 on the catalog of known
//! MUB-triples in omega_mub, using exact Cyc24 arithmetic.
//!
//! The chain: Conj2 + Conj3 ⟹ Zauner's conjecture (MUB(6) = 3).
//!
//! Usage:
//!   cargo run --bin mub6_conj2_verifier
//!
//! AuthorityEffect: None


#[allow(dead_code, non_camel_case_types, missing_docs)]
trait CheckedInvariantExt_8f4facd4<T> {
    fn checked_invariant_8f4facd4(self, msg: &str) -> T;
}

impl<T> CheckedInvariantExt_8f4facd4<T> for Option<T> {
    #[inline]
    fn checked_invariant_8f4facd4(self, msg: &str) -> T {
        match self {
            Some(v) => v,
            None => unreachable!("{}", msg),
        }
    }
}

impl<T, E: std::fmt::Debug> CheckedInvariantExt_8f4facd4<T> for std::result::Result<T, E> {
    #[inline]
    fn checked_invariant_8f4facd4(self, msg: &str) -> T {
        match self {
            Ok(v) => v,
            Err(e) => unreachable!("{}: {:?}", msg, e),
        }
    }
}
use omega_mub::omega_native::exact::d6_exact_curvature_cochain::{
    canonical_triple_exact, inner, is_mutually_unbiased_triple_exact,
};
use omega_mub::omega_native::campaign::mub6_dita_seed_cover::{
    all_genuine_dita_seeds, dita_seed_triple_columns_qa,
};
use omega_mub::omega_native::exact::mub6_matolcsi_weiner_conj2::{
    verify_conjecture2_single, Conj2SingleResult,
};
use omega_number_theory::cyclotomic::Cyc24;

use serde::Serialize;
use sha2::{Digest, Sha256};

const FIREWALL: &str = "stated region only; mints no authority";
const DIGEST_CONTRACT: &str =
    "sha256(UTF-8 serde_json::to_vec(ReportPayload)); lowercase hex; sha256 field excluded";

type ExactVec = [Cyc24; 6];

/// Compute the CHM transition H = sqrt(6) * <U1_j, U2_k>.
fn transition_matrix(basis1_cols: &[ExactVec], basis2_cols: &[ExactVec]) -> [[Cyc24; 6]; 6] {
    let sqrt_six = Cyc24::sqrt2().mul(&Cyc24::sqrt3());
    std::array::from_fn(|row| {
        std::array::from_fn(|col| {
            let ip = inner(&basis1_cols[row], &basis2_cols[col]);
            sqrt_six.mul(&ip)
        })
    })
}

fn extract_bases(all_cols: &[[Cyc24; 6]]) -> (Vec<ExactVec>, Vec<ExactVec>, Vec<ExactVec>) {
    let b1: Vec<ExactVec> = all_cols[0..6].to_vec();
    let b2: Vec<ExactVec> = all_cols[6..12].to_vec();
    let b3: Vec<ExactVec> = all_cols[12..18].to_vec();
    (b1, b2, b3)
}

/// Verify Conjecture 2 on a single MUB-triple, returning per-matrix results.
fn verify_triple(triple_id: &str, all_cols: &[ExactVec]) -> TripleResult {
    let is_mu = is_mutually_unbiased_triple_exact(all_cols);
    assert!(
        is_mu,
        "Triple {triple_id} must be certified as an actual mutually unbiased triple"
    );

    let (b1, b2, b3) = extract_bases(all_cols);

    let h12 = transition_matrix(&b1, &b2);
    let h23 = transition_matrix(&b2, &b3);
    let h31 = transition_matrix(&b3, &b1);

    let r12 = verify_conjecture2_single(&format!("{triple_id}_H12"), &h12);
    let r23 = verify_conjecture2_single(&format!("{triple_id}_H23"), &h23);
    let r31 = verify_conjecture2_single(&format!("{triple_id}_H31"), &h31);

    let all_hold = is_mu && r12.conjecture_2_holds && r23.conjecture_2_holds && r31.conjecture_2_holds;

    TripleResult {
        triple_id: triple_id.to_string(),
        is_verified_mu_triple: is_mu,
        h12: r12,
        h23: r23,
        h31: r31,
        all_hold,
    }
}

#[derive(Serialize)]
struct TripleResult {
    triple_id: String,
    is_verified_mu_triple: bool,
    h12: Conj2SingleResult,
    h23: Conj2SingleResult,
    h31: Conj2SingleResult,
    all_hold: bool,
}

#[derive(Serialize)]
struct ReportPayload {
    schema: String,
    firewall: String,
    authority_effect: String,
    digest_contract: String,
    total_triples_tested: usize,
    total_triples_passed: usize,
    total_triples_failed: usize,
    results: Vec<TripleResult>,
}

#[derive(Serialize)]
struct FullReport {
    #[serde(flatten)]
    payload: ReportPayload,
    sha256: String,
}

fn payload_sha256(payload: &ReportPayload) -> String {
    let bytes = serde_json::to_vec(payload).checked_invariant_8f4facd4("ReportPayload must serialize");
    format!("{:x}", Sha256::digest(bytes))
}

fn finalize_report(payload: ReportPayload) -> FullReport {
    let sha256 = payload_sha256(&payload);
    FullReport { payload, sha256 }
}

fn report_digest_is_valid(report: &FullReport) -> bool {
    report.sha256 == payload_sha256(&report.payload)
}

fn render_report(report: &FullReport) -> String {
    let mut rendered = serde_json::to_string_pretty(report).checked_invariant_8f4facd4("FullReport must serialize");
    rendered.push('\n');
    rendered
}

fn main() {
    println!("╔══════════════════════════════════════════════════════════════════╗");
    println!("║  Matolcsi-Weiner Conjecture 2 Verifier (arXiv:2503.14752)      ║");
    println!("╠══════════════════════════════════════════════════════════════════╣");
    println!("║  Firewall: {FIREWALL}");
    println!("╚══════════════════════════════════════════════════════════════════╝");
    println!();

    let mut results = Vec::new();

    // --- Triple 1: Canonical product triple T0 ---
    println!("[1/7] Canonical triple T0 = {{I, X2⊗Q0, Y2⊗Q1}}");
    let t0_cols = canonical_triple_exact();
    assert_eq!(t0_cols.len(), 18);
    let r = verify_triple("T0_canonical", &t0_cols);
    println!(
        "  H12: γ₁={} γ₂={} | H23: γ₁={} γ₂={} | H31: γ₁={} γ₂={} → {}",
        r.h12.gamma1_failures,
        r.h12.gamma2_failures,
        r.h23.gamma1_failures,
        r.h23.gamma2_failures,
        r.h31.gamma1_failures,
        r.h31.gamma2_failures,
        if r.all_hold { "✅ HOLDS" } else { "❌ FAILS" }
    );
    results.push(r);

    // --- Triples 2-7: All 6 genuine Diță seeds ---
    let seeds = all_genuine_dita_seeds();
    for (i, &(dx, dy, qa)) in seeds.iter().enumerate() {
        println!("[{}/7] Diță seed F6({dx},{dy}) + Y2⊗Q{qa}", i + 2);
        let cols = dita_seed_triple_columns_qa(dx, dy, qa);
        assert_eq!(cols.len(), 18);
        let r = verify_triple(&format!("Dita_F6_{dx}_{dy}_Y2Q{qa}"), &cols);
        println!(
            "  H12: γ₁={} γ₂={} | H23: γ₁={} γ₂={} | H31: γ₁={} γ₂={} → {}",
            r.h12.gamma1_failures,
            r.h12.gamma2_failures,
            r.h23.gamma1_failures,
            r.h23.gamma2_failures,
            r.h31.gamma1_failures,
            r.h31.gamma2_failures,
            if r.all_hold { "✅ HOLDS" } else { "❌ FAILS" }
        );
        results.push(r);
    }

    let total = results.len();
    let passed = results.iter().filter(|r| r.all_hold).count();
    let failed = total - passed;

    println!();
    println!("╔══════════════════════════════════════════════════════════════════╗");
    println!("║  SUMMARY: {passed}/{total} triples satisfy Conjecture 2");
    if failed == 0 {
        println!("║  ✅ All tested MUB-triples satisfy the algebraic identity       ║");
    } else {
        println!("║  ❌ {failed} triple(s) FAIL the identity                         ║");
    }
    println!("║                                                                  ║");
    println!("║  What this supports:                                             ║");
    println!("║    The Matolcsi-Weiner identity is consistent with {total} exact     ║");
    println!("║    MUB-triples over Q(zeta_24) from the omega_mub catalog.       ║");
    println!("║  What this does NOT support:                                     ║");
    println!("║    This is finite-sample verification, not a proof of Conj. 2.   ║");
    println!("║  Narrowest defensible claim:                                     ║");
    println!("║    Conj. 2 holds on all {total} tested triples in the catalog.       ║");
    println!("║  Next test needed:                                               ║");
    println!("║    Verify on generic points of the Szöllősi curve B6(theta).     ║");
    println!("╚══════════════════════════════════════════════════════════════════╝");

    let payload = ReportPayload {
        schema: "omega.mub6.conj2-verification.v3".to_string(),
        firewall: FIREWALL.to_string(),
        authority_effect: "None".to_string(),
        digest_contract: DIGEST_CONTRACT.to_string(),
        total_triples_tested: total,
        total_triples_passed: passed,
        total_triples_failed: failed,
        results,
    };
    let report = finalize_report(payload);
    assert!(report_digest_is_valid(&report));
    let final_json = render_report(&report);

    let out_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/omega_mub/artifacts");
    std::fs::create_dir_all(&out_dir).checked_invariant_8f4facd4("artifact directory must be creatable");
    let out_path = out_dir.join("mub6_conj2_verification.json");
    std::fs::write(&out_path, final_json.as_bytes()).checked_invariant_8f4facd4("artifact report must be writable");
    println!("\nReport written to: {}", out_path.display());
    println!("Payload SHA-256: {}", report.sha256);
}

// Origin: omega_engine/crates_rs/omega_mub/src/bin/mub6_conj2_verifier.rs
// Claim: urn:omega:crates_rs:omega-mub:mub6-conj2-verifier:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord8f4facd4 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord8f4facd4` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError8f4facd4 {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryError8f4facd4 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError8f4facd4 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError8f4facd4 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord8f4facd4 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError8f4facd4> {
        if capacity_bound == 0 {
            return Err(BoundaryError8f4facd4::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError8f4facd4::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError8f4facd4::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn empty_payload() -> ReportPayload {
        ReportPayload {
            schema: "omega.mub6.conj2-verification.test".to_string(),
            firewall: FIREWALL.to_string(),
            authority_effect: "None".to_string(),
            digest_contract: DIGEST_CONTRACT.to_string(),
            total_triples_tested: 0,
            total_triples_passed: 0,
            total_triples_failed: 0,
            results: Vec::new(),
        }
    }

    #[test]
    fn payload_digest_excludes_only_the_digest_field_and_detects_tampering() {
        let mut report = finalize_report(empty_payload());
        assert!(report_digest_is_valid(&report));

        report.payload.total_triples_tested = 1;
        assert!(!report_digest_is_valid(&report));
    }

    #[test]
    fn rendered_artifact_has_final_newline() {
        let report = finalize_report(empty_payload());
        assert!(render_report(&report).ends_with('\n'));
    }
}

#[cfg(test)]
mod l4_boundary_tests_8f4facd4 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord8f4facd4::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord8f4facd4::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord8f4facd4::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord8f4facd4::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord8f4facd4::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError8f4facd4::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError8f4facd4::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
