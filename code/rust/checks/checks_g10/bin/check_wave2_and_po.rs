//! Roll-up check for Wave 2 (WDP) and Milestone 4 (ProjectionObstruction / GaugeSelection).
//!
//! What it runs:
//! 1. `wdp::evaluate_all_canonical_chapters` and requires 22 accepted chapters,
//!    plus one `classify_thickened_affine` case.
//! 2. On the triangle complex: boundary nilpotence, the dual-witness solve and
//!    verify for the all-ones 1-cochain, and one `gauge_selection::l1_norm` value.
//! 3. `po::receipts::verify_lean_receipt_file` on the 28 ProjectionObstruction
//!    receipts listed below (source hashes and receipt structure; the compiled
//!    `.olean` is not required).
//! 4. The two derivation-paper audits, `audit_wdp_derivation_papers` and
//!    `audit_po_derivation_papers`, as separate programs, requiring exit 0.
//!
//! Prints one JSON summary line and exits 0; on any failure prints the reason
//! to stderr and exits 1. `derivation_papers_audited` is the sum of the paper
//! counts the two audits report on their first "Auditing N ..." line.
//!
//! AuthorityEffect: None; not PROVED; a finite rational and integer check suite.

use checks_g10::pyjson::J;
use codex_check_common::{repo_path, repo_root};
use num_bigint::BigInt;
use num_rational::BigRational;
use omega_codex_kernels::{gauge_selection, po, wdp};
use std::path::PathBuf;
use std::process::{Command, Stdio};

/// The `ProjectionObstruction.*` entries of the receipt table of
/// `check_primitive_difference` (module, receipt path), in that table's order.
const PO_RECEIPTS: [(&str, &str); 28] = [
    ("ProjectionObstruction.CAQD.Core", "dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_caqd_core_verification.json"),
    ("ProjectionObstruction.CAQD.Duhamel", "dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_caqd_duhamel_verification.json"),
    ("ProjectionObstruction.Curvature.CurvedDerivation", "dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_curvature_curved_derivation_verification.json"),
    ("ProjectionObstruction.DualWitness.WeakDuality", "dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_dual_witness_weak_duality_verification.json"),
    ("ProjectionObstruction.DualWitness.ZeroGap", "dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_dual_witness_zero_gap_verification.json"),
    ("ProjectionObstruction.Factorization.AuthorizationBoundary", "dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_factorization_authorization_boundary_verification.json"),
    ("ProjectionObstruction.Factorization.ProjectionFactor", "dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_factorization_projection_factor_verification.json"),
    ("ProjectionObstruction.Factorization.ShortTimeJets", "dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_factorization_short_time_jets_verification.json"),
    ("ProjectionObstruction.GaugeRigidity.CycleQuotient", "dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_gauge_rigidity_cycle_quotient_verification.json"),
    ("ProjectionObstruction.GaugeRigidity.DiscreteCoordinateL1", "dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_gauge_rigidity_discrete_coordinate_l1_verification.json"),
    ("ProjectionObstruction.HigherCell.Theorem41Idempotence", "dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_higher_cell_theorem41_idempotence_verification.json"),
    ("ProjectionObstruction.OperatorNorm.SchattenOrthogonal", "dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_operator_norm_schatten_orthogonal_verification.json"),
    ("ProjectionObstruction.Presheaf.PrimeTriadRouter", "dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_presheaf_prime_triad_router_verification.json"),
    ("ProjectionObstruction.Presheaf.SheafContextuality", "dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_presheaf_sheaf_contextuality_verification.json"),
    ("ProjectionObstruction.Presheaf.StrictCompletion", "dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_presheaf_strict_completion_verification.json"),
    ("ProjectionObstruction.CAQD.ErrorBound", "dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_caqd_error_bound_verification.json"),
    ("ProjectionObstruction.CAQD.LocalDecomposition", "dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_caqd_local_decomposition_verification.json"),
    ("ProjectionObstruction.CAQD.ShortTimeRate", "dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_caqd_short_time_rate_verification.json"),
    ("ProjectionObstruction.Curvature.ReggeBianchi", "dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_curvature_regge_bianchi_verification.json"),
    ("ProjectionObstruction.Curvature.SU2Curvature", "dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_curvature_su2_curvature_verification.json"),
    ("ProjectionObstruction.Factorization.EvalAuthFactor", "dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_factorization_eval_auth_factor_verification.json"),
    ("ProjectionObstruction.HigherCell.Theorem42Isolation", "dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_higher_cell_theorem42_isolation_verification.replay-2026-11-24.json"),
    ("ProjectionObstruction.DualWitness.GeneralCertificate", "dag/derivations/integration/evidence/lean_receipts/po_dual_witness_general_certificate_verification.json"),
    ("ProjectionObstruction.Curvature.CurvatureCochain", "dag/derivations/integration/evidence/lean_receipts/po_curvature_curvature_cochain_verification.json"),
    ("ProjectionObstruction.DualWitness.CertificateCountermodels", "dag/derivations/integration/evidence/lean_receipts/po_dual_witness_certificate_countermodels_verification.json"),
    ("ProjectionObstruction.Curvature.GroupPlaquetteHolonomy", "dag/derivations/integration/evidence/lean_receipts/po_curvature_group_plaquette_holonomy_verification.json"),
    ("ProjectionObstruction.DualWitness.LinearCertificates", "dag/derivations/integration/evidence/lean_receipts/po_dual_witness_linear_certificates_verification.json"),
    ("ProjectionObstruction.DualWitness.CombinatorialCertificates", "dag/derivations/integration/evidence/lean_receipts/po_dual_witness_combinatorial_certificates_verification.json"),
];

/// The audits run as separate programs: (binary name, crate that builds it).
const AUDITS: [(&str, &str); 2] =
    [("audit_wdp_derivation_papers", "checks_g05"), ("audit_po_derivation_papers", "checks_g08")];

fn q(n: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

fn run_wave2_checks() -> Result<usize, String> {
    let outcomes = wdp::canonical_chapters::evaluate_all_canonical_chapters()
        .map_err(|e| format!("evaluate_all_canonical_chapters did not return Accepted: {e:?}"))?;
    if outcomes.len() != 22 {
        return Err(format!("Expected 22 canonical chapters, got {}", outcomes.len()));
    }
    let verdict = wdp::discrete_gauge_and_topology::classify_thickened_affine(&q(0), &q(10), &q(2), &q(1));
    if verdict != Ok(wdp::discrete_gauge_and_topology::ThickenedVerdict::Decide0) {
        return Err(format!("Unexpected classify_thickened_affine result: {verdict:?}"));
    }
    Ok(outcomes.len())
}

fn run_po_and_gs_checks() -> Result<usize, String> {
    let sc = po::simplicial::SimplicialComplex::triangle();
    if !sc.check_nilpotence(2) {
        return Err("SimplicialComplex boundary nilpotency check failed".to_string());
    }

    // The triangle 1-cochain with non-zero circulation.
    let edges = sc.simplices_of_dim(1);
    if edges.len() != 3 {
        return Err(format!("Expected 3 edges on 2-simplex, got {}", edges.len()));
    }
    let d0 = sc.coboundary_matrix(0);
    let target = vec![q(1), q(1), q(1)];
    let cert = po::dual_certifier::solve_projection_obstruction(&d0, &target, None)
        .map_err(|e| format!("solve_projection_obstruction failed: {e:?}"))?;
    po::dual_certifier::verify_dual_witness_certificate(&cert, &d0, &target)
        .map_err(|e| format!("verify_dual_witness_certificate failed: {e:?}"))?;

    let l1 = gauge_selection::gs000_coord_additivity::l1_norm(&[q(1), q(-2), q(3)]);
    if l1 != q(6) {
        return Err(format!("gauge_selection.l1_norm failed: {l1}"));
    }

    let root = repo_root();
    for (_module, rel) in PO_RECEIPTS {
        po::receipts::verify_lean_receipt_file(&repo_path(rel), &root, false)
            .map_err(|e| format!("PO receipt verification failed for {rel}: {e:?}"))?;
    }
    Ok(PO_RECEIPTS.len())
}

/// The audit program next to this one if it has been built there, otherwise
/// `cargo run` of it from its crate, built under `code/rust/target/<crate>`.
fn audit_command(name: &str, krate: &str) -> Command {
    let sibling: Option<PathBuf> = std::env::current_exe()
        .ok()
        .and_then(|exe| exe.parent().map(|dir| dir.join(format!("{name}{}", std::env::consts::EXE_SUFFIX))))
        .filter(|path| path.is_file());
    match sibling {
        Some(path) => Command::new(path),
        None => {
            let mut command = Command::new(std::env::var("CARGO").unwrap_or_else(|_| "cargo".to_string()));
            command.args(["run", "--offline", "--quiet", "--bin", name, "--manifest-path"]);
            command.arg(repo_path(&format!("code/rust/src/checks/{krate}/Cargo.toml")));
            command.env("CARGO_TARGET_DIR", repo_path(&format!("code/rust/target/{krate}")));
            command
        }
    }
}

/// Runs one audit with its output captured; returns the paper count from its
/// first "Auditing N ..." line.
fn run_audit(name: &str, krate: &str) -> Result<i64, String> {
    let output = audit_command(name, krate)
        .stdin(Stdio::null())
        .stderr(Stdio::inherit())
        .output()
        .map_err(|e| format!("could not run {name}: {e}"))?;
    if !output.status.success() {
        return Err(format!("Derivation paper audit {name} failed: {}", output.status));
    }
    let stdout = String::from_utf8_lossy(&output.stdout);
    stdout
        .lines()
        .find_map(|line| line.strip_prefix("Auditing ")?.split_whitespace().next()?.parse::<i64>().ok())
        .ok_or_else(|| format!("{name} passed but did not report how many papers it audited"))
}

fn run() -> Result<J, String> {
    let chapters_checked = run_wave2_checks()?;
    let po_receipts_checked = run_po_and_gs_checks()?;
    let mut papers = 0;
    for (name, krate) in AUDITS {
        papers += run_audit(name, krate)?;
    }
    Ok(J::obj(vec![
        ("verified", J::Bool(true)),
        ("wave2_canonical_chapters_checked", J::Int(chapters_checked as i64)),
        ("po_lean_receipts_checked", J::Int(po_receipts_checked as i64)),
        ("derivation_papers_audited", J::Int(papers)),
        ("authority_effect", J::s("None")),
    ]))
}

fn main() {
    match run() {
        Ok(summary) => println!("{}", summary.dumps()),
        Err(message) => {
            eprintln!("RuntimeError: {message}");
            std::process::exit(1);
        }
    }
}
