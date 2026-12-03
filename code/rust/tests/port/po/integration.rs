//! Ports of tests/integration/test_gauge_selection_pipeline.py,
//! test_po_higher_cell_retraction_pipeline.py, test_po_primal_dual_gap_zero.py,
//! test_po_lean_receipt_replay.py and the po case of
//! tests/unit/test_receipt_verifier_evidence_boundary.py.
//!
//! Not ported: `test_strict_compiled_artifacts_after_lake_build`, which is
//! skipped unless OMEGA_REQUIRE_LEAN_ARTIFACTS=1 and reads its receipt list
//! from the Python script scripts/check_primitive_difference.py.

use std::fs;
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime};

use num_traits::Zero;

use omega_codex_kernels::gauge_selection::gs000_coord_additivity::{check_coord_additivity_axioms, l1_norm};
use omega_codex_kernels::gauge_selection::gs002_so_k::so_k_cycle_obstruction_norm;
use omega_codex_kernels::gauge_selection::gs003_observer_geometries::{
    helstrom_trace_distance_qubit, triangle_separation_benchmark,
};
use omega_codex_kernels::po::core_types::{q, qr, qv, RationalMatrix};
use omega_codex_kernels::po::dual_certifier::{solve_projection_obstruction, verify_dual_witness_certificate};
use omega_codex_kernels::po::higher_cell::HigherCellOperatorSpace;
use omega_codex_kernels::po::receipts::{compiled_artifact_failures, olean_path, sha256_hex, verify_lean_receipt_file};
use omega_codex_kernels::po::simplicial::SimplicialComplex;

use super::unit::repo_root;

#[test]
fn gauge_selection_pipeline() {
    assert!(check_coord_additivity_axioms(l1_norm, 4).unwrap().all());
    let edges = vec![qv(&[1, 2]), qv(&[2, -1]), qv(&[-1, 1])];
    assert_eq!(so_k_cycle_obstruction_norm(&edges, &qv(&[2, 1, 2])).unwrap(), q(8));
    let (p1, p2) = triangle_separation_benchmark().unwrap();
    assert_eq!((p1, p2), (q(2), q(2)));
    assert_eq!(
        helstrom_trace_distance_qubit(&[qr(3, 4), qr(1, 4)], &[qr(1, 4), qr(3, 4)]).unwrap(),
        qr(1, 2)
    );
}

#[test]
fn higher_cell_retraction_pipeline() {
    let s = HigherCellOperatorSpace::new(3, vec![2, 3, 2], None).unwrap();
    assert_eq!((s.tangent_dim(), s.normal_dim(), s.total_dim()), (7, 16, 23));
    let p = s.tangent_projector();
    let qm = s.normal_projector();
    assert_eq!((p.rows, p.cols, qm.rows, qm.cols), (23, 23, 23, 23));
    assert_eq!(p.matmul(&p).unwrap(), p);
    assert_eq!(qm.matmul(&qm).unwrap(), qm);
    assert!(qm.matmul(&p).unwrap().is_zero());
    assert!(p.matmul(&qm).unwrap().is_zero());
    assert_eq!(p.add(&qm).unwrap(), RationalMatrix::identity(23));

    let site1 = qv(&[1, -2, 3]);
    assert!(s.is_1_local_annihilated(1, &site1).unwrap());
    let h1 = s.embed_1_local(1, &site1).unwrap();
    assert_eq!(s.project_tangent(&h1).unwrap(), h1);
    assert!(s.project_normal(&h1).unwrap().iter().all(Zero::is_zero));
    assert_eq!(s.partial_trace(1, &h1).unwrap(), site1);
    assert_eq!(s.partial_trace(0, &h1).unwrap(), qv(&[0, 0]));

    let pair01 = qv(&[0, 1, 0, -1, 2, 0]);
    assert!(s.is_2_local_detected(0, 1, &pair01).unwrap());
    let h2 = s.embed_2_local(0, 1, &pair01).unwrap();
    assert!(s.project_tangent(&h2).unwrap().iter().all(Zero::is_zero));
    assert_eq!(s.project_normal(&h2).unwrap(), h2);

    let mixed: Vec<_> = h1.iter().zip(&h2).map(|(a, b)| a + b).collect();
    assert_eq!(s.project_tangent(&mixed).unwrap(), h1);
    assert_eq!(s.project_normal(&mixed).unwrap(), h2);
}

fn assert_zero_gap(d: &RationalMatrix, h: &[num_rational::BigRational], w: Option<&[num_rational::BigRational]>) {
    let c = solve_projection_obstruction(d, h, w).unwrap();
    assert!(c.duality_gap.is_zero());
    assert!(c.is_zero_gap);
    verify_dual_witness_certificate(&c, d, h).unwrap();
}

#[test]
fn triangle_zero_duality_gap() {
    let d0 = SimplicialComplex::unfilled_triangle().coboundary_matrix(0);
    for h in [qv(&[1, 2, 3]), qv(&[5, -2, 4]), qv(&[0, 1, 0])] {
        assert_zero_gap(&d0, &h, None);
    }
}

#[test]
fn cycle_c4_zero_duality_gap() {
    let d0 = SimplicialComplex::cycle(4).unwrap().coboundary_matrix(0);
    assert_zero_gap(&d0, &qv(&[1, -1, 2, -2]), Some(&qv(&[2, 1, 3, 1])));
}

#[test]
fn tetrahedron_degree2_zero_duality_gap() {
    let d1 = SimplicialComplex::tetrahedron().coboundary_matrix(1);
    let h = vec![q(1); d1.rows];
    assert_zero_gap(&d1, &h, None);
}

// ------------------------------------------------------------ receipts ----

#[test]
fn existing_receipts_replay() {
    let root = repo_root();
    use omega_codex_kernels::po::receipts::{parse_json, Json};
    let registry = parse_json(&fs::read_to_string(root.join("dag/derivations/integration/verification/lean_receipt_modules.json")).unwrap()).unwrap();
    let Some(Json::Array(modules)) = registry.get("modules") else {
        panic!("Lean receipt registry must list modules");
    };
    let files: Vec<PathBuf> = modules
        .iter()
        .map(|module| root.join(module.get("receipt").and_then(Json::as_str).expect("registered receipt path")))
        .collect();
    assert!(!files.is_empty());
    let failures: Vec<String> = files
        .iter()
        .filter_map(|r| {
            verify_lean_receipt_file(r, &root, false)
                .err()
                .map(|e| format!("{}: {}", r.file_name().unwrap().to_string_lossy(), e.message))
        })
        .collect();
    assert!(failures.is_empty(), "{} receipts failed:\n{}", failures.len(), failures.join("\n"));
}

/// A fresh scratch directory under the system temp dir.
struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let nanos = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).unwrap().as_nanos();
        let p = std::env::temp_dir().join(format!("po_port_{tag}_{}_{nanos}", std::process::id()));
        fs::create_dir_all(&p).unwrap();
        TempDir(p)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn write(p: &Path, bytes: &[u8]) {
    fs::create_dir_all(p.parent().unwrap()).unwrap();
    fs::write(p, bytes).unwrap();
}

fn set_mtime(p: &Path, t: SystemTime) {
    fs::File::options().write(true).open(p).unwrap().set_modified(t).unwrap();
}

fn mtime(p: &Path) -> SystemTime {
    fs::metadata(p).unwrap().modified().unwrap()
}

fn receipt_json(source: &str, sha: &str, extra: &str) -> String {
    format!(
        r#"{{"verified": true, "source": "{source}", "source_sha256": "{sha}", "allowed_axioms": [], "dependencies": {{"demo": []}}{extra}}}"#
    )
}

#[test]
fn olean_metadata_check_fixture() {
    let tmp = TempDir::new("olean");
    let root = &tmp.0;
    let src_rel = "lean4/ProjectionObstruction/DualWitness/ZeroGap.lean";
    let body = b"theorem demo : True := True.intro\n";
    let src = root.join(src_rel);
    write(&src, body);
    let rec = root.join("docs").join("demo_verification.json");
    write(&rec, receipt_json(src_rel, &sha256_hex(body), "").as_bytes());

    let e = verify_lean_receipt_file(&rec, root, true).unwrap_err();
    assert!(e.message.contains("missing"), "{}", e.message);

    let olean = root.join(".lake/build/lib/lean/ProjectionObstruction/DualWitness/ZeroGap.olean");
    write(&olean, b"olean");
    let s = mtime(&src);
    set_mtime(&olean, s - Duration::from_secs(10));
    let e = verify_lean_receipt_file(&rec, root, true).unwrap_err();
    assert!(e.message.contains("stale"), "{}", e.message);

    set_mtime(&olean, s + Duration::from_secs(10));
    verify_lean_receipt_file(&rec, root, true).unwrap();
}

const LEAN_MOVES: &str = "dag/derivations/lean_receipt_relocations.json";

#[test]
fn relocated_receipt_keeps_the_original_hash_and_public_olean() {
    let checkout = repo_root();
    let tmp = TempDir::new("real_lean_move");
    let root = &tmp.0;
    let original = "lean4/Computation/BinaryCoding.lean";
    let target = "fm/lean/Math/Computation/BinaryCoding.lean";
    let receipt = "dag/derivations/29_computation/evidence/lean_receipts/computation_binary_coding_verification.json";
    let body = fs::read(checkout.join(target)).unwrap();
    let rec = root.join(receipt);
    write(&rec, &fs::read(checkout.join(receipt)).unwrap());
    write(&root.join(LEAN_MOVES), &fs::read(checkout.join(LEAN_MOVES)).unwrap());
    write(&root.join(target), &body);

    let verified = verify_lean_receipt_file(&rec, root, false).unwrap();
    assert_eq!(verified.get("source").and_then(|s| s.as_str()), Some(original));
    write(&root.join(".lake/build/lib/lean/fm/lean/Math/Computation/BinaryCoding.olean"), b"wrong module");
    let missing_olean = verify_lean_receipt_file(&rec, root, true).unwrap_err();
    assert_eq!(missing_olean.code.as_str(), "CERTIFICATE_MISMATCH");
    assert!(missing_olean.message.contains("missing"));
    let olean = root.join(".lake/build/lib/lean/Computation/BinaryCoding.olean");
    write(&olean, b"public module");
    let source_time = mtime(&root.join(target));
    set_mtime(&olean, source_time - Duration::from_secs(10));
    assert!(verify_lean_receipt_file(&rec, root, true).unwrap_err().message.contains("stale"));
    set_mtime(&olean, source_time + Duration::from_secs(10));
    verify_lean_receipt_file(&rec, root, true).unwrap();

    write(&root.join(original), b"changed original");
    assert_eq!(verify_lean_receipt_file(&rec, root, false).unwrap_err().code.as_str(), "CERTIFICATE_MISMATCH");
    write(&root.join(original), &body);
    write(&root.join(target), b"changed replacement");
    verify_lean_receipt_file(&rec, root, false).unwrap();
    fs::remove_file(root.join(original)).unwrap();
    assert_eq!(verify_lean_receipt_file(&rec, root, false).unwrap_err().code.as_str(), "CERTIFICATE_MISMATCH");
    fs::remove_file(root.join(target)).unwrap();
    assert_eq!(verify_lean_receipt_file(&rec, root, false).unwrap_err().code.as_str(), "INVALID_INPUT");
}

#[test]
fn relocated_receipt_accepts_the_registered_caqd_math_path() {
    let checkout = repo_root();
    let tmp = TempDir::new("caqd_math_move");
    let root = &tmp.0;
    let recorded = "fm/lean/math/projection_obstruction/caqd/Core.lean";
    let current = "fm/lean/Math/ProjectionObstruction/CAQD/Core.lean";
    let body = fs::read(checkout.join(current)).unwrap();
    write(&root.join(current), &body);
    write(&root.join(LEAN_MOVES), &fs::read(checkout.join(LEAN_MOVES)).unwrap());
    let receipt = root.join("receipt.json");
    write(&receipt, receipt_json(recorded, &sha256_hex(&body), "").as_bytes());
    verify_lean_receipt_file(&receipt, root, false).unwrap();

    // A physical source directory is not part of the public module name.
    let retired_olean = root.join(".lake/build/lib/lean").join(Path::new(recorded).with_extension("olean"));
    write(&retired_olean, b"retired layout");
    let olean = root.join(".lake/build/lib/lean/ProjectionObstruction/CAQD/Core.olean");
    let source_time = mtime(&root.join(current));
    set_mtime(&retired_olean, source_time + Duration::from_secs(10));
    assert!(verify_lean_receipt_file(&receipt, root, true).unwrap_err().message.contains("missing"));
    write(&olean, b"public module");
    set_mtime(&olean, source_time - Duration::from_secs(10));
    assert!(verify_lean_receipt_file(&receipt, root, true).unwrap_err().message.contains("stale"));
    set_mtime(&olean, source_time + Duration::from_secs(10));
    verify_lean_receipt_file(&receipt, root, true).unwrap();

    write(&receipt, receipt_json(current, &sha256_hex(&body), "").as_bytes());
    verify_lean_receipt_file(&receipt, root, true).unwrap();
}

#[test]
fn canonical_caqd_sources_verify_the_historical_receipts() {
    let root = repo_root();
    let require_olean = std::env::var("OMEGA_REQUIRE_LEAN_ARTIFACTS").as_deref() == Ok("1");
    let audit = "ProjectionObstruction/CAQD/AxiomAudit.lean";
    assert!(!root.join("lean4").join(audit).exists(), "duplicate CAQD audit fixture");
    assert!(root.join("fm/lean/Math").join(audit).is_file());
    if require_olean {
        assert!(olean_path(&root, audit).0.is_file(), "missing compiled CAQD audit fixture");
    }
    let receipts = root.join("dag/derivations/03_finite_obstruction/evidence/lean_receipts");
    for (module, receipt_name) in [
        ("Core", "core"),
        ("Duhamel", "duhamel"),
        ("LocalDecomposition", "local_decomposition"),
        ("ErrorBound", "error_bound"),
        ("ShortTimeRate", "short_time_rate"),
    ] {
        let relative = format!("ProjectionObstruction/CAQD/{module}.lean");
        assert!(!root.join("lean4").join(&relative).exists(), "{module} has two source owners");
        assert!(root.join("fm/lean/Math").join(&relative).is_file(), "{module} has no source owner");
        let receipt = receipts.join(format!("po_caqd_{receipt_name}_verification.json"));
        verify_lean_receipt_file(&receipt, &root, require_olean)
            .unwrap_or_else(|error| panic!("{module}: {error:?}"));
    }
}

#[test]
fn receipt_relocation_requires_a_registered_repository_lean_source() {
    let tmp = TempDir::new("lean_move_scope");
    let root = &tmp.0;
    let body = b"theorem demo : True := True.intro\n";
    let old = "lean4/Original.lean";
    let target = "fm/lean/Math/Original.lean";
    let rec = root.join("receipt.json");
    write(&rec, receipt_json(old, &sha256_hex(body), "").as_bytes());
    write(&root.join(target), body);
    let registry = root.join(LEAN_MOVES);
    write(&registry, br#"{"lean4/Different.lean":"fm/lean/Math/Original.lean"}"#);
    assert_eq!(verify_lean_receipt_file(&rec, root, false).unwrap_err().code.as_str(), "INVALID_INPUT");
    for destination in ["../escape.lean", r"..\\escape.lean", "/outside.lean", "C:/outside.lean", "tmp/file.json"] {
        write(&registry, format!(r#"{{"{old}":"{destination}"}}"#).as_bytes());
        assert_eq!(verify_lean_receipt_file(&rec, root, false).unwrap_err().code.as_str(), "SCOPE_VIOLATION", "{destination}");
    }
    write(&registry, format!(r#"{{"{old}":"{target}"}}"#).as_bytes());
    write(&rec, receipt_json(r"lean4\\Original.lean", &sha256_hex(body), "").as_bytes());
    verify_lean_receipt_file(&rec, root, false).unwrap();
    for original in [r"lean4\\..\\outside.lean", "C:/outside.lean", "//server/share/source.lean"] {
        write(&rec, receipt_json(original, &sha256_hex(body), "").as_bytes());
        assert_eq!(verify_lean_receipt_file(&rec, root, false).unwrap_err().code.as_str(), "SCOPE_VIOLATION", "{original}");
    }
}

#[cfg(unix)]
#[test]
fn receipt_relocation_rejects_a_symlink_outside_the_repository() {
    let tmp = TempDir::new("lean_move_symlink");
    let outside = TempDir::new("outside_source");
    let body = b"theorem demo : True := True.intro\n";
    write(&outside.0.join("Original.lean"), body);
    let rec = tmp.0.join("receipt.json");
    write(&rec, receipt_json("lean4/Original.lean", &sha256_hex(body), "").as_bytes());
    write(&tmp.0.join(LEAN_MOVES), br#"{"lean4/Original.lean":"moved/Original.lean"}"#);
    std::os::unix::fs::symlink(&outside.0, tmp.0.join("moved")).unwrap();
    assert_eq!(verify_lean_receipt_file(&rec, &tmp.0, false).unwrap_err().code.as_str(), "SCOPE_VIOLATION");
}

fn fixture_receipt(root: &Path, module_rel: &str, body: &[u8]) -> (PathBuf, PathBuf) {
    let src = root.join("lean4").join(module_rel);
    write(&src, body);
    let rec = root
        .join("docs")
        .join(format!("{}_verification.json", module_rel.replace('/', "_").replace(".lean", "")));
    write(&rec, receipt_json(&format!("lean4/{module_rel}"), &sha256_hex(body), "").as_bytes());
    let olean = root.join(".lake/build/lib/lean").join(module_rel.replace(".lean", ".olean"));
    write(&olean, b"olean");
    set_mtime(&olean, mtime(&src) + Duration::from_secs(10));
    (rec, olean)
}

#[test]
fn strict_coverage_fails_on_deleted_artifact() {
    let tmp = TempDir::new("cov");
    let root = &tmp.0;
    let (r1, _) = fixture_receipt(root, "A/One.lean", b"theorem demo : True := True.intro\n");
    let (r2, olean2) = fixture_receipt(root, "B/Two.lean", b"theorem demo : True := trivial\n");
    let both = [r1.clone(), r2.clone()];
    assert!(compiled_artifact_failures(root, &both).is_empty());

    fs::remove_file(&olean2).unwrap();
    let f = compiled_artifact_failures(root, &both);
    let r2_name = r2.file_name().unwrap().to_string_lossy().into_owned();
    assert!(f.len() == 1 && f[0].contains("missing") && f[0].contains(&r2_name), "{f:?}");

    write(&olean2, b"olean");
    set_mtime(&olean2, mtime(&root.join("lean4/B/Two.lean")) - Duration::from_secs(10));
    let f = compiled_artifact_failures(root, &both);
    assert!(f.len() == 1 && f[0].contains("stale"), "{f:?}");

    assert!(!compiled_artifact_failures(root, &[]).is_empty());
}

#[test]
fn po_receipt_malformed_axioms_refused_not_raised() {
    let tmp = TempDir::new("axioms");
    let root = &tmp.0;
    let body = b"theorem a : True := trivial\n";
    let src_rel = "lean4/A.lean";
    write(&root.join(src_rel), body);
    let sha = sha256_hex(body);
    let cases = [
        (r#"[["propext"]]"#, r#"{"a": []}"#),
        (r#"["propext"]"#, r#"{"a": [["propext"]]}"#),
        (r#"["propext"]"#, r#"{"a": "propext"}"#),
        (r#"["propext"]"#, r#"["a"]"#),
    ];
    for (allowed, deps) in cases {
        let rec = root.join("r.json");
        let text = format!(
            r#"{{"verified": true, "source": "{src_rel}", "source_sha256": "{sha}", "allowed_axioms": {allowed}, "dependencies": {deps}}}"#
        );
        write(&rec, text.as_bytes());
        assert!(verify_lean_receipt_file(&rec, root, false).is_err(), "{allowed} {deps}");
    }
}

#[test]
fn receipt_refusals_forbidden_axioms_and_tampering() {
    let tmp = TempDir::new("forbid");
    let root = &tmp.0;
    let body = b"theorem a : True := trivial\n";
    let src_rel = "lean4/A.lean";
    write(&root.join(src_rel), body);
    let sha = sha256_hex(body);
    let rec = root.join("r.json");
    let check = |text: String| verify_lean_receipt_file(&rec, root, false).map(|_| ()).map_err(|e| (e.code.as_str(), text));

    let ok = format!(
        r#"{{"verified": true, "source": "{src_rel}", "source_sha256": "{sha}", "allowed_axioms": ["propext"], "dependencies": {{"a": ["propext"]}}}}"#
    );
    write(&rec, ok.as_bytes());
    assert!(check(ok).is_ok());

    let cases = [
        (
            format!(r#"{{"verified": true, "source": "{src_rel}", "source_sha256": "{sha}", "allowed_axioms": ["sorryAx"]}}"#),
            "SCOPE_VIOLATION",
        ),
        (
            format!(r#"{{"verified": true, "source": "{src_rel}", "source_sha256": "{sha}", "allowed_axioms": [], "dependencies": {{"a": ["Classical.choice"]}}}}"#),
            "SCOPE_VIOLATION",
        ),
        (
            format!(r#"{{"verified": true, "source": "{src_rel}", "source_sha256": "{sha}", "allowed_axioms": [], "dependencies": {{"a": ["propext"]}}}}"#),
            "SCOPE_VIOLATION",
        ),
        (
            format!(r#"{{"verified": true, "source": "{src_rel}", "source_sha256": "{}"}}"#, "0".repeat(64)),
            "CERTIFICATE_MISMATCH",
        ),
        (
            format!(r#"{{"verified": "false", "source": "{src_rel}", "source_sha256": "{sha}"}}"#),
            "CERTIFICATE_MISMATCH",
        ),
        (
            format!(r#"{{"verified": true, "source": "../outside.lean", "source_sha256": "{sha}"}}"#),
            "SCOPE_VIOLATION",
        ),
        (r#"[1, 2]"#.to_string(), "INVALID_INPUT"),
        (r#"{"verified": tru"#.to_string(), "INVALID_INPUT"),
    ];
    for (text, code) in cases {
        write(&rec, text.as_bytes());
        let got = check(text.clone()).unwrap_err();
        assert_eq!(got.0, code, "{text}");
    }
}
