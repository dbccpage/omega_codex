#![forbid(unsafe_code)]

mod common;

use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

type Lit = &'static str;

#[derive(Clone, Copy)]
struct Row {
    dir: Lit,
    bytes: usize,
    sha: Lit,
    lean: Lit,
    src: Lit,
    test: Lit,
}

const fn row(dir: Lit, bytes: usize, sha: Lit, lean: Lit, src: Lit, test: Lit) -> Row {
    Row { dir, bytes, sha, lean, src, test }
}

const ROWS: [Row; 26] = [
    row("binary_comparison_parity", 2856, "77d772e909502d019fb9e197fa4d7a889bfc2f17b9f70f0eb0a7b8650710cbac",
        "LatencyEndpoints.lean", "latency_endpoints.rs", "latency_endpoints.rs"),
    row("checked_archive_memory", 2125, "17b77ad1c361cae48469a3cde00a88661d727834c206a33727a887d91f72594f",
        "CheckedArchive.lean", "checked_archive.rs", "checked_archive.rs"),
    row("combined_admission_horizon", 2771, "9472d38d6de797fd66e9ea5ebe5e40341c7173ef69023a75fc86968ef1294e0d",
        "ReportGroundedRanking.lean", "report_grounded_ranking.rs", "report_grounded_ranking.rs"),
    row("comparison_evidence", 2941, "42628c4f27146fe36e986dfea86937add8fa07ba26ce0daba14420f3d75d730a",
        "LatencyEndpoints.lean", "latency_endpoints.rs", "latency_endpoints.rs"),
    row("correction_window_enclosure", 3760, "033e21b6631a7a1db15405c09f33e844ba3455d4707b3447fd81a2f3afa4a4d7",
        "AdaptiveQueries.lean", "adaptive_queries.rs", "adaptive_queries.rs"),
    row("declared_comparison_entailment", 3435, "a27d6006006fba30e8e6d69e8b67f09514d5bc6d15dd0374cb5773a2eb60da28",
        "LatencyEndpoints.lean", "latency_endpoints.rs", "latency_endpoints.rs"),
    row("distinguishing_update_words", 3021, "717c31093f81f018516d038dc4bc9c8b5514c4fb382cba3f32b30efbd4d837d1",
        "ReportFibers.lean", "report_fibers.rs", "distinguishing_update_words.rs"),
    row("finite_comparison_alphabet", 3044, "9d7cafb4477af3ecdd14e89bcc75d03026bdb7bb054c7905a6021b925c70b8e9",
        "LatencyEndpoints.lean", "latency_endpoints.rs", "latency_endpoints.rs"),
    row("finite_stream_seed_product", 3022, "f9b0aacd4846d60dd4220a9be2b6c44adb6afe905a713efed39cfc96fc0cd00d",
        "LatencyEndpoints.lean", "latency_endpoints.rs", "latency_endpoints.rs"),
    row("first_covered_change", 3502, "6d04a8fbc3ccdd709072e4b875a6def753b98eb5aea950c98c35ed2429891e48",
        "LatencyEndpoints.lean", "latency_endpoints.rs", "latency_endpoints.rs"),
    row("future_equivalence_partition", 2505, "3dded62467d4f454916426797f6aedfc41a873aa0581b11d2425389a7eb635cf",
        "ReportFibers.lean", "report_fibers.rs", "future_equivalence_partition.rs"),
    row("future_memory_capacity", 2778, "c54ba1b477b329c6101811db44220214d5ab26e654a43559d6ace7bdd3aaa3e9",
        "ReportFibers.lean", "memory_updates.rs", "future_memory.rs"),
    row("hold_sync_horizon", 3312, "dfd04817dec732a3b771fccc4ec75306ddddf9ff0792b6cde6cdea91913f58f4",
        "ReportGroundedRanking.lean", "report_grounded_ranking.rs", "report_grounded_ranking.rs"),
    row("intervention_distinguishing_certificates", 2548, "d7d8f02ad7f931083087b1c4c7f1850a5ba9114ec9177241377a8ed87b709fcd",
        "InterventionPlanning.lean", "intervention_planning.rs", "intervention_planning.rs"),
    row("joint_comparison_defect", 3250, "fdc92e84e6f1110dee89dd3047edc9b814c2c605516f015d34b430099e7bfe3c",
        "LatencyEndpoints.lean", "latency_endpoints.rs", "latency_endpoints.rs"),
    row("joint_report_stopping", 3236, "dd1d39b85a5692a3e98e367923cfb3505e5a82fb255575ec5f31e969348c8728",
        "JointReportStopping.lean", "joint_report_stopping.rs", "joint_report_stopping.rs"),
    row("latency_comparison_coverage", 2667, "cd04e1a63996f14c45dfe529ea321b13ca194d4e685cf759d364efbe8fac32db",
        "LatencyEndpoints.lean", "latency_endpoints.rs", "latency_endpoints.rs"),
    row("memory_update_correspondence", 2226, "c3e9ef6299f15cab165fd446ef8797337bb83236b61fb0bb94c75c7ae3ee19a8",
        "ReportFibers.lean", "memory_updates.rs", "memory_updates.rs"),
    row("minimum_rsi", 685, "35d29b3a3716d2b7ecc130a9dfd3256fd958528b82f431f05c45040549e56208",
        "MinimumRSI.lean", "minimum_rsi.rs", "minimum_rsi.rs"),
    row("mixed_admission_budget", 2789, "381acb67e827ccd94a5eba7ea8e4489243b336b15e9d37a4b328606a0c7430f7",
        "ReportGroundedRanking.lean", "report_grounded_ranking.rs", "report_grounded_ranking.rs"),
    row("report_fibers_update_words", 1892, "79373a877dab898225b526c4427efa929e7cdb7216097319f8c363fad9fad535",
        "ReportFibers.lean", "report_fibers.rs", "report_fibers.rs"),
    row("report_grounded_ranking", 2618, "dcd1c4bf2a3d72e865bf0c4d3998c1a418479abb23874bc3fd5a422c8e4c3c9c",
        "ReportGroundedRanking.lean", "report_grounded_ranking.rs", "report_grounded_ranking.rs"),
    row("report_order_descent", 3150, "588bf3da33528400f5c026958af41a1c5412bd6b29f1fe4630e8ee204a31c8bd",
        "ReportGroundedRanking.lean", "report_grounded_ranking.rs", "report_grounded_ranking.rs"),
    row("report_sufficiency", 2743, "ba0a4528996a7ba2f51e6546cf2b84cf8e3beccd7138fd8f253bd0e4932ce122",
        "BoundedLoss.lean", "deficiency_lp/compression.rs", "task_compression.rs"),
    row("shared_report_ranking", 2431, "682b6cc51e8267bf0338eec41f9bb66a07df11775c12f6ade20c0e159fc96286",
        "SharedReportRanking.lean", "shared_report_ranking.rs", "shared_report_ranking.rs"),
    row("uniform_sync_horizon", 3369, "d8d4383b83084179fa8277695b87bc182479a5feeae99c9d633b9d9dffb6b203",
        "ReportGroundedRanking.lean", "latency_endpoints.rs", "latency_endpoints.rs"),
];

const PREFIX: [&str; 3] = [
    "../../../lean4/",
    "../../../code/rust/src/",
    "../../../code/rust/tests/",
];

fn crate_dir() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}

fn read_note(r: Row) -> Vec<u8> {
    let p = crate_dir()
        .join("../../../../dag/derivations/cw_migration/source")
        .join(r.dir)
        .join("README.md");
    fs::read(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()))
}

fn check_bytes(r: Row, bytes: &[u8]) -> Result<(), String> {
    if bytes.len() != r.bytes {
        return Err(format!("{}: length {}, expected {}", r.dir, bytes.len(), r.bytes));
    }
    let digest = format!("{:x}", Sha256::digest(bytes));
    if digest != r.sha {
        return Err(format!("{}: SHA-256 {digest}, expected {}", r.dir, r.sha));
    }
    Ok(())
}

// Return the three actual file destinations, only after comparing them with
// the independent row. Repeated mentions of the same file are not extra files.
fn check_links(r: Row, text: &str) -> Result<[&str; 3], String> {
    let mut heading = false;
    let mut found: [Option<&str>; 3] = [None; 3];
    let mut fence = None;

    for line in text.lines() {
        let s = line.trim_start();
        let mark = if s.starts_with("~~~") {
            Some('~')
        } else if s.starts_with("```") {
            Some('`')
        } else {
            None
        };
        if let Some(ch) = mark {
            if fence == Some(ch) {
                fence = None;
            } else if fence.is_none() {
                fence = Some(ch);
            }
            continue;
        }
        if fence.is_some() {
            continue;
        }
        if let Some(h) = s.strip_prefix("# ") {
            heading |= !h.trim().trim_end_matches('#').trim().is_empty();
        }

        let mut rest = line;
        while let Some((label, tail)) = rest.split_once("](") {
            if !label.contains('[') {
                rest = tail;
                continue;
            }
            let (dest, next) = tail.split_once(')')
                .ok_or_else(|| format!("{}: unterminated inline link", r.dir))?;
            rest = next;
            // An anchor is not part of a filename. The byte pin covers it.
            let path = dest.split_once('#').map_or(dest, |(p, _)| p);
            for (i, &prefix) in PREFIX.iter().enumerate() {
                if let Some(file) = path.strip_prefix(prefix) {
                    if let Some(old) = found[i] {
                        if old != file {
                            return Err(format!("{}: conflicting {prefix} links: {old}, {file}", r.dir));
                        }
                    }
                    found[i] = Some(file);
                }
            }
        }
    }

    if !heading {
        return Err(format!("{}: missing nonempty H1", r.dir));
    }
    let got = match found {
        [Some(l), Some(s), Some(t)] => [l, s, t],
        _ => return Err(format!("{}: missing link: {found:?}", r.dir)),
    };
    let expected = [r.lean, r.src, r.test];
    if got != expected {
        return Err(format!("{}: got {got:?}, expected {expected:?}", r.dir));
    }
    Ok(got)
}

fn check_hist(m: &BTreeMap<String, usize>, distinct: usize, repeated: &[(&str, usize)]) {
    assert_eq!(m.len(), distinct);
    assert_eq!(m.values().copied().sum::<usize>(), ROWS.len());
    for &(key, count) in repeated {
        assert_eq!(m.get(key), Some(&count), "{key}");
    }
    for (key, &count) in m {
        let expected = repeated.iter()
            .find_map(|&(k, n)| if k == key.as_str() { Some(n) } else { None })
            .unwrap_or(1);
        assert_eq!(count, expected, "{key}");
    }
}

#[test]
fn all_m19_note_bytes_links_and_ported_files() {
    let roots = [
        crate_dir().join("."),
        crate_dir().join("tests"),
    ];
    let mut dirs = BTreeSet::new();
    let mut hist: [BTreeMap<String, usize>; 3] = Default::default();

    for r in ROWS {
        assert!(dirs.insert(r.dir), "duplicate directory {}", r.dir);
        let bytes = read_note(r);
        check_bytes(r, &bytes).unwrap();
        let text = std::str::from_utf8(&bytes).unwrap_or_else(|e| panic!("{}: {e}", r.dir));
        let got = check_links(r, text).unwrap();

        match r.dir {
            "uniform_sync_horizon" => assert_eq!(got, [
                "ReportGroundedRanking.lean", "latency_endpoints.rs", "latency_endpoints.rs",
            ]),
            "future_memory_capacity" => assert_eq!(got, [
                "ReportFibers.lean", "memory_updates.rs", "future_memory.rs",
            ]),
            _ => {}
        }

        for i in 0..3 {
            let p = match i {
                0 => common::ported_lean(&crate_dir().join("../../../.."), got[0])
                    .unwrap_or_else(|| panic!("{}: not placed {}", r.dir, got[0])),
                _ => roots[i - 1].join(got[i]),
            };
            assert!(p.is_file(), "{}: missing port {}", r.dir, p.display());
            *hist[i].entry(got[i].to_owned()).or_default() += 1;
        }
    }
    assert_eq!(dirs.len(), 26);
    check_hist(&hist[0], 10, &[
        ("LatencyEndpoints.lean", 8), ("ReportGroundedRanking.lean", 6), ("ReportFibers.lean", 5),
    ]);
    check_hist(&hist[1], 11, &[
        ("latency_endpoints.rs", 9), ("report_grounded_ranking.rs", 5),
        ("report_fibers.rs", 3), ("memory_updates.rs", 2),
    ]);
    check_hist(&hist[2], 14, &[("latency_endpoints.rs", 9), ("report_grounded_ranking.rs", 5)]);
}

fn named(dir: &str) -> Row {
    *ROWS.iter().find(|r| r.dir == dir).expect("missing control row")
}

fn reject_edit(r: Row, text: &str, from: &str, to: &str) {
    let bad = text.replace(from, to);
    assert_ne!(bad.as_str(), text, "control did not change {}", r.dir);
    // Do not call check_bytes here: the link check itself must detect the edit.
    assert!(check_links(r, &bad).is_err(), "{} accepted edit {from} -> {to}", r.dir);
}

#[test]
fn link_controls_on_real_notes() {
    let u = named("uniform_sync_horizon");
    let f = named("future_memory_capacity");
    let ut = String::from_utf8(read_note(u)).unwrap();
    let ft = String::from_utf8(read_note(f)).unwrap();
    check_links(u, &ut).unwrap();
    check_links(f, &ft).unwrap();

    // Missing test link; the label can remain in the prose.
    reject_edit(u, &ut, "../../../code/rust/tests/latency_endpoints.rs", "../unrelated/README.md");
    // Real Lean file, wrong row; real Rust source, wrong row.
    reject_edit(u, &ut, "../../../lean4/ReportGroundedRanking.lean", "../../../lean4/LatencyEndpoints.lean");
    reject_edit(u, &ut, "../../../code/rust/src/latency_endpoints.rs", "../../../code/rust/src/report_grounded_ranking.rs");
    // Collapsing the source/test split is not a valid repair.
    reject_edit(f, &ft, "../../../code/rust/tests/future_memory.rs", "../../../code/rust/tests/memory_updates.rs");
    reject_edit(f, &ft, "../../../code/rust/src/memory_updates.rs", "../../../code/rust/src/memory_updates.rx");

    // Keeping the right link does not excuse a second, conflicting link.
    let extra = format!("{ft}\n[other](../../../lean4/CheckedArchive.lean)\n");
    assert!(check_links(f, &extra).is_err());
}

#[test]
fn byte_controls_detect_same_length_edit_and_truncation() {
    let r = named("minimum_rsi");
    let mut bytes = read_note(r);
    check_bytes(r, &bytes).unwrap();
    bytes[0] ^= 1;
    assert!(check_bytes(r, &bytes).is_err());
    bytes[0] ^= 1;
    assert!(check_bytes(r, &bytes[..bytes.len() - 1]).is_err());
}

