//! Packaging rules: manifests, paths, directories, verifiers, witnesses. AuthorityEffect: None.

use super::text::{char_len, split_once_ws, strip};
use super::*;
use std::collections::HashMap;

const PACKAGING: &str = "PACKAGING";

pub static RULES: [Rule; 6] = [
    Rule {
        meta: Meta {
            id: "R_MANIFEST_BIJECTION",
            name: "Checksum Manifest Bijection",
            category: PACKAGING,
            severity: Severity::Blocker,
            description: "SHA256SUMS or MANIFEST.sha256 must match on-disk file bytes with zero omission and no self-references.",
        },
        evaluate: manifest_bijection,
    },
    Rule {
        meta: Meta {
            id: "R_WINDOWS_MAX_PATH",
            name: "Windows MAX_PATH Depth Fence",
            category: PACKAGING,
            severity: Severity::Blocker,
            description: "No package-relative path may exceed 250 characters to prevent Win32 MAX_PATH truncation.",
        },
        evaluate: windows_max_path,
    },
    Rule {
        meta: Meta {
            id: "R_RESTRICTED_DIR_STRUCTURE",
            name: "Restricted Top-Level Directory Law",
            category: PACKAGING,
            severity: Severity::Blocker,
            description: "Paper root must contain only canonical monograph artifacts; forbidden ephemeral directories are prohibited.",
        },
        evaluate: restricted_dirs,
    },
    Rule {
        meta: Meta {
            id: "R_NO_INTERNAL_REVIEW_DOSSIERS",
            name: "No Internal Review Dossiers in Deposit",
            category: PACKAGING,
            severity: Severity::Blocker,
            description: "Internal review dossiers, swarm reports, and ephemeral validations must not pollute public deposit.",
        },
        evaluate: no_review_dossiers,
    },
    Rule {
        meta: Meta {
            id: "R_RELEASE_VERIFIER_PRESENCE",
            name: "Standalone Release Verifier Presence",
            category: PACKAGING,
            severity: Severity::Blocker,
            description: "Paper repository must contain an executable, self-contained rebuild and verification script (verify_deposit.py, tools/rebuild_release.py, scripts/verify_deposit.py, or scripts/build_deposit_zip.py).",
        },
        evaluate: release_verifier,
    },
    Rule {
        meta: Meta {
            id: "R_DUAL_WITNESS_CERTIFICATE",
            name: "Discrete Dual-Witness Certificate Requirement",
            category: PACKAGING,
            severity: Severity::Blocker,
            description: "Mathematical papers asserting coboundary vanishing or exactness must provide dual witness certificates (witnesses/, docs/witnesses/, manifests/release_verification.json, or *witness*/*certificate*).",
        },
        evaluate: dual_witness,
    },
];

type R = Result<Outcome, RuleRefusal>;

fn manifest_bijection(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let manifest = if ctx.has_file("SHA256SUMS") {
        "SHA256SUMS"
    } else {
        "MANIFEST.sha256"
    };
    if !ctx.has_file(manifest) {
        return Ok(fail(
            vec![Finding::new(m, "Neither SHA256SUMS nor MANIFEST.sha256 found in package root.")
                .at(manifest)
                .fix("Generate SHA256SUMS using tools/rebuild_release.py or scripts/regen_sha256sums.py.")],
            no_details(),
        ));
    }
    let mut findings = Vec::new();
    let raw = ctx.read_text(manifest);
    let mut entries: Vec<(String, String)> = Vec::new();
    let mut index: HashMap<String, usize> = HashMap::new();
    for (i, line) in text::splitlines(&raw).into_iter().enumerate() {
        let line_no = i + 1;
        let line = strip(line);
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let parts = split_once_ws(line);
        if parts.len() != 2 {
            findings.push(
                Finding::new(
                    m,
                    format!("Malformed manifest entry on line {line_no}: '{line}'"),
                )
                .at(manifest)
                .line(line_no),
            );
            continue;
        }
        let digest = parts[0].to_owned();
        let name = strip(parts[1].trim_start_matches('*')).replace('\\', "/");
        if index.contains_key(&name) {
            findings.push(
                Finding::new(
                    m,
                    format!("Duplicate manifest entry for '{name}' on line {line_no}"),
                )
                .at(manifest)
                .line(line_no),
            );
        }
        match index.get(&name) {
            Some(&at) => entries[at].1 = digest,
            None => {
                index.insert(name.clone(), entries.len());
                entries.push((name, digest));
            }
        }
    }
    if index.contains_key(manifest) {
        findings.push(
            Finding::new(
                m,
                format!("Manifest illegally contains self-hash for '{manifest}'"),
            )
            .at(manifest)
            .fix("Exclude SHA256SUMS/MANIFEST.sha256 from manifest calculation."),
        );
    }
    for (name, _) in &entries {
        if name.ends_with(".zip") {
            findings.push(
                Finding::new(
                    m,
                    format!("Manifest illegally indexes root release ZIP '{name}'"),
                )
                .at(manifest)
                .fix("Exclude release ZIP archives from manifest entries."),
            );
        }
    }
    for (name, expected) in &entries {
        if !ctx.has_file(name) {
            findings.push(
                Finding::new(
                    m,
                    format!("File indexed in manifest missing from disk/payload: '{name}'"),
                )
                .at(name.clone()),
            );
        } else {
            let actual = ctx.sha256_hex(name);
            if actual.to_lowercase() != expected.to_lowercase() {
                findings.push(
                    Finding::new(
                        m,
                        format!(
                            "Hash mismatch for '{name}': expected {expected}, computed {actual}"
                        ),
                    )
                    .at(name.clone())
                    .fix("Recompute checksums or restore untampered file bytes."),
                );
            }
        }
    }
    for path in ctx.list_paths() {
        if matches!(
            path.as_str(),
            "SHA256SUMS" | "MANIFEST.sha256" | "lggr_v_local_green_global_red.aux"
        ) || path.ends_with(".zip")
            || path.contains("/__pycache__/")
            || path.starts_with(".lake/")
            || path.contains("/.lake/")
        {
            continue;
        }
        if !index.contains_key(path) {
            findings.push(
                Finding::new(m, format!("Unmanifested file present in deposit: '{path}'"))
                    .at(path.clone())
                    .fix("Add file to manifest or remove unrecorded file from deposit."),
            );
        }
    }
    Ok(verdict(findings, json!({ "indexed_count": entries.len() })))
}

fn windows_max_path(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let mut findings = Vec::new();
    for path in ctx.list_paths() {
        let len = char_len(path);
        if len > 250 {
            findings.push(
                Finding::new(
                    m,
                    format!("[DEPOSIT_MAXPATH_OVERFLOW_AND_DIR_POLLUTION] Path length {len} exceeds 250 character limit: '{path}'"),
                )
                .at(path.clone())
                .fix("Shorten filename or reorganize directory nesting."),
            );
        }
    }
    if !findings.is_empty() {
        let count = findings.len();
        return Ok(fail(findings, json!({ "violating_paths_count": count })));
    }
    let longest = ctx
        .list_paths()
        .iter()
        .map(|p| char_len(p))
        .max()
        .unwrap_or(0);
    Ok(pass(json!({ "max_path_checked": longest })))
}

const FORBIDDEN_ROOT_DIRS: [&str; 14] = [
    "dist",
    "rt",
    "dev_rips",
    "scratchpad",
    "paper_build_prep",
    "scratch",
    "legacy_omnibus",
    "build",
    "__pycache__",
    ".pytest_cache",
    ".mypy_cache",
    ".ruff_cache",
    ".tox",
    "evidence",
];
const TRANSIENT_DIRS: [&str; 5] = [
    "__pycache__",
    ".pytest_cache",
    ".mypy_cache",
    ".ruff_cache",
    ".tox",
];

fn restricted_dirs(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let mut findings = Vec::new();
    for path in ctx.list_paths() {
        let parts: Vec<&str> = path.split('/').collect();
        let top = parts[0];
        if FORBIDDEN_ROOT_DIRS.contains(&top) {
            findings.push(
                Finding::new(
                    m,
                    format!("[DEPOSIT_MAXPATH_OVERFLOW_AND_DIR_POLLUTION] Forbidden ephemeral or build directory in package root: '{top}/'"),
                )
                .at(path.clone())
                .fix(format!("Delete or clean directory '{top}/' prior to publication.")),
            );
        }
        for part in &parts[..parts.len() - 1] {
            if TRANSIENT_DIRS.contains(part) {
                findings.push(
                    Finding::new(
                        m,
                        format!("[DEPOSIT_MAXPATH_OVERFLOW_AND_DIR_POLLUTION] Forbidden transient directory detected: '{part}' in '{path}'"),
                    )
                    .at(path.clone())
                    .fix(format!("Delete transient directory '{part}' prior to publication.")),
                );
                break;
            }
        }
    }
    Ok(verdict(findings, no_details()))
}

text::re!(review_md, r"^publication_review_.*\.md$");
text::re!(review_json, r"^review_validation_.*\.json$");
text::re!(swarm_dossier, r"^.*_swarm_dossier\.md$");
text::re!(review_report, r"^.*_review_report\.md$");

fn no_review_dossiers(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let mut findings = Vec::new();
    for path in ctx.list_paths() {
        let filename = path.rsplit('/').next().unwrap_or("");
        for pattern in [review_md(), review_json(), swarm_dossier(), review_report()] {
            if pattern.is_match(filename) {
                findings.push(
                    Finding::new(
                        m,
                        format!("Internal review document leaked into release package: '{path}'"),
                    )
                    .at(path.clone())
                    .fix("Move internal review dossiers to _intelligence/omega_paper_reviews/."),
                );
            }
        }
    }
    Ok(verdict(findings, no_details()))
}

const VERIFIER_SCRIPTS: [&str; 4] = [
    "verify_deposit.py",
    "tools/rebuild_release.py",
    "scripts/verify_deposit.py",
    "scripts/build_deposit_zip.py",
];

fn release_verifier(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let found: Vec<&str> = VERIFIER_SCRIPTS
        .iter()
        .copied()
        .filter(|s| ctx.has_file(s))
        .collect();
    if found.is_empty() {
        return Ok(fail(
            vec![Finding::new(
                m,
                "[UNVERIFIED_RELEASE_SCRIPT] No standalone release verification script found (expected verify_deposit.py, tools/rebuild_release.py, scripts/verify_deposit.py, or scripts/build_deposit_zip.py).",
            )
            .fix("Add canonical verify_deposit.py or tools/rebuild_release.py to package.")],
            no_details(),
        ));
    }
    Ok(pass(json!({ "verifiers_found": found })))
}

const EXACTNESS_TRIGGERS: [&str; 6] = [
    "exactness",
    "coboundary",
    "phi_1 = 0",
    "\\phi_1 = 0",
    "gamma_2 = 0",
    "\\gamma_2 = 0",
];

fn dual_witness(m: &Meta, ctx: &Package, _: &Facts) -> R {
    let claimed = ctx.list_paths().iter().any(|p| {
        p.ends_with(".md") && {
            let text = ctx.read_text(p).to_lowercase();
            EXACTNESS_TRIGGERS.iter().any(|t| text.contains(t))
        }
    });
    if !claimed {
        return Ok(pass(json!({ "exactness_claimed": false })));
    }
    let has_witness = ctx.list_paths().iter().any(|p| {
        let low = p.to_lowercase();
        p.starts_with("witnesses/")
            || p.starts_with("docs/witnesses/")
            || p == "manifests/release_verification.json"
            || low.contains("certificate")
            || low.contains("witness")
    });
    if !has_witness {
        return Ok(fail(
            vec![Finding::new(
                m,
                "[EXACTNESS_WITHOUT_DUAL_WITNESS_CERTIFICATE] Exactness or coboundary vanishing asserted in manuscript/claim ledgers but no dedicated witnesses/ or certificate files found.",
            )
            .fix("Provide primal and dual cochain witness certificates or deterministic solver receipts under witnesses/.")],
            json!({ "exactness_claimed": true, "has_witness": false }),
        ));
    }
    Ok(pass(
        json!({ "exactness_claimed": true, "has_witness": true }),
    ))
}
