use std::path::{Path, PathBuf};
use std::process::ExitCode;

use num_rational::BigRational;
use num_traits::Zero;
use omega_mub::agreement::separation_gap;
use omega_mub::invariant_systems::{check_invariant_systems_inputs, replay_invariant_systems};
use omega_mub::native::exact::mub6_cover::cover_pinned_torus;
use omega_mub::native::exact::mub6_indirect_attainment::{
    replay_indirect_wall_attainment, replay_product_ceilings,
};
use omega_mub::native::exact::mub6_wall_attainment::replay_pinned_wall_attainment;
use omega_mub::native::exact::mub6_wall_certificate::replay_pinned_wall_certificate;
use omega_mub::native::float_check::d10_phase_a::replay_d10_phase_a;
use omega_mub::native::float_check::d10_wall_status::{
    consolidate_d10_summary, current_d10_wall_status,
};
use serde_json::{json, Value};

const AUTHORITY_EFFECT_NONE: &str = "None";
const VERIF_PKG_REL: &str =
    "experiments/mub_derivations/2_mub_invariant_systems_20261201/One_equator_three_axes_verification";

fn default_repo_root() -> Result<PathBuf, String> {
    if let Ok(cwd) = std::env::current_dir() {
        if let Some(root) = cwd.ancestors().find(|p| p.join("lakefile.toml").is_file()) {
            return Ok(root.to_path_buf());
        }
    }
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .find(|p| p.join("lakefile.toml").is_file())
        .map(Path::to_path_buf)
        .ok_or_else(|| "could not locate repository root containing lakefile.toml".to_string())
}

fn default_verif_pkg_dir() -> Result<PathBuf, String> {
    Ok(default_repo_root()?.join(VERIF_PKG_REL))
}

fn parse_rational(value: &str) -> Result<BigRational, String> {
    value
        .parse::<BigRational>()
        .map_err(|_| format!("invalid rational {value} (use an integer or n/d)"))
}

fn run_isolated_wall(rest: &[String]) -> Result<Value, String> {
    let psd_dir = match rest {
        [] => None,
        [flag, dir] if flag == "--psd-dir" => Some(PathBuf::from(dir)),
        _ => return Err("usage: mub_invariant_systems isolated-wall [--psd-dir EVIDENCE_DIR]".into()),
    };
    let attainment = omega_mub::isolated_wall::certify_t0_wall_attainment(Default::default())?;
    if !attainment.accepted {
        return Err("isolated T0 wall attainment check was not accepted".into());
    }
    let countermodel = omega_mub::isolated_wall::certify_mixed_state_countermodel(Default::default())?;
    if !countermodel.accepted {
        return Err("mixed-state countermodel check was not accepted".into());
    }
    let psd_certificate = match psd_dir {
        Some(dir) => {
            let report = omega_mub::isolated_wall::verify_t0_psd_certificate_dir(&dir, true)
                .map_err(|err| format!("{err:?}"))?;
            if !report.accepted {
                return Err("T0 PSD certificate check was not accepted".into());
            }
            Some(report)
        }
        None => None,
    };
    Ok(json!({
        "authority_effect": AUTHORITY_EFFECT_NONE,
        "attainment": attainment,
        "mixed_state_countermodel": countermodel,
        "psd_certificate": psd_certificate,
        "external_psd_expected_sha256": {
            "q_exact_gz": omega_mub::isolated_wall::Q_EXACT_GZ_SHA256,
            "q_exact_json": omega_mub::isolated_wall::Q_EXACT_JSON_SHA256,
            "psd_witness": omega_mub::isolated_wall::PSD_WITNESS_SHA256,
        },
        "accepted": true,
    }))
}

fn run_published_ratios(rest: &[String]) -> Result<Value, String> {
    let report = match rest {
        [] => {
            return Err(format!(
                "missing external Zenodo artifact path for published-ratios; usage: mub_invariant_systems published-ratios <EVIDENCE_DIR | --v13-zip V13_ZIP> (expected SHA-256: mub6-wall-artifacts-v1.3.zip={}, baseline v1.zip={}, check_margin_exact.py={})",
                omega_mub::published_ratios::V13_ZIP_SHA256,
                omega_mub::published_ratios::BASELINE_V1_ZIP_SHA256,
                omega_mub::published_ratios::CHECK_MARGIN_EXACT_SHA256,
            ));
        }
        [flag] if flag == "--v13-zip" => {
            return Err(
                "missing path after --v13-zip; usage: mub_invariant_systems published-ratios <EVIDENCE_DIR | --v13-zip V13_ZIP>"
                    .into(),
            );
        }
        [flag, path] if flag == "--v13-zip" && !path.starts_with("--") => {
            omega_mub::published_ratios::verify_published_ratios_from_v13_zip(Path::new(path))
                .map_err(|err| format!("{err:?}"))?
        }
        [flag, _] if flag == "--v13-zip" => {
            return Err(
                "missing path after --v13-zip; usage: mub_invariant_systems published-ratios <EVIDENCE_DIR | --v13-zip V13_ZIP>"
                    .into(),
            );
        }
        [flag] if flag.starts_with("--") => {
            return Err(format!(
                "unknown flag {flag}; usage: mub_invariant_systems published-ratios <EVIDENCE_DIR | --v13-zip V13_ZIP>"
            ));
        }
        [path] => {
            if path.ends_with(".zip") {
                omega_mub::published_ratios::verify_published_ratios_from_v13_zip(Path::new(path))
                    .map_err(|err| format!("{err:?}"))?
            } else {
                omega_mub::published_ratios::verify_published_ratios_from_evidence_dir(
                    Path::new(path),
                    true,
                )
                .map_err(|err| format!("{err:?}"))?
            }
        }
        _ => return Err("usage: mub_invariant_systems published-ratios <EVIDENCE_DIR | --v13-zip V13_ZIP>".into()),
    };
    if !report.accepted {
        return Err("published-ratios verification was not accepted".into());
    }
    Ok(json!(report))
}

fn run_t1_center_gram(rest: &[String]) -> Result<Value, String> {
    let zip_path = match rest {
        [] => default_verif_pkg_dir()?
            .join("proofs")
            .join("T1-center-proof.zip"),
        [flag] if flag.starts_with("--") => {
            return Err(format!(
                "unknown flag {flag}; usage: mub_invariant_systems t1-center-gram [ZIP_PATH]"
            ));
        }
        [path] => PathBuf::from(path),
        _ => return Err("usage: mub_invariant_systems t1-center-gram [ZIP_PATH]".into()),
    };
    let report = omega_mub::t1_center_gram::certify_t1_center_gram(&zip_path, Default::default())?;
    if !report.accepted {
        return Err("T1 center Gram verification was not accepted".into());
    }
    Ok(json!(report))
}

fn run_isolated_locus(rest: &[String]) -> Result<Value, String> {
    let mut kit_zip: Option<PathBuf> = None;
    let mut q_file: Option<PathBuf> = None;
    let mut v13_zip: Option<PathBuf> = None;
    let mut idx = 0usize;
    while idx < rest.len() {
        match rest[idx].as_str() {
            "--q-file" => {
                if q_file.is_some() || v13_zip.is_some() {
                    return Err("specify at most one of --q-file or --v13-zip".into());
                }
                let next = rest
                    .get(idx + 1)
                    .ok_or_else(|| "missing path after --q-file".to_string())?;
                q_file = Some(PathBuf::from(next));
                idx += 2;
            }
            "--v13-zip" => {
                if q_file.is_some() || v13_zip.is_some() {
                    return Err("specify at most one of --q-file or --v13-zip".into());
                }
                let next = rest
                    .get(idx + 1)
                    .ok_or_else(|| "missing path after --v13-zip".to_string())?;
                v13_zip = Some(PathBuf::from(next));
                idx += 2;
            }
            arg if arg.starts_with("--") => {
                return Err(format!(
                    "unknown flag {arg}; usage: mub_invariant_systems isolated-locus [KIT_ZIP] [--q-file PATH | --v13-zip PATH]"
                ));
            }
            arg => {
                if kit_zip.is_some() {
                    return Err(
                        "unexpected extra positional argument; usage: mub_invariant_systems isolated-locus [KIT_ZIP] [--q-file PATH | --v13-zip PATH]"
                            .into(),
                    );
                }
                kit_zip = Some(PathBuf::from(arg));
                idx += 1;
            }
        }
    }

    let kit_zip = match kit_zip {
        Some(path) => path,
        None => default_verif_pkg_dir()?
            .join("kits")
            .join("isolated-equality.zip"),
    };

    let orbit_report = omega_mub::isolated_locus::verify_isolated_kit_archive(&kit_zip)
        .map_err(|err| format!("{err:?}"))?;
    if !orbit_report.accepted {
        return Err("isolated-equality kit orbit verification was not accepted".into());
    }

    let (indep_status, recomputed_from_scratch, source_path, prime_certificates, indep_verified) =
        if let Some(q_path) = q_file {
            let certs = omega_mub::isolated_locus::verify_isolated_ranks_from_q_file(&q_path, true)
                .map_err(|err| format!("{err:?}"))?;
            if certs.is_empty() || !certs.iter().all(|cert| cert.accepted) {
                return Err("independent Macaulay rank verification from Q file was not accepted".into());
            }
            (
                "verified_live_from_q_artifact",
                true,
                Some(q_path.display().to_string()),
                certs,
                true,
            )
        } else if let Some(v13_path) = v13_zip {
            let certs = omega_mub::isolated_locus::verify_isolated_ranks_from_v13_zip(&v13_path)
                .map_err(|err| format!("{err:?}"))?;
            if certs.is_empty() || !certs.iter().all(|cert| cert.accepted) {
                return Err(
                    "independent Macaulay rank verification from Zenodo v1.3 zip was not accepted"
                        .into(),
                );
            }
            (
                "verified_live_from_q_artifact",
                true,
                Some(v13_path.display().to_string()),
                certs,
                true,
            )
        } else {
            (
                "not_run_external_q_artifact_not_supplied",
                false,
                None,
                Vec::new(),
                false,
            )
        };

    Ok(json!({
        "authority_effect": AUTHORITY_EFFECT_NONE,
        "orbit_and_kit_archive": {
            "verification_mode": "live_72_ray_orbit_recomputation_and_stored_kit_rank_comparison",
            "recomputes_macaulay_ranks_from_q": false,
            "kit_path": kit_zip.display().to_string(),
            "kit_sha256": omega_mub::isolated_locus::ISOLATED_KIT_SHA256,
            "stored_kit_ranks_verified": true,
            "stored_kit_ranks": {
                "bidegree_22_rank": omega_mub::isolated_locus::EXPECTED_EQ_RANK_22,
                "bidegree_32": {
                    "rank": omega_mub::isolated_locus::EXPECTED_RANK_32,
                    "columns": omega_mub::isolated_locus::EXPECTED_COLS_32,
                    "corank": omega_mub::isolated_locus::EXPECTED_COLS_32
                        - omega_mub::isolated_locus::EXPECTED_RANK_32,
                },
                "bidegree_32_x0_zero": {
                    "rank": omega_mub::isolated_locus::EXPECTED_RANK_32_X0,
                    "columns": omega_mub::isolated_locus::EXPECTED_COLS_32_X0,
                    "corank": omega_mub::isolated_locus::EXPECTED_COLS_32_X0
                        - omega_mub::isolated_locus::EXPECTED_RANK_32_X0,
                },
                "bidegree_42_x0_zero": {
                    "rank": omega_mub::isolated_locus::EXPECTED_RANK_42_X0,
                    "columns": omega_mub::isolated_locus::EXPECTED_COLS_42_X0,
                    "corank": omega_mub::isolated_locus::EXPECTED_COLS_42_X0
                        - omega_mub::isolated_locus::EXPECTED_RANK_42_X0,
                },
            },
            "orbit_report": orbit_report,
        },
        "independent_macaulay_rank_engine": {
            "status": indep_status,
            "recomputed_from_scratch": recomputed_from_scratch,
            "source_path": source_path,
            "expected_q_exact_gz_sha256": omega_mub::isolated_wall::Q_EXACT_GZ_SHA256,
            "expected_v13_zip_sha256": omega_mub::published_ratios::V13_ZIP_SHA256,
            "prime_certificates": prime_certificates,
        },
        "orbit_accepted": orbit_report.accepted,
        "independent_ranks_verified": indep_verified,
    }))
}

fn parse_mode_and_path(
    rest: &[String],
    usage: &str,
) -> Result<(String, Option<PathBuf>), String> {
    let mut mode: Option<String> = None;
    let mut path: Option<PathBuf> = None;
    let mut idx = 0usize;
    while idx < rest.len() {
        match rest[idx].as_str() {
            "--mode" => {
                if mode.is_some() {
                    return Err(format!("duplicate --mode flag; {usage}"));
                }
                let val = rest
                    .get(idx + 1)
                    .ok_or_else(|| format!("missing value after --mode; {usage}"))?;
                mode = Some(val.clone());
                idx += 2;
            }
            arg if arg.starts_with("--") => {
                return Err(format!("unknown flag {arg}; {usage}"));
            }
            arg => {
                if path.is_some() {
                    return Err(format!("unexpected extra positional argument {arg}; {usage}"));
                }
                path = Some(PathBuf::from(arg));
                idx += 1;
            }
        }
    }
    Ok((mode.unwrap_or_else(|| "all".to_string()), path))
}

fn run_family_bounds(rest: &[String]) -> Result<Value, String> {
    let usage = "usage: mub_invariant_systems family-bounds [--mode boundary|maximum|minimum|all] [KITS_DIR]";
    let (mode, kits_dir) = parse_mode_and_path(rest, usage)?;
    let kits_dir = match kits_dir {
        Some(dir) => dir,
        None => default_verif_pkg_dir()?.join("kits"),
    };
    match mode.as_str() {
        "boundary" => {
            let rep = omega_mub::family_bounds::verify_boundary_archive(&kits_dir.join("boundary.zip"))
                .map_err(|err| err.to_string())?;
            if !rep.accepted {
                return Err("family-bounds boundary verification was not accepted".into());
            }
            Ok(json!({
                "authority_effect": AUTHORITY_EFFECT_NONE,
                "mode": "boundary",
                "boundary": rep,
                "accepted": rep.accepted,
            }))
        }
        "maximum" => {
            let rep = omega_mub::family_bounds::verify_family_maximum_archive(
                &kits_dir.join("family-maximum.zip"),
            )
            .map_err(|err| err.to_string())?;
            if !rep.accepted {
                return Err("family-bounds maximum verification was not accepted".into());
            }
            Ok(json!({
                "authority_effect": AUTHORITY_EFFECT_NONE,
                "mode": "maximum",
                "maximum": rep,
                "accepted": rep.accepted,
            }))
        }
        "minimum" => {
            let rep = omega_mub::family_bounds::verify_family_minimum_archive(
                &kits_dir.join("family-minimum.zip"),
            )
            .map_err(|err| err.to_string())?;
            if !rep.accepted {
                return Err("family-bounds minimum verification was not accepted".into());
            }
            Ok(json!({
                "authority_effect": AUTHORITY_EFFECT_NONE,
                "mode": "minimum",
                "minimum": rep,
                "accepted": rep.accepted,
            }))
        }
        "all" => {
            let boundary =
                omega_mub::family_bounds::verify_boundary_archive(&kits_dir.join("boundary.zip"))
                    .map_err(|err| err.to_string())?;
            let maximum = omega_mub::family_bounds::verify_family_maximum_archive(
                &kits_dir.join("family-maximum.zip"),
            )
            .map_err(|err| err.to_string())?;
            let minimum = omega_mub::family_bounds::verify_family_minimum_archive(
                &kits_dir.join("family-minimum.zip"),
            )
            .map_err(|err| err.to_string())?;
            if !(boundary.accepted && maximum.accepted && minimum.accepted) {
                return Err("one or more family-bounds verifications were not accepted".into());
            }
            Ok(json!({
                "authority_effect": AUTHORITY_EFFECT_NONE,
                "mode": "all",
                "boundary": boundary,
                "maximum": maximum,
                "minimum": minimum,
                "accepted": true,
            }))
        }
        other => Err(format!("unknown family-bounds mode '{other}'; {usage}")),
    }
}

fn run_quaternionic_circles(pkg_dir: &Path) -> Result<Value, String> {
    let circle_dir = pkg_dir.join("circle-pairs");
    let custody_files_verified =
        omega_mub::quaternionic_obstructions::circles::verify_circle_pairs_custody(&circle_dir)?;
    let mod241 = omega_mub::quaternionic_obstructions::circles::verify_circles_mod241(Some(
        &circle_dir.join("circle-pair-receipt.json"),
    ))?;
    let gram_identities =
        omega_mub::quaternionic_obstructions::circles::verify_exact_gram_identities()?;
    let discrete_trace =
        omega_mub::quaternionic_obstructions::circles::verify_circles_trace_discrete(false)?;
    if !(mod241.accepted && gram_identities.accepted && discrete_trace.accepted) {
        return Err("quaternionic circles verification was not accepted".into());
    }
    Ok(json!({
        "authority_effect": AUTHORITY_EFFECT_NONE,
        "custody_files_verified": custody_files_verified,
        "mod241": mod241,
        "gram_identities": gram_identities,
        "discrete_trace": discrete_trace,
        "accepted": true,
    }))
}

fn run_quaternionic_obstructions(rest: &[String]) -> Result<Value, String> {
    let usage = "usage: mub_invariant_systems quaternionic-obstructions [--mode fixed-pair|regular|pairs|circles|all] [VERIF_PKG_DIR]";
    let (mode, pkg_dir) = parse_mode_and_path(rest, usage)?;
    let pkg_dir = match pkg_dir {
        Some(dir) => dir,
        None => default_verif_pkg_dir()?,
    };
    let kits_dir = pkg_dir.join("kits");
    match mode.as_str() {
        "fixed-pair" => {
            let rep = omega_mub::quaternionic_obstructions::fixed_pair::verify_fixed_pair_archive(
                &kits_dir.join("fixed-pair-v1.4.zip"),
            )?;
            if !rep.accepted {
                return Err("quaternionic fixed-pair verification was not accepted".into());
            }
            Ok(json!({
                "authority_effect": AUTHORITY_EFFECT_NONE,
                "mode": "fixed-pair",
                "fixed_pair": rep,
                "accepted": rep.accepted,
            }))
        }
        "regular" => {
            let rep = omega_mub::quaternionic_obstructions::regular::verify_regular_archive(
                &kits_dir.join("quaternionic-regular.zip"),
            )?;
            if !rep.accepted {
                return Err("quaternionic regular verification was not accepted".into());
            }
            Ok(json!({
                "authority_effect": AUTHORITY_EFFECT_NONE,
                "mode": "regular",
                "regular": rep,
                "accepted": rep.accepted,
            }))
        }
        "pairs" => {
            let cross_checks = pkg_dir.join("cross-checks");
            let rep = omega_mub::quaternionic_obstructions::pairs::verify_pairs_archive(
                &kits_dir.join("quaternionic-pairs.zip"),
                Some(&cross_checks),
            )?;
            if !rep.accepted {
                return Err("quaternionic pairs verification was not accepted".into());
            }
            Ok(json!({
                "authority_effect": AUTHORITY_EFFECT_NONE,
                "mode": "pairs",
                "pairs": rep,
                "accepted": rep.accepted,
            }))
        }
        "circles" => {
            let circles = run_quaternionic_circles(&pkg_dir)?;
            Ok(json!({
                "authority_effect": AUTHORITY_EFFECT_NONE,
                "mode": "circles",
                "circles": circles,
                "accepted": true,
            }))
        }
        "all" => {
            let fixed_pair =
                omega_mub::quaternionic_obstructions::fixed_pair::verify_fixed_pair_archive(
                    &kits_dir.join("fixed-pair-v1.4.zip"),
                )?;
            let regular = omega_mub::quaternionic_obstructions::regular::verify_regular_archive(
                &kits_dir.join("quaternionic-regular.zip"),
            )?;
            let cross_checks = pkg_dir.join("cross-checks");
            let pairs = omega_mub::quaternionic_obstructions::pairs::verify_pairs_archive(
                &kits_dir.join("quaternionic-pairs.zip"),
                Some(&cross_checks),
            )?;
            let circles = run_quaternionic_circles(&pkg_dir)?;
            if !(fixed_pair.accepted && regular.accepted && pairs.accepted) {
                return Err(
                    "one or more quaternionic obstruction verifications were not accepted".into(),
                );
            }
            Ok(json!({
                "authority_effect": AUTHORITY_EFFECT_NONE,
                "mode": "all",
                "fixed_pair": fixed_pair,
                "regular": regular,
                "pairs": pairs,
                "circles": circles,
                "accepted": true,
            }))
        }
        other => Err(format!("unknown quaternionic-obstructions mode '{other}'; {usage}")),
    }
}

fn run_quaternionic_v_eq_iu_interval(rest: &[String]) -> Result<Value, String> {
    match rest {
        [] => {
            let rep = omega_mub::quaternionic_obstructions::circles::certify_target_b2_canonical_interval()?;
            if !rep.accepted {
                return Err("canonical v = iu closed-interval certification was not accepted".into());
            }
            Ok(json!(rep))
        }
        [flag] if flag == "--cover" => {
            let rep = omega_mub::quaternionic_obstructions::circles::certify_target_b2_five_subinterval_cover()?;
            if !rep.accepted {
                return Err("five-subinterval v = iu cover certification was not accepted".into());
            }
            Ok(json!(rep))
        }
        [lo_s, hi_s] if !lo_s.starts_with("--") && !hi_s.starts_with("--") => {
            let lo = parse_rational(lo_s)?;
            let hi = parse_rational(hi_s)?;
            if lo >= hi {
                return Err(format!("expected t_lo < t_hi, got {lo} >= {hi}"));
            }
            let rep = omega_mub::quaternionic_obstructions::circles::certify_v_eq_iu_all_four_components(
                &lo,
                &hi,
                &Default::default(),
            )?;
            if !rep.accepted {
                return Err("custom v = iu interval certification was not accepted".into());
            }
            Ok(json!(rep))
        }
        _ => Err(
            "usage: mub_invariant_systems quaternionic-v-eq-iu-interval [--cover | T_LO T_HI]"
                .into(),
        ),
    }
}

fn run_d10_summary(rest: &[String]) -> Result<Value, String> {
    let mut dps: Option<u32> = None;
    let mut run_pslq = false;
    for arg in rest {
        if arg == "--with-pslq" {
            if run_pslq {
                return Err(
                    "duplicate --with-pslq flag; usage: mub_invariant_systems d10-summary [DPS] [--with-pslq]"
                        .into(),
                );
            }
            run_pslq = true;
        } else if arg.starts_with("--") {
            return Err(format!(
                "unknown flag {arg}; usage: mub_invariant_systems d10-summary [DPS] [--with-pslq]"
            ));
        } else {
            if dps.is_some() {
                return Err(
                    "duplicate precision argument; usage: mub_invariant_systems d10-summary [DPS] [--with-pslq]"
                        .into(),
                );
            }
            let parsed = arg
                .parse::<u32>()
                .map_err(|_| format!("invalid decimal precision {arg}"))?;
            dps = Some(parsed);
        }
    }
    let summary = consolidate_d10_summary(dps.unwrap_or(460), run_pslq).map_err(String::from)?;
    Ok(json!(summary))
}

fn replay(args: &[String]) -> Result<Value, String> {
    let Some((job, rest)) = args.split_first() else {
        return Err(usage_text().into());
    };
    match (job.as_str(), rest) {
        ("isolated-wall", rest) => run_isolated_wall(rest),
        ("published-ratios", rest) => run_published_ratios(rest),
        ("t1-center-gram", rest) => run_t1_center_gram(rest),
        ("isolated-locus", rest) => run_isolated_locus(rest),
        ("family-bounds", rest) => run_family_bounds(rest),
        ("quaternionic-obstructions", rest) => run_quaternionic_obstructions(rest),
        ("quaternionic-v-eq-iu-interval", rest) => run_quaternionic_v_eq_iu_interval(rest),
        ("jaswal-appendix-a2", []) => {
            let report = omega_mub::jaswal_appendix_a2::verify_jaswal_appendix_a2_exception3()?;
            if !report.accepted {
                return Err("jaswal-appendix-a2 verification was not accepted".into());
            }
            Ok(json!(report))
        }
        ("exceptional-corners", []) => {
            let report = omega_mub::exceptional_corners::verify_exceptional_corners_800()?;
            if !report.accepted {
                return Err("exceptional-corners verification was not accepted".into());
            }
            Ok(json!(report))
        }
        ("openai-bridge", []) => {
            let report = omega_mub::openai_bridge::verify_openai_finite_bridge()?;
            if !report.accepted {
                return Err("openai-bridge verification was not accepted".into());
            }
            Ok(json!(report))
        }
        ("d10-summary", rest) => run_d10_summary(rest),
        ("product-ceilings", []) => Ok(json!(replay_product_ceilings()?)),
        ("indirect-attainment", []) => Ok(json!(replay_indirect_wall_attainment()?)),
        ("center-locus", []) => {
            let report = omega_mub::center_locus::certify_center_locus(Default::default())?;
            Ok(json!({
                "authority_effect": AUTHORITY_EFFECT_NONE,
                "accepted": report.accepted,
                "kernel_dimension": report.kernel_dimension,
                "jets": report.jets.iter().map(|jet| json!({
                    "prime": jet.prime,
                    "zeta24": jet.zeta24,
                    "radical": jet.radical,
                    "ray_count": jet.ray_count,
                    "rows": jet.rows,
                    "columns": jet.columns,
                    "rank": jet.rank,
                    "minor_determinant": jet.minor_determinant,
                })).collect::<Vec<_>>(),
                "loci": report.loci.iter().map(|locus| json!({
                    "prime": locus.prime,
                    "ray_count": locus.ray_count,
                    "cubic_eval_rank": locus.cubic_eval_rank,
                    "vanishing_cubic_dimension": locus.vanishing_cubic_dimension,
                    "quartic_rank": locus.quartic_rank,
                    "quartic_ambient": locus.quartic_ambient,
                })).collect::<Vec<_>>(),
            }))
        }
        ("frame-potential", []) => {
            let report = omega_mub::frame_potential::certify_frame_potential(Default::default())?;
            Ok(json!({
                "authority_effect": AUTHORITY_EFFECT_NONE,
                "accepted": report.accepted,
                "total": report.total,
                "ideal": report.ideal,
                "defect": report.defect,
                "welch_bound": report.welch_bound,
                "welch_bound_satisfied": report.welch_bound_satisfied,
                "bases_orthonormal": report.bases_orthonormal,
                "nonexistence_established": report.nonexistence_established,
            }))
        }
        ("cube-fibers", []) => {
            Ok(json!(omega_mub::cube_fibers::verify_sixth_root_cube_fibers()?))
        }
        ("quaternionic-quartet", []) => {
            Ok(json!(omega_mub::quaternionic_quartet::verify_quaternionic_quartet()?))
        }
        ("two-circulant", []) => {
            let identities = omega_mub::two_circulant::verify_two_circulant_characters()?;
            let prop_9_12 = omega_mub::two_circulant::verify_prop912_odd_dilation_default()?;
            if !prop_9_12.accepted {
                return Err("Prop. 9.12 odd-dilation verification was not accepted".into());
            }
            Ok(json!({
                "authority_effect": AUTHORITY_EFFECT_NONE,
                "identities": identities,
                "status": "all_laurent_coefficients_cancel",
                "prop_9_12": prop_9_12,
            }))
        }
        ("agreement-margin", [floor, radius, error]) => {
            let floor = parse_rational(floor)?;
            let radius = parse_rational(radius)?;
            let error = parse_rational(error)?;
            let gap = separation_gap(&floor, &radius, &error)?;
            Ok(json!({
                "authority_effect": AUTHORITY_EFFECT_NONE,
                "floor_lower_bound": floor.to_string(),
                "reported_radius": radius.to_string(),
                "calibration_error": error.to_string(),
                "gap": gap.to_string(),
                "status": if gap > BigRational::zero() { "excluded_on_supplied_floor" } else { "inconclusive" },
            }))
        }
        ("attainment", []) => Ok(json!(replay_pinned_wall_attainment()?)),
        ("wall", [evidence]) => Ok(json!(replay_pinned_wall_certificate(Path::new(evidence))?)),
        ("quadrant", []) => {
            let report = cover_pinned_torus(Some(0), 60, 5_000_000)?;
            Ok(json!({
                "authority_effect": AUTHORITY_EFFECT_NONE,
                "coverage": report.coverage.certificate("canonical T0 first-quadrant vector cell"),
                "nodes_examined": report.nodes_examined,
            }))
        }
        ("d10-census", []) => Ok(json!(current_d10_wall_status())),
        ("d10-phase", []) => Ok(json!(replay_d10_phase_a(400)?)),
        ("d10-phase", [digits]) => {
            Ok(json!(replay_d10_phase_a(digits.parse().map_err(|_| "invalid precision")?)?))
        }
        ("manifest", [root]) => {
            Ok(json!(check_invariant_systems_inputs(Path::new(root)).map_err(|error| error.to_string())?))
        }
        ("all", [root]) => {
            Ok(json!(replay_invariant_systems(Path::new(root)).map_err(|error| error.to_string())?))
        }
        _ => Err(usage_text().into()),
    }
}

fn usage_text() -> &'static str {
    "usage: mub_invariant_systems isolated-wall [--psd-dir EVIDENCE_DIR] | published-ratios <EVIDENCE_DIR | --v13-zip V13_ZIP> | t1-center-gram [ZIP_PATH] | isolated-locus [KIT_ZIP] [--q-file PATH | --v13-zip PATH] | family-bounds [--mode boundary|maximum|minimum|all] [KITS_DIR] | quaternionic-obstructions [--mode fixed-pair|regular|pairs|circles|all] [VERIF_PKG_DIR] | quaternionic-v-eq-iu-interval [--cover | T_LO T_HI] | jaswal-appendix-a2 | exceptional-corners | openai-bridge | d10-summary [DPS] [--with-pslq] | center-locus | frame-potential | cube-fibers | quaternionic-quartet | two-circulant | agreement-margin FLOOR RADIUS CALIBRATION | attainment | indirect-attainment | product-ceilings | wall EVIDENCE_DIR | quadrant | d10-census | d10-phase [DIGITS] | manifest EXPERIMENT_ROOT | all EXPERIMENT_ROOT"
}

fn main() -> ExitCode {
    match replay(&std::env::args().skip(1).collect::<Vec<_>>()) {
        Ok(report) => {
            println!("{report:#}");
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}
