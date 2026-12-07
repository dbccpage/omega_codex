//! Native replay of the June Invariant Systems wall and Omega Phase A evidence.
//! Published inputs are checked by digest and kept in their original locations.

use std::fs::{self, File};
use std::io::{self, Read};
use std::path::{Component, Path, PathBuf};

use engine_number_theory::rational::rq;
use serde::Serialize;
use serde_json::Value;
use sha2::{Digest, Sha256};
use thiserror::Error;

use crate::native::exact::local_transport::{
    check_transport_receipt_at, LocalTransportStatus, LocalTransportSubcertificate,
};
use crate::native::exact::mub6_cover::{cover_pinned_torus, PinnedVectorCover};
use crate::native::exact::mub6_indirect_attainment::{
    replay_indirect_wall_attainment, replay_product_ceilings, IndirectWallAttainment,
    ProductCeilingReplay,
};
use crate::native::exact::mub6_wall_attainment::{replay_pinned_wall_attainment, WallAttainment};
use crate::native::exact::mub6_wall_certificate::{
    replay_pinned_wall_certificate, WallCertificateReplay,
};
use crate::native::float_check::d10_phase_a::{replay_d10_phase_a, D10PhaseAReplay, PslqOutcome};
use crate::native::float_check::d10_wall_status::{
    D10StabilizerStatus, D10WallValueStatus, HIGH_PRECISION_REPLAY_OBLIGATION,
};

const SOURCE_REVISION: &str = "f9b51a1a06efa1282602730abdc34a83fe64ab8a";
const EXPORT: &str = "public-export";
const D10_BASELINE: &str = "public-export/evidence/d10-wall-closed-form-hunt-2026-06-11.json";
const D10_PHASE: &str = "mub_d10_wall/evidence/d10_phase_a_460_20260620.json";
const D10_FINDINGS: &str = "mub_d10_wall/d10_findings_for_noah.md";
const D10_CENSUS: &str = "mub_d10_wall/evidence/d10_clifford_census_20260728.json";
const QUADRANT: &str = "cover_certificates/mub6_quadrant_cell_vector_cover_20260728.json";
const TRANSPORT: &str = "public-export/evidence/transport-closure-exact-2026-06-12.json";

const EXTENSION_FILES: &[(&str, &str)] = &[
    (
        D10_PHASE,
        "3e506a9ded5ce8a9d9375e3c794c1adeea9295234b992404b40e70f2c286fac9",
    ),
    (
        D10_CENSUS,
        "e826289b47feb59dba8b0e2c5cfb3378080554362fddb90e4ecf3201d9a55206",
    ),
    (
        QUADRANT,
        "53976dcfda3f52b3784816bb8efaec2df060ef732c67ed370e956f5fd1e642ca",
    ),
    (
        "mub_d10_wall/d10_phase_a.py",
        "df768828ab818b5e58ae5924be3fb1f524abcc339bb203506854f1d484f14e97",
    ),
    (
        "mub_d10_wall/d10_full_clifford_census.py",
        "80555923e1acc9fb091f3257cd1dc1339e298bae5ed3d008c0b42cb69107963d",
    ),
    (
        "mub_d10_wall/d10_census_verify.py",
        "9c962f93fc343ce9bd4cd14f2339fc78c90dd7580fdaf1d9b3247d77e41fc5ae",
    ),
    (
        "mub_d10_wall/d10_symmetry_characterize.py",
        "17e1e796656ca180a83eca02b6e1ed6aba44c487d64b58aea803ccefe0411a9a",
    ),
    (
        D10_FINDINGS,
        "dd8cf711e9d40b0f764199a7ef0280c710b2d1cc7a46881c43b580a99f8e2c09",
    ),
];

#[derive(Debug, Error)]
pub enum ReplayError {
    #[error("cannot read {path}: {source}")]
    Read { path: String, source: io::Error },
    #[error("SHA-256 mismatch for {0}")]
    Digest(String),
    #[error("{0}")]
    Check(String),
}

fn read_error(path: &Path, source: io::Error) -> ReplayError {
    ReplayError::Read {
        path: path.display().to_string(),
        source,
    }
}

impl ReplayError {
    pub fn is_missing(&self) -> bool {
        matches!(self, Self::Read { source, .. } if source.kind() == io::ErrorKind::NotFound)
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct InputManifestReplay {
    pub source_revision: &'static str,
    pub published_files: usize,
    pub extension_files: usize,
}

fn check_digest(path: &Path, expected: &str) -> Result<(), ReplayError> {
    let mut file = File::open(path).map_err(|error| read_error(path, error))?;
    let mut hasher = Sha256::new();
    let mut buffer = [0; 64 * 1024];
    loop {
        let n = file
            .read(&mut buffer)
            .map_err(|error| read_error(path, error))?;
        if n == 0 {
            break;
        }
        hasher.update(&buffer[..n]);
    }
    if format!("{:x}", hasher.finalize()) == expected {
        return Ok(());
    }
    // The two pinned checkouts contain different line endings. Recovery is
    // accepted only when the transformed text has the original digest.
    let text_file = matches!(
        path.extension().and_then(|ext| ext.to_str()),
        Some("md" | "txt" | "py" | "json" | "lean")
    ) || matches!(
        path.file_name().and_then(|name| name.to_str()),
        Some("Makefile" | "lean-toolchain")
    );
    if text_file {
        let text = fs::read_to_string(path).map_err(|error| read_error(path, error))?;
        let lf = text.replace("\r\n", "\n");
        for version in [&lf, &lf.replace('\n', "\r\n")] {
            if format!("{:x}", Sha256::digest(version.as_bytes())) == expected {
                return Ok(());
            }
        }
    }
    Err(ReplayError::Digest(path.display().to_string()))
}

// Current checkouts store the repeated inputs in the July packet. Older
// standalone roots expose the original paths only.
fn extension_path(root: &Path, relative: &str) -> PathBuf {
    if root.join("kits/isolated-wall").is_dir() {
        let path = Path::new(relative);
        if let Ok(member) = path.strip_prefix(EXPORT) {
            return root.join("kits/isolated-wall").join(member);
        }
        match relative {
            D10_PHASE => return root.join("kits/d10-upgrade/d10_extension/evidence/d10_phase_a_460_20260620.json"),
            D10_FINDINGS => return root.join("kits/d10-upgrade/d10_extension/FINDINGS.md"),
            D10_CENSUS => return root.join("evidence/d10/d10_clifford_census_20260728.json"),
            QUADRANT => return root.join("evidence/t0/mub6_quadrant_cell_vector_cover_20260728.json"),
            _ => {}
        }
        if let Ok(member) = path.strip_prefix("mub_d10_wall") {
            return root.join("code/python/d10").join(member);
        }
    }
    let member = match relative {
        D10_PHASE => "evidence/d10_phase_a_460_20260620.json",
        D10_FINDINGS => "FINDINGS.md",
        _ => return root.join(relative),
    };
    let packet = root.join("mub_d10_wall/share/mub6_wall_upgrade_20260724/d10_extension");
    if packet.is_dir() {
        packet.join(member)
    } else {
        root.join(relative)
    }
}

/// Verify the bytes of the published export and the extension's inputs.
pub fn check_invariant_systems_inputs(root: &Path) -> Result<InputManifestReplay, ReplayError> {
    let export = extension_path(root, EXPORT);
    let manifest = export.join("SHA256SUMS");
    check_digest(
        &manifest,
        "5ef658f0ddca3033176123c1947911e35d5a9d9078dbc5a3db2655e3147e8426",
    )?;
    let text = fs::read_to_string(&manifest).map_err(|error| read_error(&manifest, error))?;
    let mut published_files = 0;
    for entry in text.lines() {
        let (digest, name) = entry
            .split_once("  ")
            .ok_or_else(|| ReplayError::Check("malformed SHA256SUMS entry".into()))?;
        let path = Path::new(name);
        if path
            .components()
            .any(|part| !matches!(part, Component::Normal(_)))
        {
            return Err(ReplayError::Check("unexpected path in SHA256SUMS".into()));
        }
        check_digest(&export.join(path), digest)?;
        published_files += 1;
    }
    for &(path, digest) in EXTENSION_FILES {
        check_digest(&extension_path(root, path), digest)?;
    }
    Ok(InputManifestReplay {
        source_revision: SOURCE_REVISION,
        published_files,
        extension_files: EXTENSION_FILES.len(),
    })
}

fn read_json(root: &Path, relative: &str) -> Result<Value, ReplayError> {
    let path = extension_path(root, relative);
    let file = File::open(&path).map_err(|error| read_error(&path, error))?;
    serde_json::from_reader(file)
        .map_err(|error| ReplayError::Check(format!("{relative}: {error}")))
}

fn compare_cover(root: &Path, cover: &PinnedVectorCover) -> Result<(), ReplayError> {
    let reference = read_json(root, QUADRANT)?;
    let coverage = &cover.coverage;
    let margin = coverage
        .min_gap
        .as_ref()
        .ok_or_else(|| ReplayError::Check("quadrant cover has no lower bound".into()))?
        * rq(5, 6);
    let agrees = reference["nodes_examined"].as_u64() == Some(cover.nodes_examined)
        && reference["certified"].as_u64() == Some(coverage.certified as u64)
        && reference["off_torus"].as_u64() == Some(coverage.off_torus as u64)
        && reference["uncertified"].as_u64() == Some(coverage.uncertified.len() as u64)
        && reference["max_depth_reached"].as_u64() == Some(u64::from(coverage.max_depth_used))
        && coverage.is_complete()
        && margin >= rq(5_721_009, 1_000_000_000_000)
        && margin < rq(5_721_010, 1_000_000_000_000);
    if !agrees {
        return Err(ReplayError::Check(
            "native vector cover differs from the quadrant receipt".into(),
        ));
    }
    Ok(())
}

fn compare_d10(root: &Path, phase: &D10PhaseAReplay) -> Result<(), ReplayError> {
    let census = &phase.polished_ray_census;
    let baseline = read_json(root, D10_BASELINE)?;
    let phase_reference = read_json(root, D10_PHASE)?;
    let census_reference = read_json(root, D10_CENSUS)?;
    let phase_fields = [
        ("W_120", &phase.wall),
        ("mu_120", &phase.multiplier),
        ("lam_plus_80", &phase.schmidt_plus),
        ("lam_minus_80", &phase.schmidt_minus),
        ("schmidt_det_80", &phase.schmidt_determinant),
        ("schmidt_disc_80", &phase.schmidt_discriminant),
    ];
    let same_values = phase_reference["dps"].as_u64()
        == Some(u64::from(phase.working_decimal_digits))
        && phase_fields
            .iter()
            .all(|(key, actual)| phase_reference[*key].as_str() == Some(actual));
    let reference_searches = phase_reference["pslq_hits"]
        .as_object()
        .ok_or_else(|| ReplayError::Check("missing Phase A search inventory".into()))?;
    let same_searches = reference_searches.len() == phase.searches.len()
        && phase.searches.iter().all(|(target, searches)| {
            reference_searches
                .get(*target)
                .and_then(Value::as_object)
                .is_some_and(|reference| {
                    reference.len() == searches.len()
                        && searches.iter().all(|(name, outcome)| {
                            reference.get(name).is_some_and(Value::is_null)
                                && matches!(
                                    outcome,
                                    PslqOutcome::CoefficientLimit | PslqOutcome::IterationLimit
                                )
                        })
                })
        });
    let same_census = census.value_status == D10WallValueStatus::CriticalValueReproduced
        && census.stabilizer_status == D10StabilizerStatus::Z2AntiunitaryInvolution
        && census_reference["tolerance"].as_f64() == Some(phase.fixer_alignment_tolerance)
        && census_reference["group_orders"]["total"].as_u64()
            == Some(census.single_qudit_clifford_elements as u64)
        && census_reference["nontrivial_unitary_fixers"].as_u64()
            == Some(census.nontrivial_unitary_fixers as u64)
        && census_reference["antiunitary_fixers"].as_u64()
            == Some(census.antiunitary_fixers as u64)
        && census_reference["survivors"][0]["real_fixed_locus_dim"].as_u64()
            == Some(census.real_fixed_locus_dimension as u64);
    let baseline_value = baseline
        .pointer("/mp_stage/wall_value_50")
        .and_then(Value::as_str)
        .ok_or_else(|| ReplayError::Check("missing June d=10 baseline value".into()))?;
    if !(same_values && same_searches && same_census && phase.wall.starts_with(baseline_value)) {
        return Err(ReplayError::Check(format!(
            "d=10 reference comparison failed (values {same_values}, searches {same_searches}, census {same_census})"
        )));
    }
    Ok(())
}

#[derive(Debug, Serialize)]
pub struct InvariantSystemsReplay {
    pub manifest: InputManifestReplay,
    pub attainment: WallAttainment,
    pub indirect_attainment: IndirectWallAttainment,
    pub product_ceilings: ProductCeilingReplay,
    pub wall: WallCertificateReplay,
    pub transport: LocalTransportSubcertificate,
    pub quadrant: crate::native::exact::mub6_cover_run::CoverCertificate,
    pub quadrant_nodes_examined: u64,
    pub d10_phase: D10PhaseAReplay,
}

/// Replay the pinned wall, quadrant and d=10 Phase A and compare their results
/// to the published inputs. Transport is checked through its archived receipt.
pub fn replay_invariant_systems(root: &Path) -> Result<InvariantSystemsReplay, ReplayError> {
    let manifest = check_invariant_systems_inputs(root)?;
    let attainment =
        replay_pinned_wall_attainment().map_err(|error| ReplayError::Check(error.into()))?;
    let indirect_attainment =
        replay_indirect_wall_attainment().map_err(|error| ReplayError::Check(error.into()))?;
    let product_ceilings =
        replay_product_ceilings().map_err(|error| ReplayError::Check(error.into()))?;
    let transport = check_transport_receipt_at(&extension_path(root, TRANSPORT));
    if transport.status != LocalTransportStatus::ReceiptChecked {
        return Err(ReplayError::Check(format!(
            "transport receipt: {:?}",
            transport.error
        )));
    }
    let quadrant = cover_pinned_torus(Some(0), 60, 5_000_000)
        .map_err(|error| ReplayError::Check(error.into()))?;
    compare_cover(root, &quadrant)?;
    let mut d10_phase =
        replay_d10_phase_a(460).map_err(|error| ReplayError::Check(error.into()))?;
    compare_d10(root, &d10_phase)?;
    let census = &mut d10_phase.polished_ray_census;
    census
        .missing_obligations
        .retain(|entry| entry != HIGH_PRECISION_REPLAY_OBLIGATION);
    census.discharged_obligations.push(
        "Native 460-digit Phase A reproduced the recorded values and 77 bounded search results"
            .into(),
    );
    let wall = replay_pinned_wall_certificate(&extension_path(root, EXPORT).join("evidence"))
        .map_err(ReplayError::Check)?;
    if wall.weakest_margin_row != 23 || !wall.published_margin_bracket_reproduced {
        return Err(ReplayError::Check(
            "published Gram margin comparison failed".into(),
        ));
    }
    Ok(InvariantSystemsReplay {
        manifest,
        attainment,
        indirect_attainment,
        product_ceilings,
        wall,
        transport,
        quadrant: quadrant
            .coverage
            .certificate("canonical T0 first-quadrant vector cell"),
        quadrant_nodes_examined: quadrant.nodes_examined,
        d10_phase,
    })
}
