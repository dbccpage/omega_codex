//! Artifact manifest and replay target gate for the MUB(6) wall verifier.

use std::fmt;
use std::io::Read;
use std::path::Path;

use serde::Serialize;
use sha2::{Digest, Sha256};

use crate::omega_comparison::apache_verifier::{verify_global_certificate, Verdict};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum ArtifactLane {
    ApacheVerifier,
    D10Extension,
    OmegaNative,
    LiteratureSource,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum ArtifactRole {
    Paper,
    SourceReceipt,
    ExactLowerBoundReceipt,
    ExactUpperBoundReceipt,
    TransportClosureReceipt,
    GlobalCertificateQ,
    GlobalCertificatePsdWitness,
    D10BaselineReceipt,
    D10ExtensionReceipt,
    D10CliffordCensusReceipt,
    D10ExtensionScript,
    D10ExtensionFindings,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct ArtifactSpec {
    pub lane: ArtifactLane,
    pub role: ArtifactRole,
    pub relative_path: &'static str,
    pub sha256: Option<&'static str>,
    pub required_for_global_replay: bool,
    pub obligation: &'static str,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct MissingArtifact {
    pub relative_path: &'static str,
    pub obligation: &'static str,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GlobalCertificateStatus {
    Ready,
    MissingArtifacts(Vec<MissingArtifact>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ManifestCheckError {
    Missing {
        relative_path: &'static str,
    },
    Io {
        relative_path: &'static str,
        message: String,
    },
    HashMismatch {
        relative_path: &'static str,
        expected: &'static str,
        actual: String,
    },
}

#[derive(Debug, thiserror::Error)]
pub enum GlobalCertificateReplayError {
    #[error("global certificate artifacts are missing")]
    MissingArtifacts(Vec<MissingArtifact>),
    #[error("global certificate verification failed: {0}")]
    Verification(String),
}

impl fmt::Display for MissingArtifact {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} ({})", self.relative_path, self.obligation)
    }
}

pub const ARTIFACTS: &[ArtifactSpec] = &[
    ArtifactSpec {
        lane: ArtifactLane::LiteratureSource,
        role: ArtifactRole::Paper,
        relative_path: "kits/isolated-wall/mub6-wall-paper-v1.pdf",
        sha256: Some("d27c9fd1e65b7fb54433302c89e86fe665e7842d40d68c8891a3841a27e91f35"),
        required_for_global_replay: false,
        obligation: "source paper for claim boundary; not executable verifier input",
    },
    ArtifactSpec {
        lane: ArtifactLane::ApacheVerifier,
        role: ArtifactRole::ExactLowerBoundReceipt,
        relative_path: "kits/isolated-wall/evidence/d6-wall-attainment-exact-2026-06-11.json",
        sha256: Some("25f946d57e661a82ba4d32a66c9bcbcd8e9e06e99c3c56b8b2292cb5a5e32648"),
        required_for_global_replay: false,
        obligation: "receipt for exact lower-bound reproduction",
    },
    ArtifactSpec {
        lane: ArtifactLane::ApacheVerifier,
        role: ArtifactRole::ExactUpperBoundReceipt,
        relative_path: "kits/isolated-wall/evidence/global-wall-exact-certificate-2026-06-12.json",
        sha256: Some("0e475441d4fea7c46615d4c4c8ce868e986ff6a1ee5c7928aadaf7c36f9d13c4"),
        required_for_global_replay: false,
        obligation: "receipt for historical exact upper-bound construction",
    },
    ArtifactSpec {
        lane: ArtifactLane::ApacheVerifier,
        role: ArtifactRole::TransportClosureReceipt,
        relative_path: "kits/isolated-wall/evidence/transport-closure-exact-2026-06-12.json",
        sha256: Some("66e1a01320580a72d45c52c005987642757a55e55e9f0cc2a308d6681b73ce17"),
        required_for_global_replay: false,
        obligation: "receipt for deterministic transport-closure construction",
    },
    ArtifactSpec {
        lane: ArtifactLane::ApacheVerifier,
        role: ArtifactRole::SourceReceipt,
        relative_path: "kits/isolated-wall/evidence/verify-global-certificate-run-log-2026-06-12.txt",
        sha256: Some("433faae6aee44d07fe7f425c21c6e79c14404df7f2bffdff8be53ce7e8a23d64"),
        required_for_global_replay: false,
        obligation: "historical upper-bound replay log; not a substitute for local replay",
    },
    ArtifactSpec {
        lane: ArtifactLane::LiteratureSource,
        role: ArtifactRole::D10BaselineReceipt,
        relative_path: "kits/isolated-wall/evidence/d10-wall-closed-form-hunt-2026-06-11.json",
        sha256: Some("0383538036c26c5106aae0be6d202033ae165909f780ca638d32c4365eb08afc"),
        required_for_global_replay: false,
        obligation: "Noah/Invariant Systems d=10 60-digit baseline receipt; comparison source for local extension",
    },
    ArtifactSpec {
        lane: ArtifactLane::D10Extension,
        role: ArtifactRole::D10ExtensionScript,
        relative_path: "code/python/d10/d10_phase_a.py",
        sha256: Some("df768828ab818b5e58ae5924be3fb1f524abcc339bb203506854f1d484f14e97"),
        required_for_global_replay: false,
        obligation: "local d=10 precision/PSLQ extension script over the published canonical triple",
    },
    ArtifactSpec {
        lane: ArtifactLane::D10Extension,
        role: ArtifactRole::D10ExtensionReceipt,
        relative_path: "kits/d10-upgrade/d10_extension/evidence/d10_phase_a_460_20260620.json",
        sha256: Some("83cbb649a8da7d6d18f96be19f8eb99a52dbda282accaaf074253a1a4a01f81b"),
        required_for_global_replay: false,
        obligation: "machine-checkable d=10 Phase A replay receipt at dps=460",
    },
    ArtifactSpec {
        lane: ArtifactLane::D10Extension,
        role: ArtifactRole::D10CliffordCensusReceipt,
        relative_path: "evidence/d10/d10_clifford_census_20260728.json",
        sha256: Some("e826289b47feb59dba8b0e2c5cfb3378080554362fddb90e4ecf3201d9a55206"),
        required_for_global_replay: false,
        obligation: "machine-checkable d=10 Cl(2)xCl(5) Clifford census receipt: 0 nontrivial unitary fixers, 1 antiunitary Z/2 fixer, real fixed-locus dim 10",
    },
    ArtifactSpec {
        lane: ArtifactLane::D10Extension,
        role: ArtifactRole::D10ExtensionScript,
        relative_path: "code/python/d10/d10_full_clifford_census.py",
        sha256: Some("80555923e1acc9fb091f3257cd1dc1339e298bae5ed3d008c0b42cb69107963d"),
        required_for_global_replay: false,
        obligation: "local full Cl(2) tensor Cl(5) stabilizer census for the d=10 maximizer",
    },
    ArtifactSpec {
        lane: ArtifactLane::D10Extension,
        role: ArtifactRole::D10ExtensionScript,
        relative_path: "code/python/d10/d10_census_verify.py",
        sha256: Some("9c962f93fc343ce9bd4cd14f2339fc78c90dd7580fdaf1d9b3247d77e41fc5ae"),
        required_for_global_replay: false,
        obligation: "local high-precision antiunitary-hit verifier before float64 Clifford comparison",
    },
    ArtifactSpec {
        lane: ArtifactLane::D10Extension,
        role: ArtifactRole::D10ExtensionScript,
        relative_path: "code/python/d10/d10_symmetry_characterize.py",
        sha256: Some("17e1e796656ca180a83eca02b6e1ed6aba44c487d64b58aea803ccefe0411a9a"),
        required_for_global_replay: false,
        obligation: "local antiunitary involution and real fixed-locus characterization",
    },
    ArtifactSpec {
        lane: ArtifactLane::D10Extension,
        role: ArtifactRole::D10ExtensionFindings,
        relative_path: "kits/d10-upgrade/d10_extension/FINDINGS.md",
        sha256: Some("dd8cf711e9d40b0f764199a7ef0280c710b2d1cc7a46881c43b580a99f8e2c09"),
        required_for_global_replay: false,
        obligation: "shareable d=10 findings note that states improvements and non-claims",
    },
    ArtifactSpec {
        lane: ArtifactLane::ApacheVerifier,
        role: ArtifactRole::GlobalCertificateQ,
        relative_path: "kits/isolated-wall/evidence/global-wall-certificate-Q-exact.json.gz",
        sha256: None,
        required_for_global_replay: true,
        obligation: "required loaded Q artifact for local exact upper-bound replay",
    },
    ArtifactSpec {
        lane: ArtifactLane::ApacheVerifier,
        role: ArtifactRole::GlobalCertificatePsdWitness,
        relative_path: "kits/isolated-wall/evidence/global-wall-certificate-psd-witness.json",
        sha256: None,
        required_for_global_replay: true,
        obligation: "required PSD witness artifact for local exact upper-bound replay",
    },
];

pub fn manifest() -> &'static [ArtifactSpec] {
    ARTIFACTS
}

pub fn check_manifest_hashes(crate_root: &Path) -> Result<(), ManifestCheckError> {
    for spec in ARTIFACTS.iter().filter(|spec| spec.sha256.is_some()) {
        let path = crate_root.join(spec.relative_path);
        if !path.exists() {
            return Err(ManifestCheckError::Missing {
                relative_path: spec.relative_path,
            });
        }
        let actual = sha256_file(&path).map_err(|message| ManifestCheckError::Io {
            relative_path: spec.relative_path,
            message,
        })?;
        let expected = spec.sha256.expect("filtered above");
        if actual != expected {
            return Err(ManifestCheckError::HashMismatch {
                relative_path: spec.relative_path,
                expected,
                actual,
            });
        }
    }
    Ok(())
}

pub fn global_certificate_target_status(crate_root: &Path) -> GlobalCertificateStatus {
    certificate_status_in(&crate_root.join("kits/isolated-wall/evidence"))
}

fn certificate_status_in(evidence_dir: &Path) -> GlobalCertificateStatus {
    let missing = ARTIFACTS
        .iter()
        .filter(|spec| spec.required_for_global_replay)
        .filter(|spec| {
            let filename = Path::new(spec.relative_path).file_name().expect("manifest file");
            let file = evidence_dir.join(filename);
            !file.is_file() && !(file.extension().is_some_and(|ext| ext == "gz")
                && file.with_extension("").is_file())
        })
        .map(|spec| MissingArtifact {
            relative_path: spec.relative_path,
            obligation: spec.obligation,
        })
        .collect::<Vec<_>>();

    if missing.is_empty() {
        GlobalCertificateStatus::Ready
    } else {
        GlobalCertificateStatus::MissingArtifacts(missing)
    }
}

pub fn verify_global_certificate_from_manifest(
    crate_root: &Path,
) -> Result<Verdict, GlobalCertificateReplayError> {
    verify_global_certificate_in(&crate_root.join("kits/isolated-wall/evidence"))
}

pub fn verify_global_certificate_in(
    evidence_dir: &Path,
) -> Result<Verdict, GlobalCertificateReplayError> {
    if let GlobalCertificateStatus::MissingArtifacts(missing) = certificate_status_in(evidence_dir) {
        return Err(GlobalCertificateReplayError::MissingArtifacts(missing));
    }

    verify_global_certificate(evidence_dir)
        .map_err(GlobalCertificateReplayError::Verification)
}

fn sha256_file(path: &Path) -> Result<String, String> {
    let mut file = std::fs::File::open(path).map_err(|e| e.to_string())?;
    let mut hasher = Sha256::new();
    let mut buf = [0u8; 64 * 1024];
    loop {
        let n = file.read(&mut buf).map_err(|e| e.to_string())?;
        if n == 0 {
            break;
        }
        hasher.update(&buf[..n]);
    }
    Ok(format!("{:x}", hasher.finalize()))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn crate_root() -> std::path::PathBuf {
        super::experiments_root()
    }

    #[test]
    fn checked_manifest_hashes_match_present_receipts() {
        check_manifest_hashes(&crate_root()).expect("checked manifest hashes");
    }

    #[test]
    fn global_certificate_target_is_non_ignored_and_terminalizes_missing_artifacts() {
        match global_certificate_target_status(&crate_root()) {
            GlobalCertificateStatus::Ready => {}
            GlobalCertificateStatus::MissingArtifacts(missing) => {
                assert!(missing.iter().any(|m| m
                    .relative_path
                    .ends_with("global-wall-certificate-Q-exact.json.gz")));
                assert!(missing.iter().any(|m| m
                    .relative_path
                    .ends_with("global-wall-certificate-psd-witness.json")));
            }
        }
    }
}

#[cfg(test)]
fn experiments_root() -> std::path::PathBuf {
    let manifest_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    if let Some(parent) = manifest_dir.parent() {
        if parent.join("kits").is_dir() || parent.join("evidence").is_dir() {
            return parent.to_path_buf();
        }
    }
    for ancestor in manifest_dir.ancestors() {
        let candidate = ancestor.join("atlas/papers/006_quantum_mechanics_and_gravity/006_mub");
        if candidate.join("kits").is_dir() || candidate.join("evidence").is_dir() {
            return candidate;
        }
    }
    manifest_dir.to_path_buf()
}
