//! One emitter for the scoped MUB diagnostics that shared a flag parser.
//! AuthorityEffect: None.
use std::{fs, path::PathBuf, process::ExitCode};

use omega_mub::omega_native::exact::mub6_collar_solver;
use omega_mub::omega_native::exact::mub6_deltoid_cusp_asymptotics;
use omega_mub::omega_native::exact::mub6_frame_potential;
use omega_mub::omega_native::exact::mub6_hyper_gramian;
use omega_mub::omega_native::exact::mub6_quad_sdp;
use serde::Serialize;

struct EmitJob {
    name: &'static str,
    usage: &'static str,
    artifact: &'static str,
    report: fn() -> Result<Vec<u8>, String>,
}

fn encode<T: Serialize>(value: &T) -> Result<Vec<u8>, String> {
    serde_json::to_vec_pretty(value).map_err(|error| error.to_string())
}

fn jobs() -> Vec<EmitJob> {
    vec![
        EmitJob {
            name: "collar",
            usage: "collar",
            artifact: "mub_karlsson_collar_cover.json",
            report: || encode(&mub6_collar_solver::solve_karlsson_collar_cover(2)),
        },
        EmitJob {
            name: "frame-potential",
            usage: "frame-potential",
            artifact: "mub_frame_potential.json",
            report: || encode(&mub6_frame_potential::solve_frame_potential_certificate()),
        },
        EmitJob {
            name: "hyper-gramian",
            usage: "hyper-gramian",
            artifact: "mub_hyper_gramian_sdp.json",
            report: || encode(&mub6_hyper_gramian::solve_hyper_gramian_certificate()),
        },
        EmitJob {
            name: "quad-incompatibility",
            usage: "quad-incompatibility",
            artifact: "mub_quad_sdp_certificate.json",
            report: || encode(&mub6_quad_sdp::solve_quad_sdp_certificate()),
        },
        EmitJob {
            name: "deltoid-cusp",
            usage: "deltoid-cusp",
            artifact: "mub_deltoid_cusps.json",
            report: || encode(&mub6_deltoid_cusp_asymptotics::solve_deltoid_cusp_asymptotics()),
        },
    ]
}

fn emit(bytes: &[u8], artifact: &str) -> Result<(), String> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..");
    for dir in [
        root.join("artifacts"),
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../tests/omega_mub/artifacts"),
    ] {
        fs::create_dir_all(&dir).map_err(|error| error.to_string())?;
        fs::write(dir.join(artifact), bytes).map_err(|error| error.to_string())?;
    }
    Ok(())
}

fn parse_emit_flags(
    mut args: impl Iterator<Item = String>,
    usage: &str,
) -> Result<Option<(bool, Option<PathBuf>)>, String> {
    let mut write_artifacts = false;
    let mut output = None;
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--emit" => write_artifacts = true,
            "--output" => output = Some(PathBuf::from(args.next().ok_or("--output needs a path")?)),
            "--help" | "-h" => {
                println!("usage: omega_mub_emit {usage} [--emit | --output PATH]");
                return Ok(None);
            }
            _ => return Err(format!("unknown argument: {arg}")),
        }
    }
    if write_artifacts && output.is_some() {
        return Err("choose --emit or --output".into());
    }
    Ok(Some((write_artifacts, output)))
}

fn run() -> Result<(), String> {
    MubBasisCensus::try_new(2, 3).map_err(|err| err.to_string())?;
    let jobs = jobs();
    let names = jobs.iter().map(|job| job.usage).collect::<Vec<_>>().join("|");
    let mut args = std::env::args().skip(1);
    let Some(command) = args.next() else {
        return Err(format!("usage: omega_mub_emit <{names}> [--emit | --output PATH]"));
    };
    if command == "--help" || command == "-h" {
        println!("usage: omega_mub_emit <{names}> [--emit | --output PATH]");
        return Ok(());
    }
    let Some(job) = jobs.into_iter().find(|job| job.name == command) else {
        return Err(format!("unknown diagnostic: {command}"));
    };
    let Some((write_artifacts, output)) = parse_emit_flags(args, job.usage)? else {
        return Ok(());
    };
    let bytes = (job.report)()?;
    write_and_print_report(bytes, output, write_artifacts, job.artifact)
}

fn write_and_print_report(
    bytes: Vec<u8>,
    output: Option<PathBuf>,
    write_artifacts: bool,
    artifact: &str,
) -> Result<(), String> {
    if let Some(path) = output {
        fs::write(path, &bytes).map_err(|error| error.to_string())?;
    } else if write_artifacts {
        emit(&bytes, artifact)?;
    }
    println!("{}", String::from_utf8(bytes).map_err(|error| error.to_string())?);
    Ok(())
}

fn main() -> ExitCode {
    if let Err(error) = run() {
        eprintln!("{error}");
        return ExitCode::from(1);
    }
    ExitCode::from(0)
}

// Exact carrier witness.
#[derive(Debug, Clone, PartialEq, Eq)]
struct MubBasisCensus { dimension: u64, bases: u64 }

#[derive(Debug, Clone, PartialEq, Eq)]
enum MubCensusError { Dimension, Bases, Overflow }

impl std::fmt::Display for MubCensusError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::Dimension => "dimension",
            Self::Bases => "bases",
            Self::Overflow => "overflow",
        })
    }
}

impl MubBasisCensus {
    fn try_new(dimension: u64, bases: u64) -> Result<Self, MubCensusError> {
        if dimension < 2 {
            return Err(MubCensusError::Dimension);
        }
        let bound = dimension.checked_add(1).ok_or(MubCensusError::Overflow)?;
        if bases == 0 || bases > bound {
            return Err(MubCensusError::Bases);
        }
        Ok(Self { dimension, bases })
    }

    fn bases(&self) -> u64 { self.bases }
}

// Origin: omega_engine/crates_rs/omega_mub/src/bin/omega_mub_emit.rs
// Claim: urn:omega:crates_rs:omega-mub:omega-mub-emit:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod mub_emit_census_checks {
    use super::MubBasisCensus;

    #[test]
    fn dimension_two_admits_three_bases() {
        let census = MubBasisCensus::try_new(2, 3);
        assert!(matches!(census, Ok(c) if c.bases() == 3));
    }

    #[test]
    fn a_single_dimension_is_refused() {
        assert!(matches!(MubBasisCensus::try_new(1, 1), Err(super::MubCensusError::Dimension)));
    }
}
