use std::path::Path;
use std::process::ExitCode;

use omega_mub::invariant_systems::{check_invariant_systems_inputs, replay_invariant_systems};
use omega_mub::native::exact::mub6_cover::cover_pinned_torus;
use omega_mub::native::exact::mub6_indirect_attainment::{
    replay_indirect_wall_attainment, replay_product_ceilings,
};
use omega_mub::native::exact::mub6_wall_attainment::replay_pinned_wall_attainment;
use omega_mub::native::exact::mub6_wall_certificate::replay_pinned_wall_certificate;
use omega_mub::native::float_check::d10_phase_a::replay_d10_phase_a;
use omega_mub::native::float_check::d10_wall_status::current_d10_wall_status;
use serde_json::{json, Value};

fn replay(args: &[String]) -> Result<Value, String> {
    match args {
        [job] if job == "product-ceilings" => Ok(json!(replay_product_ceilings()?)),
        [job] if job == "indirect-attainment" => Ok(json!(replay_indirect_wall_attainment()?)),
        [job] if job == "attainment" => {
            Ok(json!(replay_pinned_wall_attainment()?))
        }
        [job, evidence] if job == "wall" => {
            Ok(json!(replay_pinned_wall_certificate(Path::new(evidence))?))
        }
        [job] if job == "quadrant" => {
            let report = cover_pinned_torus(Some(0), 60, 5_000_000)?;
            Ok(json!({
                "coverage": report.coverage.certificate("canonical T0 first-quadrant vector cell"),
                "nodes_examined": report.nodes_examined,
            }))
        }
        [job] if job == "d10-census" => Ok(json!(current_d10_wall_status())),
        [job] if job == "d10-phase" => Ok(json!(replay_d10_phase_a(400)?)),
        [job, digits] if job == "d10-phase" => {
            Ok(json!(replay_d10_phase_a(digits.parse().map_err(|_| "invalid precision")?)?))
        }
        [job, root] if job == "manifest" => {
            Ok(json!(check_invariant_systems_inputs(Path::new(root)).map_err(|error| error.to_string())?))
        }
        [job, root] if job == "all" => {
            Ok(json!(replay_invariant_systems(Path::new(root)).map_err(|error| error.to_string())?))
        }
        _ => Err("usage: mub_invariant_systems attainment | indirect-attainment | product-ceilings | wall EVIDENCE_DIR | quadrant | d10-census | d10-phase [DIGITS] | manifest EXPERIMENT_ROOT | all EXPERIMENT_ROOT".into()),
    }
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
