use std::path::Path;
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
use omega_mub::native::float_check::d10_wall_status::current_d10_wall_status;
use serde_json::{json, Value};

fn replay(args: &[String]) -> Result<Value, String> {
    match args {
        [job] if job == "product-ceilings" => Ok(json!(replay_product_ceilings()?)),
        [job] if job == "indirect-attainment" => Ok(json!(replay_indirect_wall_attainment()?)),
        [job] if job == "center-locus" => {
            let report = omega_mub::center_locus::certify_center_locus(Default::default())?;
            Ok(json!({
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
        [job] if job == "frame-potential" => {
            let report = omega_mub::frame_potential::certify_frame_potential(Default::default())?;
            Ok(json!({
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
        [job] if job == "cube-fibers" => {
            Ok(json!(omega_mub::cube_fibers::verify_sixth_root_cube_fibers()?))
        }
        [job] if job == "quaternionic-quartet" => {
            Ok(json!(omega_mub::quaternionic_quartet::verify_quaternionic_quartet()?))
        }
        [job] if job == "two-circulant" => {
            let identities = omega_mub::two_circulant::verify_two_circulant_characters()?;
            Ok(json!({ "identities": identities, "status": "all_laurent_coefficients_cancel" }))
        }
        [job, floor, radius, error] if job == "agreement-margin" => {
            let rational = |value: &str| {
                value.parse::<BigRational>().map_err(|_| format!("invalid rational {value} (use an integer or n/d)"))
            };
            let floor = rational(floor)?;
            let radius = rational(radius)?;
            let error = rational(error)?;
            let gap = separation_gap(&floor, &radius, &error)?;
            Ok(json!({
                "floor_lower_bound": floor.to_string(),
                "reported_radius": radius.to_string(),
                "calibration_error": error.to_string(),
                "gap": gap.to_string(),
                "status": if gap > BigRational::zero() { "excluded_on_supplied_floor" } else { "inconclusive" },
            }))
        }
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
        _ => Err("usage: mub_invariant_systems center-locus | frame-potential | cube-fibers | quaternionic-quartet | two-circulant | agreement-margin FLOOR RADIUS CALIBRATION | attainment | indirect-attainment | product-ceilings | wall EVIDENCE_DIR | quadrant | d10-census | d10-phase [DIGITS] | manifest EXPERIMENT_ROOT | all EXPERIMENT_ROOT".into()),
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
