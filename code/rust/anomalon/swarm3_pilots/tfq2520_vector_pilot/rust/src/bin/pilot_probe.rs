#![forbid(unsafe_code)]

use std::env;
use std::process::ExitCode;

use tfq2520_observer_presheaf_pilot::{
    caru10_model, caru_allowed_cells, caru_literal_sec4_buggy_witness, caru_witness_for, BellCtx,
};

fn main() -> ExitCode {
    let mode = env::args().nth(1).unwrap_or_else(|| "round2-verified".to_string());
    let caru = caru10_model();

    match mode.as_str() {
        "round1-naive" => {
            // Defect 1: LIB-001079 Section 4 literal subscript puts (1,0) into A1B1
            let buggy = caru_literal_sec4_buggy_witness();
            let sub_err = caru.check_fz_family(BellCtx::A1B1, (0, 0), &buggy);

            // Defect 2: All 22 local sections extend in F_Z S and F_Z2 S, yet global support is empty
            let all_22_silent = caru_allowed_cells().iter().all(|&(c0, x0, y0)| {
                caru_witness_for(c0, x0, y0)
                    .map(|w| {
                        caru.check_fz_family(c0, (x0, y0), &w).is_ok()
                            && caru.check_fz2_family(c0, (x0, y0), &w).is_ok()
                    })
                    .unwrap_or(false)
            });
            let globals = caru.global_support();
            let dual = caru.zero_cost_dual_lp_certificate();

            eprintln!(
                "COUNTEREXAMPLE_REPRODUCED: sec4_literal_check={sub_err:?}; \
                 all_22_fz_fz2_silent={all_22_silent}; global_support_len={}; \
                 no_signalling={}; dual_lp_dot={:?}",
                globals.len(),
                caru.is_no_signalling().unwrap(),
                dual.as_ref().map(|d| (d.objective_dot_e, d.min_column_dot)),
            );
            ExitCode::from(1)
        }
        "round2-verified" => {
            let cells = caru_allowed_cells();
            for &(c0, x0, y0) in &cells {
                let w = caru_witness_for(c0, x0, y0).expect("witness missing");
                caru.check_fz_family(c0, (x0, y0), &w).expect("FZ check failed");
                caru.check_fz2_family(c0, (x0, y0), &w).expect("FZ2 check failed");
            }
            let cert = caru.zero_cost_dual_lp_certificate().expect("dual LP cert failed");
            println!(
                "VERIFIED_SLICE: cells={} globals={} no_signalling={} dual_obj={}/{} min_col={}/{}",
                cells.len(),
                caru.global_support().len(),
                caru.is_no_signalling().unwrap(),
                cert.objective_dot_e.num,
                cert.objective_dot_e.den,
                cert.min_column_dot.num,
                cert.min_column_dot.den,
            );
            ExitCode::SUCCESS
        }
        other => {
            eprintln!("UNKNOWN_MODE: {other}");
            ExitCode::from(2)
        }
    }
}
