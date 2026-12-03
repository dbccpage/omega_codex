//! CLI generator and independent verifier for zero-float `ExactCoverTreeV1` certificates.
//!
//! Strictly enforces zero unsafe code and zero floating-point arithmetic.

#![forbid(unsafe_code)]
#![deny(clippy::float_arithmetic)]

use std::path::PathBuf;
use std::time::Instant;

use mub_n6_cover::cover_tree::{verify_cover_tree, ExactCoverTreeV1, ExactRat};
use mub_n6_cover::dita_torus_global::{
    default_eps_cert, extract_lean_slice, generate_dita_torus_global_cover,
    verify_dita_torus_global_cover, verify_dita_torus_tile_slice,
};

fn usage() -> ! {
    eprintln!(
        "Usage:\n  \
         mub_n6_cover dita-global [--eps-num N --eps-den D] [--out PATH] [--lean-slice-out PATH] [--compact]\n  \
         mub_n6_cover verify-dita <PATH> [--eps-num N --eps-den D] [--slice]"
    );
    std::process::exit(2);
}

fn parse_i64_arg(args: &[String], idx: &mut usize, flag: &str) -> i64 {
    *idx += 1;
    if *idx >= args.len() {
        eprintln!("missing value after {flag}");
        std::process::exit(2);
    }
    args[*idx].parse::<i64>().unwrap_or_else(|e| {
        eprintln!("invalid integer for {flag}: {e}");
        std::process::exit(2);
    })
}

fn parse_path_arg(args: &[String], idx: &mut usize, flag: &str) -> PathBuf {
    *idx += 1;
    if *idx >= args.len() {
        eprintln!("missing value after {flag}");
        std::process::exit(2);
    }
    PathBuf::from(&args[*idx])
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 2 {
        usage();
    }

    match args[1].as_str() {
        "dita-global" => {
            let mut eps_num: Option<i64> = None;
            let mut eps_den: Option<i64> = None;
            let mut out_path = PathBuf::from("fm/lean/MUBN6Full/certs/dita_torus_global_cover.json");
            let mut slice_path = PathBuf::from("fm/lean/MUBN6Full/certs/dita_torus_lean_slice.json");
            let mut compact = false;

            let mut i = 2usize;
            while i < args.len() {
                match args[i].as_str() {
                    "--eps-num" => eps_num = Some(parse_i64_arg(&args, &mut i, "--eps-num")),
                    "--eps-den" => eps_den = Some(parse_i64_arg(&args, &mut i, "--eps-den")),
                    "--out" => out_path = parse_path_arg(&args, &mut i, "--out"),
                    "--lean-slice-out" => {
                        slice_path = parse_path_arg(&args, &mut i, "--lean-slice-out")
                    }
                    "--compact" => compact = true,
                    other => {
                        eprintln!("unknown option {other}");
                        usage();
                    }
                }
                i += 1;
            }

            let eps = match (eps_num, eps_den) {
                (Some(n), Some(d)) => ExactRat::from_i64(n, d).expect("valid eps"),
                (None, None) => default_eps_cert(),
                _ => {
                    eprintln!("--eps-num and --eps-den must both be specified");
                    std::process::exit(2);
                }
            };

            let t_gen = Instant::now();
            let (cert, summary) =
                generate_dita_torus_global_cover(&eps).expect("generate dita global cover");
            let gen_ms = t_gen.elapsed().as_millis();

            let t_ct = Instant::now();
            let _ct_receipt = verify_cover_tree(&cert).expect("verify_cover_tree");
            let ct_ms = t_ct.elapsed().as_millis();

            let t_ver = Instant::now();
            let _ver_summary =
                verify_dita_torus_global_cover(&cert, &eps).expect("verify_dita_torus_global_cover");
            let ver_ms = t_ver.elapsed().as_millis();

            let json = if compact {
                serde_json::to_string(&cert).expect("serialize compact json")
            } else {
                let pretty = cert.to_json_pretty().expect("serialize pretty json");
                // Keep committed JSON comfortably under 10 MB
                if pretty.len() > 10 * 1024 * 1024 {
                    serde_json::to_string(&cert).expect("serialize compact json")
                } else {
                    pretty
                }
            };

            if let Some(parent) = out_path.parent() {
                std::fs::create_dir_all(parent).expect("create certs dir");
            }
            std::fs::write(&out_path, json.as_bytes()).expect("write global cover json");

            let slice = extract_lean_slice(&cert).expect("extract lean slice");
            let slice_summary =
                verify_dita_torus_tile_slice(&slice, &eps).expect("verify lean slice");
            let slice_json = slice.to_json_pretty().expect("serialize slice pretty json");
            if let Some(parent) = slice_path.parent() {
                std::fs::create_dir_all(parent).expect("create slice dir");
            }
            std::fs::write(&slice_path, slice_json.as_bytes()).expect("write lean slice json");

            println!(
                "dita-global OK:\n  \
                 out={}\n  \
                 lean_slice_out={}\n  \
                 eps_cert={}/{}\n  \
                 eps_target_box={}/{}\n  \
                 leaf_count={}\n  \
                 triangle_exterior_count={}\n  \
                 quartet_clique_count={}\n  \
                 max_labels_per_leaf={}\n  \
                 total_labels={}\n  \
                 observed_min_margin={}/{}\n  \
                 sha256_manifest={}\n  \
                 gen_plus_verify_ms={}\n  \
                 verify_cover_tree_ms={}\n  \
                 verify_global_ms={}\n  \
                 global_json_bytes={}\n  \
                 slice_leaf_count={}\n  \
                 slice_quartet_count={}\n  \
                 slice_exterior_count={}\n  \
                 slice_total_labels={}\n  \
                 slice_json_bytes={}",
                out_path.display(),
                slice_path.display(),
                summary.eps_cert.num,
                summary.eps_cert.den,
                summary.eps_target_box.num,
                summary.eps_target_box.den,
                summary.leaf_count,
                summary.triangle_exterior_count,
                summary.quartet_clique_count,
                summary.max_labels_per_leaf,
                summary.total_labels,
                summary.observed_min_margin.num,
                summary.observed_min_margin.den,
                summary.sha256_manifest,
                gen_ms,
                ct_ms,
                ver_ms,
                json.len(),
                slice_summary.leaf_count,
                slice_summary.quartet_clique_count,
                slice_summary.triangle_exterior_count,
                slice_summary.total_labels,
                slice_json.len()
            );
        }
        "verify-dita" => {
            if args.len() < 3 {
                usage();
            }
            let path = PathBuf::from(&args[2]);
            let mut eps_num: Option<i64> = None;
            let mut eps_den: Option<i64> = None;
            let mut is_slice = false;
            let mut i = 3usize;
            while i < args.len() {
                match args[i].as_str() {
                    "--eps-num" => eps_num = Some(parse_i64_arg(&args, &mut i, "--eps-num")),
                    "--eps-den" => eps_den = Some(parse_i64_arg(&args, &mut i, "--eps-den")),
                    "--slice" => is_slice = true,
                    other => {
                        eprintln!("unknown option {other}");
                        usage();
                    }
                }
                i += 1;
            }
            let eps = match (eps_num, eps_den) {
                (Some(n), Some(d)) => ExactRat::from_i64(n, d).expect("valid eps"),
                (None, None) => default_eps_cert(),
                _ => {
                    eprintln!("--eps-num and --eps-den must both be specified");
                    std::process::exit(2);
                }
            };
            let raw = std::fs::read_to_string(&path).expect("read cert file");
            let cert = ExactCoverTreeV1::from_json(&raw).expect("parse ExactCoverTreeV1");
            let t0 = Instant::now();
            let summary = if is_slice {
                verify_dita_torus_tile_slice(&cert, &eps).expect("verify slice")
            } else {
                verify_dita_torus_global_cover(&cert, &eps).expect("verify global")
            };
            let ms = t0.elapsed().as_millis();
            println!(
                "verify-dita OK ({} ms): leaf_count={}, exterior={}, quartet={}, min_margin={}/{}, sha256={}",
                ms,
                summary.leaf_count,
                summary.triangle_exterior_count,
                summary.quartet_clique_count,
                summary.observed_min_margin.num,
                summary.observed_min_margin.den,
                summary.sha256_manifest
            );
        }
        _ => usage(),
    }
}
