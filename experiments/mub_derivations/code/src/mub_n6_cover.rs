//! CLI generator and independent verifier for zero-float `ExactCoverTreeV1` certificates.
//!
//! Strictly enforces zero unsafe code and zero floating-point arithmetic.

#![forbid(unsafe_code)]
#![deny(clippy::float_arithmetic)]

use std::error::Error;
use std::fs::{self, OpenOptions};
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;

use omega_mub::n6_cover::cover_tree::{ExactCoverTreeV1, ExactRat};
use omega_mub::n6_cover::dita_torus_global::{
    default_eps_cert, extract_lean_slice, generate_dita_torus_global_cover,
    verify_dita_torus_global_cover, verify_dita_torus_tile_slice,
};
use omega_mub::n6_cover::dita_witness::verify_dita_witnesses;
use sha2::{Digest, Sha256};

fn usage() -> ! {
    eprintln!(
        "Usage:\n  \
         mub_n6_cover dita-global [--eps-num N --eps-den D] [--out PATH] [--lean-slice-out PATH] [--compact]\n  \
         mub_n6_cover verify-dita <PATH> [--eps-num N --eps-den D] [--slice]\n  \
         mub_n6_cover verify-dita-witness <PATH>"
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

fn collar(num: Option<i64>, den: Option<i64>) -> Result<ExactRat, Box<dyn Error>> {
    match (num, den) {
        (Some(n), Some(d)) => Ok(ExactRat::from_i64(n, d)?),
        (None, None) => Ok(default_eps_cert()),
        _ => Err("--eps-num and --eps-den must both be specified".into()),
    }
}

// Resolve directory aliases even for a new output file.
fn output_path(path: &Path) -> io::Result<PathBuf> {
    let name = path
        .file_name()
        .ok_or_else(|| io::Error::other("output needs a file name"))?;
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    fs::create_dir_all(parent)?;
    let resolved = fs::canonicalize(parent)?.join(name);
    match fs::metadata(&resolved) {
        Ok(meta) if !meta.is_file() => Err(io::Error::other(format!(
            "{} is not a regular file",
            path.display()
        ))),
        Ok(_) => fs::canonicalize(resolved),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(resolved),
        Err(e) => Err(e),
    }
}

// A failed write must preserve an earlier complete certificate at this path.
fn write_certificate(path: &Path, data: &[u8]) -> io::Result<()> {
    for attempt in 0.. {
        let tmp = path.with_file_name(format!(".mub-cover-{}-{attempt}.tmp", std::process::id()));
        let mut file = match OpenOptions::new().write(true).create_new(true).open(&tmp) {
            Ok(file) => file,
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(e),
        };
        let result = file.write_all(data).and_then(|()| file.sync_all());
        drop(file);
        let result = result.and_then(|()| fs::rename(&tmp, path));
        if result.is_err() {
            let _ = fs::remove_file(&tmp);
        }
        return result;
    }
    unreachable!()
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("mub_n6_cover: {error}");
            ExitCode::FAILURE
        }
    }
}

fn run() -> Result<(), Box<dyn Error>> {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 2 {
        usage();
    }

    match args[1].as_str() {
        "dita-global" => {
            let mut eps_num: Option<i64> = None;
            let mut eps_den: Option<i64> = None;
            let directory = omega_mub::n6_cover::artifact_directory(&std::env::current_dir()?);
            let mut out_path = directory.join("dita_torus_global_cover.json");
            let mut slice_path = directory.join("dita_torus_lean_slice.json");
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

            let eps = collar(eps_num, eps_den)?;

            let out_path = output_path(&out_path)?;
            let slice_path = output_path(&slice_path)?;
            if out_path == slice_path {
                return Err(
                    "the full certificate and Lean slice need distinct output paths".into(),
                );
            }

            let t_gen = Instant::now();
            let (cert, summary) = generate_dita_torus_global_cover(&eps)?;
            let gen_ms = t_gen.elapsed().as_millis();

            let json = if compact {
                serde_json::to_string(&cert)?
            } else {
                let pretty = cert.to_json_pretty()?;
                // Keep committed JSON comfortably under 10 MB
                if pretty.len() > 10 * 1024 * 1024 {
                    serde_json::to_string(&cert)?
                } else {
                    pretty
                }
            };

            let slice = extract_lean_slice(&cert)?;
            let slice_summary = verify_dita_torus_tile_slice(&slice, &eps)?;
            let slice_json = slice.to_json_pretty()?;
            write_certificate(&out_path, json.as_bytes())?;
            write_certificate(&slice_path, slice_json.as_bytes())?;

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
            let eps = collar(eps_num, eps_den)?;
            let raw = fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
            let cert = ExactCoverTreeV1::from_json(&raw)?;
            let t0 = Instant::now();
            let summary = if is_slice {
                verify_dita_torus_tile_slice(&cert, &eps)?
            } else {
                verify_dita_torus_global_cover(&cert, &eps)?
            };
            let ms = t0.elapsed().as_millis();
            println!(
                "verify-dita {} OK ({} ms): eps_cert={}/{}, leaf_count={}, exterior={}, quartet={}, min_margin={}/{}, sha256={}",
                if is_slice { "tile" } else { "global" },
                ms,
                summary.eps_cert.num,
                summary.eps_cert.den,
                summary.leaf_count,
                summary.triangle_exterior_count,
                summary.quartet_clique_count,
                summary.observed_min_margin.num,
                summary.observed_min_margin.den,
                summary.sha256_manifest
            );
        }
        "verify-dita-witness" => {
            if args.len() != 3 {
                usage();
            }
            let raw = fs::read_to_string(&args[2])?;
            let input_sha256 = format!("{:x}", Sha256::digest(raw.as_bytes()));
            let cert = ExactCoverTreeV1::from_json(&raw)?;
            let start = Instant::now();
            let witness = verify_dita_witnesses(&cert)?;
            println!(
                "verify-dita-witness labels OK ({} ms): active={}, exterior={}, label_pairs={}, omitted_unbiased={}, min_gap={}/{}, input_sha256={input_sha256}",
                start.elapsed().as_millis(),
                witness.active_tiles(),
                witness.exterior_tiles,
                witness.label_pairs,
                witness.omitted_unbiased,
                witness.minimum_gap.num,
                witness.minimum_gap.den,
            );
        }
        _ => usage(),
    }
    Ok(())
}
