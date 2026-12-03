// SPDX-License-Identifier: Apache-2.0
//! Run an exact finite-cover exclusion certificate and write it as JSON.
//!
//! Usage:
//!   mub_cover [--region full|quadrant] [--depth N] [--nodes N] [--out FILE]
//!
//! The certificate is local and vector-level: it says no fourth mutually
//! unbiased VECTOR exists for the canonical triple inside the covered region.
//! It says nothing about a fourth mutually unbiased basis and nothing about
//! whether MUB(6) = 3.

use std::time::Instant;

use mub::exact::interval::Interval;
use mub::finite_cover::{
    canonical_triple, cover_region, full_region, verify_triple_exact, TripleEnclosure, VectorBox,
};
use num_rational::BigRational;

/// The first-quadrant cell: every free coordinate restricted to `x >= 0, y >= 0`
/// (one quarter of each circle, so `1/1024` of the gauge-fixed 5-torus).
fn quadrant_region(prec: u32) -> VectorBox {
    let mut b = full_region(prec);
    let zero = BigRational::from_integer(0.into());
    let bound = BigRational::new(41.into(), 100.into());
    for k in 1..6 {
        b[2 * k] = Interval::new(zero.clone(), bound.clone());
        b[2 * k + 1] = Interval::new(zero.clone(), bound.clone());
    }
    b
}

/// One sign-cell of the gauge-fixed torus: for each free coordinate `k`, choose
/// a closed quadrant of its disc (`q & 1` flips the real half, `q & 2` the
/// imaginary half). Ranging `q` over `4^5` cells covers the whole torus — the
/// closed quadrants overlap on the axes, which is fine for a cover.
fn sign_cell_region(prec: u32, mut code: u32) -> VectorBox {
    let mut b = full_region(prec);
    let zero = BigRational::from_integer(0.into());
    let bound = BigRational::new(41.into(), 100.into());
    for k in 1..6 {
        let q = code % 4;
        code /= 4;
        let (xlo, xhi) = if q & 1 == 0 {
            (zero.clone(), bound.clone())
        } else {
            (-bound.clone(), zero.clone())
        };
        let (ylo, yhi) = if q & 2 == 0 {
            (zero.clone(), bound.clone())
        } else {
            (-bound.clone(), zero.clone())
        };
        b[2 * k] = Interval::new(xlo, xhi);
        b[2 * k + 1] = Interval::new(ylo, yhi);
    }
    b
}

fn arg(name: &str, default: &str) -> String {
    let args: Vec<String> = std::env::args().collect();
    args.iter()
        .position(|a| a == name)
        .and_then(|i| args.get(i + 1).cloned())
        .unwrap_or_else(|| default.to_string())
}

fn main() {
    let region_name = arg("--region", "quadrant");
    let depth: u32 = arg("--depth", "40").parse().expect("--depth");
    let nodes: u64 = arg("--nodes", "2000000").parse().expect("--nodes");
    let out = arg("--out", "");
    let prec: u32 = 40;

    println!("verifying the canonical triple is exactly mutually unbiased ...");
    verify_triple_exact().expect("canonical triple must be exactly MU");
    let t = canonical_triple();
    println!(
        "  ok: {} bases x {} columns, exact over Q(zeta_24)",
        t.len(),
        t[0].len()
    );

    println!("covering region '{region_name}' (depth<={depth}, nodes<={nodes}) ...");
    let enc = TripleEnclosure::new(prec);
    let start = Instant::now();

    let mut report = if region_name == "cells" {
        // The whole gauge-fixed torus, decomposed into its 4^5 closed sign
        // cells. Their union is the torus, so if every cell completes the torus
        // is completely covered.
        const N_CELLS: u32 = 1024;
        // `--from`/`--to` shard the (independent) cells across worker processes;
        // the union of the shards is the whole torus.
        let from: u32 = arg("--from", "0").parse().expect("--from");
        let to: u32 = arg("--to", "1024").parse().expect("--to");
        assert!(from < to && to <= N_CELLS, "cell range out of bounds");
        let mut agg: Option<mub::finite_cover::CoverReport> = None;
        for code in from..to {
            let r = cover_region(sign_cell_region(prec, code), &enc, depth, nodes);
            agg = Some(match agg {
                None => r,
                Some(mut a) => {
                    a.certified += r.certified;
                    a.off_torus += r.off_torus;
                    a.uncertified += r.uncertified;
                    a.nodes_examined += r.nodes_examined;
                    a.complete = a.complete && r.complete;
                    a.max_depth_reached = a.max_depth_reached.max(r.max_depth_reached);
                    a.min_gap = match (a.min_gap.take(), r.min_gap) {
                        (Some(x), Some(y)) => Some(if x <= y { x } else { y }),
                        (Some(x), None) => Some(x),
                        (None, y) => y,
                    };
                    a
                }
            });
            if (code + 1 - from) % 8 == 0 {
                let a = agg.as_ref().unwrap();
                println!(
                    "  {}/{N_CELLS} cells: certified={} off_torus={} uncertified={} ({:.0}s)",
                    code + 1,
                    a.certified,
                    a.off_torus,
                    a.uncertified,
                    start.elapsed().as_secs_f64()
                );
            }
        }
        agg.expect("at least one cell")
    } else {
        let region = match region_name.as_str() {
            "full" => full_region(prec),
            "quadrant" => quadrant_region(prec),
            other => panic!("unknown --region {other}"),
        };
        cover_region(region, &enc, depth, nodes)
    };
    let secs = start.elapsed().as_secs_f64();

    println!(
        "  certified={} off_torus={} uncertified={} complete={} depth={} nodes={} in {:.1}s",
        report.certified,
        report.off_torus,
        report.uncertified,
        report.complete,
        report.max_depth_reached,
        report.nodes_examined,
        secs
    );
    if let Some(g) = &report.min_gap {
        println!("  smallest certified margin: {g}");
    }

    // Record which region this certificate is about, in the certificate itself.
    let region_label: &'static str = match region_name.as_str() {
        "full" => "gauge-fixed 5-torus (v_0 = 1/sqrt6 real positive; all other phases free)",
        "cells" => "the entire gauge-fixed 5-torus, decomposed into its 4^5 = 1024 closed sign cells (v_0 = 1/sqrt6 real positive; every other coordinate ranges over its full disc)",
        _ => "first-quadrant cell of the gauge-fixed 5-torus (Re v_k >= 0 and Im v_k >= 0 for k = 1..5; one 1/1024 fraction of the torus)",
    };
    report.scope = if report.complete {
        match region_name.as_str() {
            "full" | "cells" => "COMPLETE local vector-level exclusion: no fourth mutually unbiased VECTOR exists for the canonical triple anywhere on the gauge-fixed torus, hence (by the global-phase gauge) nowhere in C^6.",
            _ => "COMPLETE local vector-level exclusion on the stated cell: no fourth mutually unbiased VECTOR exists for the canonical triple inside that cell.",
        }
    } else {
        "INCOMPLETE: the budget was exhausted before the region was resolved; see uncertified."
    };

    // The certificate deliberately carries no timing or host detail: it is a
    // mathematical artifact and must be byte-reproducible on any machine, so it
    // can be hash-pinned in the artifact manifest.
    let mut value = serde_json::to_value(&report).expect("serialize");
    value["region"] = serde_json::Value::String(region_label.to_string());
    value["arithmetic"] =
        serde_json::Value::String("exact: rational interval endpoints over Q(zeta_24); no floating point in the certification path".into());
    let text = serde_json::to_string_pretty(&value).expect("json") + "\n";

    if out.is_empty() {
        println!("{text}");
    } else {
        std::fs::write(&out, text).expect("write certificate");
        println!("wrote {out}");
    }
}
