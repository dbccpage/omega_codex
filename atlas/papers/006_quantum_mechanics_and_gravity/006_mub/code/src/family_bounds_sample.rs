// SPDX-License-Identifier: Apache-2.0
//! Check the deposited family archives and sampled interpolation inequalities.
use crate::archive_io::{parse_decimal_rational, sha256_hex, sha256_reader, ZipFileArchive};
use num_rational::BigRational as Q;
use serde_json::{json, Value};
use std::fs::File;
use std::path::Path;

const FLOOR: &str = "2026-11-30/MUB6-family-floor/chart";

fn document(archive: &ZipFileArchive, name: &str) -> Result<Value, String> {
    serde_json::from_slice(&archive.read_member(name)?).map_err(|e| e.to_string())
}

fn rational(value: &Value) -> Result<Q, String> {
    parse_decimal_rational(value.as_str().ok_or("expected rational string")?)
}

fn signed_archive(dir: &Path, name: &str, digest: &str) -> Result<ZipFileArchive, String> {
    let path = dir.join(name);
    let file = File::open(&path).map_err(|e| e.to_string())?;
    if sha256_reader(&file)? != digest {
        return Err(format!("archive digest differs: {name}"));
    }
    ZipFileArchive::from_file(file, &path)
}

fn sample_row(
    archive: &ZipFileArchive,
    row: &Value,
    target: &Q,
    accepted: bool,
) -> Result<String, String> {
    let [i, j, d]: [i64; 3] =
        serde_json::from_value(row["cell"].clone()).map_err(|e| e.to_string())?;
    if d <= 0 || !(d as u64).is_power_of_two() {
        return Err("invalid cell denominator".into());
    }
    let mut bounds = Vec::new();
    for di in 0..2 {
        for dj in 0..2 {
            let x = Q::new(num_bigint::BigInt::from(i) + di, d.into());
            let y = Q::new(num_bigint::BigInt::from(j) + dj, d.into());
            let base = format!(
                "{FLOOR}/vertices/{}-{}_{}-{}",
                x.numer(),
                x.denom(),
                y.numer(),
                y.denom()
            );
            let receipt = document(archive, &format!("{base}/receipt.json"))?;
            if rational(&receipt["uv"][0])? != x
                || rational(&receipt["uv"][1])? != y
                || receipt["status"] != "PASS"
                || receipt["card"]
                    != sha256_hex(&archive.read_member(&format!("{base}/factor.json.gz"))?)
            {
                return Err("vertex receipt differs".into());
            }
            bounds.push(rational(&receipt["lower"])?);
        }
    }
    let [a, b]: [i64; 2] =
        serde_json::from_value(row["derivatives"].clone()).map_err(|e| e.to_string())?;
    if a < 0 || b < 0 {
        return Err("negative derivative bound".into());
    }
    let divisor = num_bigint::BigInt::from(d).pow(2) * 8 * super::chart::BALL_Q;
    let lower =
        bounds.into_iter().min().unwrap() - Q::new(num_bigint::BigInt::from(a) + b, divisor);
    if lower != rational(&row["lower"])? || (&lower > target) != accepted {
        return Err("interpolation inequality differs".into());
    }
    Ok(lower.to_string())
}

pub fn replay(directory: &Path) -> Result<Value, String> {
    let boundary = signed_archive(directory, "boundary.zip", super::BOUNDARY_ARCHIVE_SHA256)?;
    let maximum = signed_archive(
        directory,
        "family-maximum.zip",
        super::FAMILY_MAXIMUM_ARCHIVE_SHA256,
    )?;
    let minimum = signed_archive(
        directory,
        "family-minimum.zip",
        super::FAMILY_MINIMUM_ARCHIVE_SHA256,
    )?;
    let fixed = document(
        &boundary,
        "2026-11-30/MUB6-alpha1-global/fixed-alpha-proof.json",
    )?;
    let lo = rational(&fixed["minimum_probability_interval"][0])?;
    let hi = rational(&fixed["minimum_probability_interval"][1])?;
    let tip = document(
        &maximum,
        "2026-11-30/MUB6-full-scope/strongest/tip-equality/tip-equality-receipt.json",
    )?;
    let tip_lo = rational(&tip["tip_floor_lower"])?;
    let tip_hi = rational(&tip["tip_floor_upper"])?;
    if !(Q::new(1.into(), 6.into()) < lo
        && lo <= hi
        && hi < rational(&fixed["exterior_lower_probability"])?
        && hi < tip_lo
        && tip_lo <= tip_hi
        && tip_hi < Q::new(1795.into(), 10000.into()))
    {
        return Err("family endpoint order differs".into());
    }
    let mut levels = Vec::new();
    for exponent in 7..=16 {
        let denominator = 1 << exponent;
        let level = document(&minimum, &format!("{FLOOR}/outer-{denominator}.json"))?;
        let target = rational(&level["target"])?;
        let mut samples = Vec::new();
        for (key, accepted) in [
            ("certified_squares", true),
            ("unresolved_at_requested_target", false),
        ] {
            let rows = level[key]
                .as_array()
                .filter(|rows| !rows.is_empty())
                .ok_or("missing refinement stratum")?;
            for pos in [0, rows.len() / 2, rows.len() - 1] {
                let row = &rows[pos];
                samples.push(json!({"accepted":accepted,"cell":row["cell"],"lower":sample_row(&minimum,row,&target,accepted)?}));
            }
        }
        levels.push(json!({"denominator":denominator,"samples":samples}));
    }
    Ok(
        json!({"scope":"deposited endpoints and sampled interpolation bounds","levels":levels,
        "boundary_sha256":super::BOUNDARY_ARCHIVE_SHA256,"maximum_sha256":super::FAMILY_MAXIMUM_ARCHIVE_SHA256,
        "minimum_sha256":super::FAMILY_MINIMUM_ARCHIVE_SHA256,"boundary_interval":[lo.to_string(),hi.to_string()],
        "tip_interval":[tip_lo.to_string(),tip_hi.to_string()]}),
    )
}
