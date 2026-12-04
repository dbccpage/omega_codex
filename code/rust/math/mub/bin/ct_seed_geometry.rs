// SPDX-License-Identifier: Apache-2.0
//! Replay the 16 chart-containment inequalities of CWT seed 2312 on exact rationals.
#[path = "../ct_center_sides.rs"]
mod ct_center_sides;
#[path = "../ct_side_continuation.rs"]
mod ct_side_continuation;

use num_bigint::BigInt;
use num_rational::BigRational as Q;
use num_traits::{One, Zero};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::io;
use std::process::ExitCode;

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Chart {
    theta0: [String; 4],
    #[serde(rename = "Mth")]
    frame: [String; 16],
    r: String,
    o: i32,
    k: i32,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Leaf {
    cell: [usize; 4],
    bounds: [[String; 2]; 4],
    chart: Chart,
    horizontal_phases: Vec<String>,
    horizontal_tangent: Vec<String>,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Packet {
    seed: Chart,
    parent_phases: Vec<String>,
    parent_tangent: Vec<String>,
    leaves: Vec<Leaf>,
}

// SHA-256 of the geometry projection emitted by ct_seed_geometry.read_packet()
// after it authenticates seed-chart.json, parent-phases.json, tree.json and leaves.tar.
// The producer's canonical bytes are json.dumps(packet, sort_keys=True, separators=(",", ":")).
const PACKET_SHA256: &str = "1ee9ae43af65118d05f7e51244e053008ce0c0c48bad09b055dfaae9bed79bb4";

fn matches_deposit(packet: &Packet) -> Result<bool, String> {
    let mut value = serde_json::to_value(packet).map_err(|error| error.to_string())?;
    value.sort_all_objects();
    let bytes = serde_json::to_vec(&value).map_err(|error| error.to_string())?;
    Ok(format!("{:x}", Sha256::digest(bytes)) == PACKET_SHA256)
}

fn hex_rational(input: &str) -> Result<Q, String> {
    let (sign, text) = match input.strip_prefix('-') {
        Some(text) => (-1, text),
        None => (1, input),
    };
    let (mantissa, power) = text
        .strip_prefix("0x")
        .and_then(|s| s.split_once('p'))
        .ok_or("invalid hex rational")?;
    let (whole, fraction) = mantissa.split_once('.').ok_or("missing fraction")?;
    if whole.is_empty()
        || fraction.is_empty()
        || mantissa.len() > 32
        || !whole
            .bytes()
            .chain(fraction.bytes())
            .all(|c| c.is_ascii_hexdigit())
    {
        return Err("invalid hex mantissa".into());
    }
    let power: i32 = power.parse().map_err(|_| "invalid exponent")?;
    if !(-1074..=1023).contains(&power) {
        return Err("exponent outside the deposited binary64 format".into());
    }
    let number = BigInt::parse_bytes(format!("{whole}{fraction}").as_bytes(), 16)
        .ok_or("invalid hex mantissa")?
        * sign;
    let shift = power - 4 * fraction.len() as i32;
    if shift >= 0 {
        Ok(Q::from_integer(number << shift as usize))
    } else {
        Ok(Q::new(number, BigInt::one() << (-shift) as usize))
    }
}

fn phase_array<const N: usize>(encoded: &[String]) -> Result<[Q; N], String> {
    encoded
        .iter()
        .map(|x| hex_rational(x))
        .collect::<Result<Vec<_>, _>>()?
        .try_into()
        .map_err(|_| format!("expected {N} phase coordinates"))
}

// The determinant form of Cramer's rule compares squared distances without division.
fn determinant(rows: &[Vec<Q>]) -> Q {
    if rows.is_empty() {
        return Q::one();
    }
    let mut result = Q::zero();
    for (j, entry) in rows[0].iter().enumerate() {
        let minor: Vec<Vec<Q>> = rows[1..]
            .iter()
            .map(|row| {
                row.iter()
                    .enumerate()
                    .filter(|(k, _)| *k != j)
                    .map(|(_, value)| value.clone())
                    .collect()
            })
            .collect();
        let term = entry * determinant(&minor);
        if j % 2 == 0 {
            result += term;
        } else {
            result -= term;
        }
    }
    result
}

fn refusal(reason: &str, cell: Option<[usize; 4]>) -> Value {
    json!({"seed": 2312, "refusal": reason, "cell": cell})
}

fn replay(packet: Packet) -> Result<Value, String> {
    if packet.leaves.len() != 16 {
        return Ok(refusal("incomplete_split", None));
    }
    let bound = matches_deposit(&packet)?;
    let seed = packet.seed;
    let coefficients = seed
        .frame
        .iter()
        .map(|x| hex_rational(x))
        .collect::<Result<Vec<_>, _>>()?;
    let matrix: Vec<Vec<Q>> = coefficients.chunks_exact(4).map(|r| r.to_vec()).collect();
    let det = determinant(&matrix);
    if det.is_zero() {
        return Err("singular frame".into());
    }
    let radius = hex_rational(&seed.r)?;
    if radius <= Q::zero() {
        return Ok(refusal("nonpositive_seed_radius", None));
    }
    let seed_angles: [Q; 4] = phase_array(&seed.theta0)?;
    let parent: [Q; 36] = phase_array(&packet.parent_phases)?;
    let parent_tangent: [Q; 144] = phase_array(&packet.parent_tangent)?;
    if !ct_center_sides::verify(&seed_angles, &parent, seed.o)?
        || !ct_side_continuation::verify(&seed_angles, &matrix, &parent, &parent_tangent, &radius)?
    {
        return Ok(refusal("parent_side_not_certified", None));
    }
    let inverse_frame = ct_center_sides::inverse(matrix.clone()).ok_or("singular frame")?;
    for (index, leaf) in packet.leaves.into_iter().enumerate() {
        let bits: [usize; 4] = std::array::from_fn(|axis| (index >> (3 - axis)) & 1);
        for (axis, bit) in bits.iter().copied().enumerate() {
            let lo = Q::from_integer((bit as i32 - 1).into());
            let hi = Q::from_integer(bit.into());
            let [a, b] = &leaf.bounds[axis];
            if leaf.cell != bits
                || a.parse::<Q>().as_ref() != Ok(&lo)
                || b.parse::<Q>().as_ref() != Ok(&hi)
            {
                return Ok(refusal("incomplete_split", Some(bits)));
            }
        }
        let rec = leaf.chart;
        if rec.frame != seed.frame || rec.k != seed.k || rec.o != seed.o {
            return Ok(refusal("chart_changed", Some(bits)));
        }
        let margin = hex_rational(&rec.r)? - &radius;
        let mut shift = Vec::new();
        for (i, row) in matrix.iter().enumerate() {
            let mut diff = hex_rational(&seed.theta0[i])? - hex_rational(&rec.theta0[i])?;
            for (coefficient, bit) in row.iter().zip(bits) {
                diff += coefficient * &radius * Q::new((2 * bit as i32 - 1).into(), 2.into());
            }
            shift.push(diff);
        }
        let mut squared = Q::zero();
        for axis in 0..4 {
            let mut replaced = matrix.clone();
            for (row, value) in replaced.iter_mut().zip(&shift) {
                row[axis] = value.clone();
            }
            let component = determinant(&replaced);
            squared += &component * &component;
        }
        if margin <= Q::zero() || (&det * margin).pow(2) <= squared {
            return Ok(refusal("cell_not_contained", Some(bits)));
        }
        let angles: [Q; 4] = phase_array(&rec.theta0)?;
        let phases: [Q; 36] = phase_array(&leaf.horizontal_phases)?;
        if !ct_center_sides::verify(&angles, &phases, rec.o)? {
            return Ok(refusal("center_side_not_certified", Some(bits)));
        }
        if !ct_center_sides::center_completion(&angles, &phases)? {
            return Ok(refusal("center_completion_not_certified", Some(bits)));
        }
        let tangent: Vec<Q> = leaf
            .horizontal_tangent
            .iter()
            .map(|v| hex_rational(v))
            .collect::<Result<_, _>>()?;
        let Ok(tangent) = tangent.try_into() else {
            return Ok(refusal("whole_ball_side_not_certified", Some(bits)));
        };
        if !ct_side_continuation::verify(
            &angles,
            &matrix,
            &phases,
            &tangent,
            &hex_rational(&rec.r)?,
        )? {
            return Ok(refusal("whole_ball_side_not_certified", Some(bits)));
        }
        let anchor: [Q; 4] = std::array::from_fn(|axis| {
            inverse_frame[axis]
                .iter()
                .enumerate()
                .map(|(j, a)| a * (&seed_angles[j] - &angles[j]))
                .sum()
        });
        if anchor.iter().map(|x| x * x).sum::<Q>() >= hex_rational(&rec.r)?.pow(2)
            || !ct_side_continuation::shared_anchor(&parent, &phases, &tangent, &anchor)
        {
            return Ok(refusal("parent_overlap_not_certified", Some(bits)));
        }
    }
    if !bound {
        return Ok(json!({"refusal": "geometry_packet_digest"}));
    }
    Ok(
        json!({"seed":2312,"scope":"all","splits":1,"cells_contained":16,"center_side_roots":32,"center_unitary_completions":16,"whole_ball_side_branches":32,"parent_side_overlaps":32,"normal_form_leaves_replayed":0}),
    )
}

fn main() -> ExitCode {
    let packet = serde_json::from_reader(io::stdin().lock()).map_err(|e| e.to_string());
    match packet.and_then(replay) {
        Ok(report) => {
            println!("{report}");
            if report.get("refusal").is_some() {
                ExitCode::FAILURE
            } else {
                ExitCode::SUCCESS
            }
        }
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}
