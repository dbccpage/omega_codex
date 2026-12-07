// SPDX-License-Identifier: Apache-2.0
//! Exact replay of Andrew V. Sutherland's Schoenfeld finite certificate.
//!
//! Source: `SchoenfeldRH/Small/Check.lean` (lines 188–208 and 295–303) and
//! `Small.lean` (lines 24–38), AndrewVSutherland/schoenfeld-rh-lean at
//! `0e52d7b1a83fb548f6395546828a923a2e3d9627`. Copyright 2026 Andrew V.
//! Sutherland. The source, Apache-2.0 license and NOTICE are in
//! `lean4/schoenfeld-finite`. This implementation computes the LCM independently
//! from prime powers and checks the same integer inequalities.
//!
//! The walk covers real `73 ≤ x < 30001` on the terms of Lean's
//! `Small.bound_of_walk`. Restricting that interval to `73.2 ≤ x ≤ 30000`
//! includes the initial range below 74 and the upper endpoint. The real
//! analysis connecting the integer checks to Schoenfeld's bound is in Lean.

use num_bigint::BigUint;
use std::sync::OnceLock;

pub const RELEASE_DATA: &str =
    include_str!("../../../lean4/schoenfeld-finite/SchoenfeldRH/Small/Data.lean");
const FIRST: u32 = 73;
const LAST: u32 = 30_000;

const LOG2_LO: u128 = 6_931_471_803;
const LOG2_HI: u128 = 6_931_471_808;
const SCALE: u128 = 10_000_000_000;
// Denominator of (s/1024) * (kp * log2_lo/64)^2 / (8 * pi_hi).
const DEN: u128 = 1024 * 4096 * SCALE * SCALE * 8 * 31_416;

/// At n = p^j, lcm(1,...,n) gains exactly one factor of p. Everywhere
/// else it stays constant. Only its bit length is needed by the verifier.
fn lcm_bit_lengths() -> &'static [u64] {
    static BITS: OnceLock<Vec<u64>> = OnceLock::new();
    BITS.get_or_init(|| {
        let last = LAST as usize;
        let mut composite = vec![false; last + 1];
        let mut growth = vec![1u32; last + 1];
        for p in 2..=last {
            if composite[p] {
                continue;
            }
            for multiple in (2 * p..=last).step_by(p) {
                composite[multiple] = true;
            }
            for power in
                std::iter::successors(Some(p), |n| n.checked_mul(p)).take_while(|&n| n <= last)
            {
                growth[power] = p as u32;
            }
        }
        let mut lcm = BigUint::from(1u32);
        growth
            .into_iter()
            .map(|factor| {
                if factor > 1 {
                    lcm *= factor;
                }
                lcm.bits()
            })
            .collect()
    })
}

/// Read the generated Lean format with standalone block comments. Reject
/// unsupported syntax, extra declarations, missing separators and trailing data.
fn data_rows(mut source: &str) -> Result<Vec<&str>, String> {
    let mut lines = Vec::new();
    loop {
        source = source.trim_start();
        if source.is_empty() {
            break;
        }
        if let Some(comment) = source.strip_prefix("/-") {
            let (body, rest) = comment
                .split_once("-/")
                .ok_or("unterminated Lean comment")?;
            if body.contains("/-") {
                return Err("nested comments are outside the generated data format".into());
            }
            source = rest;
        } else {
            let (line, rest) = source.split_once('\n').unwrap_or((source, ""));
            lines.push(line.trim_end());
            source = rest;
        }
    }
    match lines.as_slice() {
        ["namespace SchoenfeldRH.Small", "def data : List (Nat × Nat × Nat × Nat × Nat) := [", rows @ .., "]", "def dataEnd : Nat := 30001", "end SchoenfeldRH.Small"] => {
            Ok(rows.to_vec())
        }
        _ => Err("unexpected Lean data declaration or dataEnd".into()),
    }
}

fn parse_row(line: &str, last: bool) -> Result<[u32; 5], &'static str> {
    let tuple = line
        .strip_prefix('(')
        .and_then(|row| row.strip_suffix(if last { ")" } else { ")," }))
        .ok_or("expected a tuple and its list separator")?;
    let mut fields = tuple.split(',').map(str::trim);
    let mut values = [0; 5];
    for value in &mut values {
        let field = fields.next().ok_or("expected five natural numbers")?;
        if field.is_empty() || !field.bytes().all(|c| c.is_ascii_digit()) {
            return Err("expected a decimal natural number");
        }
        *value = field
            .parse()
            .map_err(|_| "certificate integer exceeds u32")?;
    }
    if fields.next().is_some() {
        return Err("expected five natural numbers");
    }
    Ok(values)
}

fn check_interval(a: u32, [b, s, kp, ka, kb]: [u32; 5]) -> Result<(), &'static str> {
    if b < a || b > LAST {
        return Err("endpoint outside the remaining interval");
    }
    if u64::from(s).pow(2) > u64::from(a) << 20 {
        return Err("square-root lower bound exceeds a");
    }
    // For N > 0, 2^k ≤ N iff k < bits(N), and N < 2^k iff bits(N) ≤ k.
    if u64::from(kp) >= BigUint::from(a).pow(64).bits() {
        return Err("logarithm lower bound exceeds a^64");
    }
    let bits = lcm_bit_lengths();
    if u64::from(ka) >= bits[a as usize] {
        return Err("LCM lower bound exceeds L_a");
    }
    if bits[b as usize] > u64::from(kb) {
        return Err("LCM upper bound fails at L_b");
    }
    let numerator = BigUint::from(s) * kp * kp * (LOG2_LO * LOG2_LO * 10_000 * SCALE);
    let scaled = |value: u128| BigUint::from(value) * DEN;
    if scaled(u128::from(kb) * LOG2_HI) >= &numerator + scaled(u128::from(a) * SCALE) {
        return Err("strict upper margin fails");
    }
    if scaled(u128::from(b + 1) * SCALE) >= &numerator + scaled(u128::from(ka) * LOG2_LO) {
        return Err("strict lower margin fails");
    }
    Ok(())
}

/// Check all rows of a complete finite-range Data.lean. Returns the number
/// of intervals only after reaching the required exclusive endpoint 30001.
pub fn verify(data_lean: &str) -> Result<usize, String> {
    let rows = data_rows(data_lean)?;
    let mut a = FIRST;
    for (index, line) in rows.iter().enumerate() {
        let row = parse_row(line, index + 1 == rows.len())
            .map_err(|error| format!("row {}: {error}", index + 1))?;
        check_interval(a, row).map_err(|error| format!("interval {a}..={}: {error}", row[0]))?;
        a = row[0] + 1;
    }
    if a != LAST + 1 {
        return Err(format!("walk ended at {a}, expected {}", LAST + 1));
    }
    Ok(rows.len())
}
