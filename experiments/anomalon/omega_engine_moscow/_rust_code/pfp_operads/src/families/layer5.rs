//! Shared exact integer, cycle-matrix, and numbered-potential primitives for Layer 5 families.
//!
//! AuthorityEffect: None.
//! Contract: urn:pfp-operads:families-layer5:v1

use std::collections::BTreeMap;

use num_bigint::BigInt;
use num_traits::Zero;

use crate::datum::Datum;
use crate::exact::{rank, Rational};
use crate::graph::Graph;

use super::{Run, Stop};

pub fn ints(values: Option<&Datum>, name: &str) -> Result<Vec<BigInt>, String> {
    let list = values
        .and_then(Datum::as_list)
        .ok_or_else(|| format!("{name} must be a list"))?;
    list.iter()
        .map(|v| {
            v.as_int()
                .cloned()
                .ok_or_else(|| format!("{name} must be an exact int"))
        })
        .collect()
}

pub fn int_list_datum(values: &[BigInt]) -> Datum {
    Datum::List(values.iter().cloned().map(Datum::Int).collect())
}

pub fn reply_map<'a>(
    run: &mut Run<'a>,
    stage: &str,
    prompt: String,
) -> Result<Option<&'a BTreeMap<String, Datum>>, Stop> {
    let Some(reply) = run.ask(stage, prompt)? else {
        return Ok(None);
    };
    let Datum::Map(map) = reply else {
        return Err(Stop::Malformed(format!("{stage} reply must be an object")));
    };
    Ok(Some(map))
}

/// Signed fundamental-cycle matrix `S` (one row per chord).
pub fn cycle_matrix(g: &Graph) -> Vec<Vec<BigInt>> {
    let m = g.edges().len();
    g.fundamental_cycles()
        .into_iter()
        .map(|cyc| {
            let mut row = vec![BigInt::zero(); m];
            for (edge, sign) in cyc {
                row[edge] += BigInt::from(sign);
            }
            row
        })
        .collect()
}

pub fn matvec_int(a: &[Vec<BigInt>], x: &[BigInt]) -> Vec<BigInt> {
    a.iter()
        .map(|row| {
            row.iter()
                .zip(x)
                .fold(BigInt::zero(), |acc, (lhs, rhs)| acc + lhs * rhs)
        })
        .collect()
}

pub fn rank_int(rows: &[Vec<BigInt>]) -> usize {
    if rows.is_empty() {
        return 0;
    }
    let rat_rows: Vec<Vec<Rational>> = rows
        .iter()
        .map(|r| r.iter().cloned().map(Rational::from_integer).collect())
        .collect();
    rank(&rat_rows)
}

/// Vertex potential given as a list indexed by integer vertex labels `0..n-1`,
/// returned in `g.names()` vertex-number order.
pub fn numbered_potential(
    g: &Graph,
    values: Option<&Datum>,
    name: &str,
) -> Result<Vec<BigInt>, String> {
    let phi = ints(values, name)?;
    if !g.is_numbered() || phi.len() != g.names().len() {
        return Err(format!("{name} needs one integer per vertex 0..n-1"));
    }
    g.names()
        .iter()
        .map(|label| {
            let idx = usize::try_from(label)
                .map_err(|_| format!("{name} needs one integer per vertex 0..n-1"))?;
            Ok(phi[idx].clone())
        })
        .collect()
}

pub fn numbered_residual(
    g: &Graph,
    c: &[BigInt],
    vertex_phi: &[BigInt],
) -> Result<Vec<BigInt>, String> {
    if c.len() != g.edges().len() || vertex_phi.len() != g.names().len() {
        return Err("cochain and potential lengths must match graph".to_owned());
    }
    Ok(g.edges()
        .iter()
        .zip(c)
        .map(|(&(u, v), ci)| ci - (&vertex_phi[v] - &vertex_phi[u]))
        .collect())
}
