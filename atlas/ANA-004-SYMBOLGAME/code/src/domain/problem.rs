//! An immutable problem: a finite directed graph with positive weights and one
//! claimed difference per edge. The game asks for vertex values whose
//! differences match the claims.
//!
//! Recovered from `symbol_game_runtime/symbol_game_host.rs`. There, the checks
//! lived in a constructor that deserialization could skip. Here a `Problem`
//! cannot exist unless [`Problem::try_from`] accepted it.

use super::exact::{scaled, Rat};
use num_bigint::BigInt;
use schemars::JsonSchema;
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

pub const PROBLEM_SCHEMA: &str = "sg.problem/v1";
pub const MAX_VERTICES: usize = 64;
pub const MAX_EDGES: usize = 256;
pub const MAX_NAME_CHARS: usize = 64;
/// Longest weight or claim.
pub const MAX_INPUT_CHARS: usize = 96;
/// All weights and claims together. An optimal section, and an optimal dual,
/// exist whose values are signed sums of distinct claims, or of distinct weights
/// (incidence matrices are totally unimodular). Their literals are then at most
/// 2 * 4096 + 101 characters, inside `MAX_RATIONAL_CHARS`, and share a
/// denominator below 10^4096. So every accepted problem can be finished.
pub const MAX_INPUT_CHARS_TOTAL: usize = 4096;
/// Bits in 10^4096, the largest common denominator a finishing move can need.
pub const MAX_COMMON_DENOMINATOR_BITS: u64 = 13_607;

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct Edge {
    pub u: String,
    pub v: String,
    pub weight: Rat,
}

/// The wire shape, before validation.
#[derive(Clone, Debug, Serialize, Deserialize, JsonSchema)]
#[serde(deny_unknown_fields)]
pub struct ProblemSpec {
    pub schema: String,
    pub problem_id: String,
    pub vertices: Vec<String>,
    pub edges: Vec<Edge>,
    pub claims: Vec<Rat>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "ProblemSpec", into = "ProblemSpec")]
pub struct Problem {
    id: String,
    vertices: Vec<String>,
    edges: Vec<Edge>,
    claims: Vec<Rat>,
    /// Vertex indices of each edge, resolved once during validation.
    ends: Vec<(usize, usize)>,
    /// Weights and claims over one denominator each.
    pub(super) weights_scaled: (Vec<BigInt>, BigInt),
    pub(super) claims_scaled: (Vec<BigInt>, BigInt),
}

pub(super) fn name_ok(name: &str) -> bool {
    !name.is_empty()
        && name.len() <= MAX_NAME_CHARS
        && name.bytes().all(|b| b.is_ascii_alphanumeric() || b"_-.".contains(&b))
}

impl TryFrom<ProblemSpec> for Problem {
    type Error = String;

    fn try_from(spec: ProblemSpec) -> Result<Self, String> {
        if spec.schema != PROBLEM_SCHEMA {
            return Err(format!("unknown problem schema {:?}", spec.schema));
        }
        if !name_ok(&spec.problem_id) {
            return Err("problem_id must be 1..=64 characters of [A-Za-z0-9_.-]".into());
        }
        if spec.vertices.is_empty() || spec.vertices.len() > MAX_VERTICES {
            return Err(format!("vertex count must be 1..={MAX_VERTICES}"));
        }
        if spec.edges.len() > MAX_EDGES {
            return Err(format!("edge count must be at most {MAX_EDGES}"));
        }
        if !spec.vertices.iter().all(|v| name_ok(v)) {
            return Err("vertex names must be 1..=64 characters of [A-Za-z0-9_.-]".into());
        }
        if spec.vertices.iter().collect::<BTreeSet<_>>().len() != spec.vertices.len() {
            return Err("duplicate vertex".into());
        }
        if spec.claims.len() != spec.edges.len() {
            return Err("claims must list one value per edge".into());
        }
        let lengths = || spec.claims.iter().chain(spec.edges.iter().map(|e| &e.weight)).map(|r| r.to_string().len());
        if lengths().any(|n| n > MAX_INPUT_CHARS) || lengths().sum::<usize>() > MAX_INPUT_CHARS_TOTAL {
            return Err(format!(
                "weights and claims must be at most {MAX_INPUT_CHARS} characters each and {MAX_INPUT_CHARS_TOTAL} together"
            ));
        }
        let index = |name: &str| {
            spec.vertices.iter().position(|v| v == name).ok_or_else(|| format!("edge names unknown vertex {name:?}"))
        };
        let mut seen = BTreeSet::new();
        let mut ends = Vec::with_capacity(spec.edges.len());
        for edge in &spec.edges {
            let pair = (index(&edge.u)?, index(&edge.v)?);
            if pair.0 == pair.1 {
                return Err(format!("self-loop at {:?}", edge.u));
            }
            if edge.weight <= Rat::zero() {
                return Err("edge weights must be positive".into());
            }
            if !seen.insert(pair) {
                return Err(format!("duplicate edge {:?} -> {:?}", edge.u, edge.v));
            }
            ends.push(pair);
        }
        Ok(Problem {
            weights_scaled: scaled(spec.edges.iter().map(|e| &e.weight.0)),
            claims_scaled: scaled(spec.claims.iter().map(|c| &c.0)),
            id: spec.problem_id,
            vertices: spec.vertices,
            edges: spec.edges,
            claims: spec.claims,
            ends,
        })
    }
}

impl From<Problem> for ProblemSpec {
    fn from(p: Problem) -> Self {
        ProblemSpec {
            schema: PROBLEM_SCHEMA.into(),
            problem_id: p.id,
            vertices: p.vertices,
            edges: p.edges,
            claims: p.claims,
        }
    }
}

impl Problem {
    pub fn id(&self) -> &str {
        &self.id
    }
    pub fn vertices(&self) -> &[String] {
        &self.vertices
    }
    pub fn edges(&self) -> &[Edge] {
        &self.edges
    }
    pub fn claims(&self) -> &[Rat] {
        &self.claims
    }
    /// `(source, target)` vertex indices, in edge order.
    pub fn ends(&self) -> &[(usize, usize)] {
        &self.ends
    }
}
