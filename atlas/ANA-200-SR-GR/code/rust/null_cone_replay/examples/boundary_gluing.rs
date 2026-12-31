//! Finite version of Chandrasekaran, arXiv:2611.34924v1, Eq. (5.71).
//! Give each filling independent state coordinates and boundary-operator entries
//! in fixed orthonormal bases. Compare both forms exactly on their linear span.
use num_complex::Complex;
use num_rational::BigRational;
use num_traits::Zero;
use serde::{Deserialize, Serialize};
use std::{env, fs, path::PathBuf, process::ExitCode};

type Q = BigRational;
type C = Complex<Q>;
type Form = Vec<Vec<C>>;

#[derive(Deserialize)]
#[serde(untagged)]
enum Scalar {
    Real(String),
    Pair([String; 2]),
}

impl Scalar {
    fn exact(self) -> Result<C, String> {
        fn parse(text: String) -> Result<Q, String> {
            text.parse::<Q>()
                .map_err(|_| format!("invalid exact rational {text:?}"))
        }
        match self {
            Scalar::Real(re) => Ok(C::new(parse(re)?, Q::zero())),
            Scalar::Pair([re, im]) => Ok(C::new(parse(re)?, parse(im)?)),
        }
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Filling {
    state: Vec<Scalar>,
    boundary: Vec<Vec<Scalar>>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Input {
    fillings: Vec<Filling>,
}

#[derive(Serialize)]
struct Report {
    fillings: usize,
    state_dimension: usize,
    boundary_dimension: usize,
    glued_gram: Vec<Vec<[String; 2]>>,
    hilbert_schmidt_gram: Vec<Vec<[String; 2]>>,
    difference: Vec<Vec<[String; 2]>>,
    isometric_on_supplied_span: bool,
}

fn gram(columns: &[Vec<C>]) -> Form {
    columns
        .iter()
        .map(|left| {
            columns
                .iter()
                .map(|right| left.iter().zip(right).map(|(a, b)| a.conj() * b).sum())
                .collect()
        })
        .collect()
}

fn pairs(form: &Form) -> Vec<Vec<[String; 2]>> {
    form.iter()
        .map(|row| {
            row.iter()
                .map(|z| [z.re.to_string(), z.im.to_string()])
                .collect()
        })
        .collect()
}

fn compare(input: Input) -> Result<Report, String> {
    let first = input
        .fillings
        .first()
        .ok_or("an empty sample has no tested overlaps")?;
    let d = first.state.len();
    let n = first.boundary.len();
    if d == 0 || n == 0 {
        return Err("state and boundary dimensions must be positive".into());
    }
    let mut states = Vec::new();
    let mut operators = Vec::new();
    for (i, f) in input.fillings.into_iter().enumerate() {
        if f.state.len() != d || f.boundary.len() != n || f.boundary.iter().any(|r| r.len() != n) {
            return Err(format!(
                "filling {i}: expected {d} state entries and a {n} by {n} operator"
            ));
        }
        states.push(
            f.state
                .into_iter()
                .map(Scalar::exact)
                .collect::<Result<_, _>>()?,
        );
        operators.push(
            f.boundary
                .into_iter()
                .flatten()
                .map(Scalar::exact)
                .collect::<Result<_, _>>()?,
        );
    }
    let glued = gram(&states);
    // The Gram form on row-major matrix entries is precisely Tr(A† B).
    let trace = gram(&operators);
    let difference: Form = glued
        .iter()
        .zip(&trace)
        .map(|(x, y)| x.iter().zip(y).map(|(a, b)| a - b).collect())
        .collect();
    Ok(Report {
        fillings: states.len(),
        state_dimension: d,
        boundary_dimension: n,
        glued_gram: pairs(&glued),
        hilbert_schmidt_gram: pairs(&trace),
        difference: pairs(&difference),
        isometric_on_supplied_span: glued == trace,
    })
}

fn audit() -> Result<Report, String> {
    let mut args = env::args_os().skip(1);
    let path = PathBuf::from(args.next().ok_or("usage: boundary_gluing INPUT.json")?);
    if args.next().is_some() {
        return Err("usage: boundary_gluing INPUT.json".into());
    }
    let data = fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    compare(serde_json::from_slice(&data).map_err(|e| e.to_string())?)
}

fn main() -> ExitCode {
    match audit() {
        Ok(report) => {
            println!(
                "{}",
                serde_json::to_string_pretty(&report).expect("exact entries are strings")
            );
            ExitCode::from(u8::from(!report.isometric_on_supplied_span))
        }
        Err(error) => {
            eprintln!("{error}");
            ExitCode::from(2)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::{json, Value};

    fn evaluate(fillings: Value) -> Result<Report, String> {
        compare(serde_json::from_value(json!({"fillings": fillings})).unwrap())
    }

    #[test]
    fn conjugation_changes_an_overlap_even_when_both_norms_agree() {
        let a = json!({"state":["1"],"boundary":[["1"]]});
        let b = json!({"state":[["0","1/3"]],"boundary":[[["0","-1/3"]]]});
        let report = evaluate(json!([a, b])).unwrap();
        assert_eq!(report.difference[0][0], ["0", "0"]);
        assert_eq!(report.difference[1][1], ["0", "0"]);
        assert_eq!(report.difference[0][1], ["0", "2/3"]);
        assert_eq!(report.difference[1][0], ["0", "-2/3"]);
        assert!(!report.isometric_on_supplied_span);
    }

    #[test]
    fn dependent_fillings_can_be_isometric_in_different_bases() {
        let a = json!({"state":["0","1"],"boundary":[[["0","1"]]]});
        let b = json!({"state":["0",["0","1/3"]],"boundary":[["-1/3"]]});
        let report = evaluate(json!([a, b])).unwrap();
        assert!(report.isometric_on_supplied_span);
        assert_eq!(report.glued_gram[0][1], ["0", "1/3"]);
    }

    #[test]
    fn rejects_malformed_or_incompatible_data() {
        let good = json!({"state":["1"],"boundary":[["1"]]});
        for bad in [
            json!({"state":["1","0"],"boundary":[["1"]]}),
            json!({"state":["1"],"boundary":[["1","0"]]}),
            json!({"state":["1/0"],"boundary":[["1"]]}),
        ] {
            assert!(evaluate(json!([good, bad])).is_err());
        }
        assert!(evaluate(json!([])).is_err());
    }
}
