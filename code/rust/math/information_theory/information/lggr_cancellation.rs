//! D4: retain pointwise defects even when the signed weighted residual vanishes.
//! Exact nonnegative rational weights; zero weights do not erase observations.
use crate::ExactRat;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Triple {
    pub left: bool,
    pub right: bool,
    pub global: bool,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Record {
    pub verdict: Triple,
    pub weight: ExactRat,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Report {
    pub pointwise: Vec<i8>,
    pub weighted_residual: ExactRat,
    pub signed_count: i128,
    pub nonzero_count: usize,
    pub negative_count: usize,
    pub positive_count: usize,
    pub zero_weight_defects: usize,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    InvalidWeight,
    Arithmetic,
}
pub fn delta(t: Triple) -> i8 {
    i8::from(t.global) - i8::from(t.left && t.right)
}
pub fn diagnose(records: &[Record]) -> Result<Report, Refusal> {
    let mut out = Report {
        pointwise: vec![],
        weighted_residual: ExactRat::zero(),
        signed_count: 0,
        nonzero_count: 0,
        negative_count: 0,
        positive_count: 0,
        zero_weight_defects: 0,
    };
    for r in records {
        let w = r.weight;
        if w.num() < 0 || w.den() <= 0 || ExactRat::new(w.num(), w.den()).ok() != Some(w) {
            return Err(Refusal::InvalidWeight);
        }
        let d = delta(r.verdict);
        out.pointwise.push(d);
        let term = ExactRat::from_int(i128::from(d))
            .checked_mul(w)
            .map_err(|_| Refusal::Arithmetic)?;
        out.weighted_residual = out
            .weighted_residual
            .checked_add(term)
            .map_err(|_| Refusal::Arithmetic)?;
        out.signed_count = out
            .signed_count
            .checked_add(i128::from(d))
            .ok_or(Refusal::Arithmetic)?;
        out.nonzero_count += usize::from(d != 0);
        out.negative_count += usize::from(d < 0);
        out.positive_count += usize::from(d > 0);
        out.zero_weight_defects += usize::from(d != 0 && w == ExactRat::zero());
    }
    Ok(out)
}
impl Report {
    pub fn all_pointwise_zero(&self) -> bool {
        self.nonzero_count == 0
    }
}
pub fn source_witness() -> Vec<Record> {
    vec![
        Record {
            verdict: Triple {
                left: true,
                right: true,
                global: false,
            },
            weight: ExactRat::one(),
        },
        Record {
            verdict: Triple {
                left: false,
                right: false,
                global: true,
            },
            weight: ExactRat::one(),
        },
    ]
}
fn triple(i: u8) -> Triple {
    Triple {
        left: i & 4 != 0,
        right: i & 2 != 0,
        global: i & 1 != 0,
    }
}
fn weights() -> [ExactRat; 5] {
    [
        ExactRat::zero(),
        ExactRat::new(1, 3).unwrap(),
        ExactRat::one(),
        ExactRat::new(5, 2).unwrap(),
        ExactRat::from_int(7),
    ]
}
fn pair(i: u8, j: u8, wi: usize, wj: usize) -> Vec<Record> {
    let w = weights();
    vec![
        Record {
            verdict: triple(i),
            weight: w[wi],
        },
        Record {
            verdict: triple(j),
            weight: w[wj],
        },
    ]
}
pub fn comparison_text() -> String {
    let mut out = String::new();
    for i in 0..8 {
        for j in 0..8 {
            for wi in 0..5 {
                for wj in 0..5 {
                    let r = diagnose(&pair(i, j, wi, wj)).unwrap();
                    out += &format!(
                        "{} {} {} {} {}/{} {} {} {} {} {} {} {}\n",
                        i,
                        j,
                        wi,
                        wj,
                        r.weighted_residual.num(),
                        r.weighted_residual.den(),
                        r.signed_count,
                        r.nonzero_count,
                        r.negative_count,
                        r.positive_count,
                        r.zero_weight_defects,
                        r.pointwise[0],
                        r.pointwise[1]
                    );
                }
            }
        }
    }
    out
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn d4_exact_source_witness_refutes_residual_collapse() {
        let r = diagnose(&source_witness()).unwrap();
        assert_eq!(r.pointwise, vec![-1, 1]);
        assert_eq!(r.weighted_residual, ExactRat::zero());
        assert_eq!(
            (
                r.signed_count,
                r.nonzero_count,
                r.negative_count,
                r.positive_count
            ),
            (0, 2, 1, 1)
        );
        assert!(!r.all_pointwise_zero());
        let wrong_collapse = r.weighted_residual == ExactRat::zero();
        assert_ne!(wrong_collapse, r.all_pointwise_zero());
        let mut c = source_witness();
        c[0].weight = ExactRat::new(1, 3).unwrap();
        c[1].weight = ExactRat::from_int(7);
        let r = diagnose(&c).unwrap();
        assert_eq!(r.weighted_residual, ExactRat::new(20, 3).unwrap());
        assert_eq!(r.signed_count, 0);
    }
    #[test]
    fn d4_all_two_trace_weights_and_orderings() {
        for i in 0..8 {
            for j in 0..8 {
                for wi in 0..5 {
                    for wj in 0..5 {
                        let mut c = pair(i, j, wi, wj);
                        let r = diagnose(&c).unwrap();
                        c.reverse();
                        let mut reverse = diagnose(&c).unwrap();
                        reverse.pointwise.reverse();
                        assert_eq!(r, reverse);
                        assert_eq!(r.all_pointwise_zero(), r.pointwise.iter().all(|d| *d == 0));
                        assert_eq!(r.nonzero_count, r.negative_count + r.positive_count);
                    }
                }
            }
        }
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .find(|p| p.join("lakefile.toml").is_file())
            .expect("repository root containing lakefile.toml")
            .to_path_buf();
        assert_eq!(
            std::fs::read_to_string(
                root.join("dag/derivations/09_information/der_9104/evidence/comparison.tsv")
            )
            .unwrap()
            .replace("\r\n", "\n"),
            comparison_text()
        );
    }
    #[test]
    fn d4_empty_singleton_and_zero_weight_boundaries() {
        let e = diagnose(&[]).unwrap();
        assert!(e.all_pointwise_zero());
        assert!(e.pointwise.is_empty());
        assert_eq!(e.weighted_residual, ExactRat::zero());
        let one = source_witness()[0];
        let r = diagnose(&[one]).unwrap();
        assert_eq!(r.weighted_residual, ExactRat::from_int(-1));
        assert!(!r.all_pointwise_zero());
        let r = diagnose(&[Record {
            weight: ExactRat::zero(),
            ..one
        }])
        .unwrap();
        assert_eq!(r.weighted_residual, ExactRat::zero());
        assert_eq!((r.nonzero_count, r.zero_weight_defects), (1, 1));
        assert!(!r.all_pointwise_zero());
        let z = Record {
            verdict: Triple {
                left: false,
                right: false,
                global: false,
            },
            weight: ExactRat::one(),
        };
        assert!(diagnose(&[z]).unwrap().all_pointwise_zero());
    }
    #[test]
    fn d4_malformed_and_overflow_are_refused() {
        for w in [
            // Unreduced, zero- or negative-denominator values can no longer be built here: ExactRat fields are private since 2026-11-17.
            ExactRat::from_int(-1),
        ] {
            let mut c = source_witness();
            c[0].weight = w;
            assert_eq!(diagnose(&c), Err(Refusal::InvalidWeight));
        }
        let big = Record {
            weight: ExactRat::from_int(i128::MAX),
            ..source_witness()[1]
        };
        assert_eq!(diagnose(&[big, big]), Err(Refusal::Arithmetic));
    }
    #[test]
    #[ignore = "requires pinned Lean; existing cancellation proof and exact finite comparison"]
    fn d4_actual_lean_rust_comparison() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .find(|p| p.join("lakefile.toml").is_file())
            .expect("repository root containing lakefile.toml")
            .to_path_buf();
        let b = std::process::Command::new("lake")
            .args(["build", "WitnessedDifference.LggrICancellation"])
            .current_dir(&root)
            .output()
            .unwrap();
        assert!(
            b.status.success(),
            "{}{}",
            String::from_utf8_lossy(&b.stdout),
            String::from_utf8_lossy(&b.stderr)
        );
        let o = std::process::Command::new("lake")
            .args([
                "env",
                "lean",
                "--run",
                "fm/lean/ProofChecks/DerivationSources/N09Information/Der9104/Evidence/D4Oracle.lean",
            ])
            .current_dir(root)
            .output()
            .unwrap();
        assert!(
            o.status.success(),
            "{}{}",
            String::from_utf8_lossy(&o.stdout),
            String::from_utf8_lossy(&o.stderr)
        );
        assert_eq!(
            String::from_utf8(o.stdout).unwrap().replace("\r\n", "\n"),
            comparison_text()
        );
    }
}
