//! E11: local-green occurrences split into locally/globally green and NGD occurrences.
use super::lggr_cancellation::Triple;
use super::lggr_count_gap::comparison_text as gap_text;
use super::lggr_zero_gate::comparison_text as defect_text;
use crate::ExactRat;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Exposure {
    pub size: usize,
    pub local: usize,
    pub lgg: usize,
    pub ngd: usize,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    LocalExceedsLength,
    Arithmetic,
    Decomposition,
}
/// Arithmetic admission for supplied counts; it does not identify any trace list.
pub fn validate_counts(e: Exposure) -> Result<(), Refusal> {
    if e.local > e.size {
        return Err(Refusal::LocalExceedsLength);
    }
    let sum = e.lgg.checked_add(e.ngd).ok_or(Refusal::Arithmetic)?;
    if sum != e.local {
        return Err(Refusal::Decomposition);
    }
    Ok(())
}
pub fn exposure(ts: &[Triple]) -> Exposure {
    Exposure {
        size: ts.len(),
        local: ts.iter().filter(|t| t.left && t.right).count(),
        lgg: ts.iter().filter(|t| t.left && t.right && t.global).count(),
        ngd: ts.iter().filter(|t| t.left && t.right && !t.global).count(),
    }
}
/// Zero local passes leave a conditional rate undefined, even though NGD is zero.
pub fn conditional_ngd(e: Exposure) -> Result<Option<ExactRat>, Refusal> {
    validate_counts(e)?;
    if e.local == 0 {
        return Ok(None);
    }
    let n = i128::try_from(e.ngd).map_err(|_| Refusal::Arithmetic)?;
    let d = i128::try_from(e.local).map_err(|_| Refusal::Arithmetic)?;
    ExactRat::new(n, d)
        .map(Some)
        .map_err(|_| Refusal::Arithmetic)
}
fn point(i: u32) -> Triple {
    Triple {
        left: i & 4 != 0,
        right: i & 2 != 0,
        global: i & 1 != 0,
    }
}
fn sample(n: u32, mut code: u32) -> Vec<Triple> {
    (0..n)
        .map(|_| {
            let t = point(code % 8);
            code /= 8;
            t
        })
        .collect()
}
/// Reuse exact E6/E2 occurrence tables. The independently counted LGG value is
/// compared with local-minus-NGD in those tables, then Lean checks the same value.
pub fn comparison_texts() -> (String, String) {
    let a = defect_text();
    let b = gap_text();
    let mut ar = a.lines();
    let mut br = b.lines();
    for n in 0..=5 {
        for code in 0..8u32.pow(n) {
            let ts = sample(n, code);
            let e = exposure(&ts);
            validate_counts(e).unwrap();
            let x: Vec<_> = ar.next().unwrap().split(' ').collect();
            let y: Vec<_> = br.next().unwrap().split(' ').collect();
            assert_eq!(
                (x[0], x[1]),
                (n.to_string().as_str(), code.to_string().as_str())
            );
            assert_eq!((x[0], x[1]), (y[0], y[1]));
            let local: usize = y[2].parse().unwrap();
            let ngd: usize = x[4].parse().unwrap();
            assert_eq!(
                (e.local, e.ngd, e.lgg),
                (local, ngd, local.checked_sub(ngd).unwrap())
            );
        }
    }
    assert!(ar.next().is_none() && br.next().is_none());
    (a, b)
}
#[cfg(test)]
mod tests {
    use super::super::lggr_metric_definitions::metrics;
    use super::*;
    #[test]
    fn e11_empty_and_all_boolean_singletons() {
        assert_eq!(
            exposure(&[]),
            Exposure {
                size: 0,
                local: 0,
                lgg: 0,
                ngd: 0
            }
        );
        assert_eq!(conditional_ngd(exposure(&[])), Ok(None));
        for i in 0..8 {
            let e = exposure(&[point(i)]);
            let expected = match i {
                6 => (1, 0, 1),
                7 => (1, 1, 0),
                _ => (0, 0, 0),
            };
            assert_eq!((e.local, e.lgg, e.ngd), expected);
            assert_eq!(e.local == 1, (e.lgg == 1) || (e.ngd == 1));
            assert!(!(e.lgg == 1 && e.ngd == 1));
            validate_counts(e).unwrap();
        }
        assert_eq!(conditional_ngd(exposure(&[point(0)])), Ok(None));
        assert_eq!(
            conditional_ngd(exposure(&[point(7)])),
            Ok(Some(ExactRat::new(0, 1).unwrap()))
        );
        assert_eq!(
            conditional_ngd(exposure(&[point(6)])),
            Ok(Some(ExactRat::new(1, 1).unwrap()))
        );
    }
    #[test]
    fn e11_exact_conditional_rate_and_duplicates() {
        let ts = [point(7), point(6), point(7), point(0)];
        let e = exposure(&ts);
        assert_eq!(
            e,
            Exposure {
                size: 4,
                local: 3,
                lgg: 2,
                ngd: 1
            }
        );
        assert_eq!(conditional_ngd(e), Ok(Some(ExactRat::new(1, 3).unwrap())));
        let doubled: Vec<_> = ts.iter().chain(ts.iter()).copied().collect();
        assert_eq!(
            exposure(&doubled),
            Exposure {
                size: 8,
                local: 6,
                lgg: 4,
                ngd: 2
            }
        );
        assert_eq!(conditional_ngd(exposure(&doubled)), conditional_ngd(e));
        let cancel = exposure(&[point(6), point(1)]);
        assert_eq!(
            cancel,
            Exposure {
                size: 2,
                local: 1,
                lgg: 0,
                ngd: 1
            }
        );
        assert_eq!(
            conditional_ngd(cancel),
            Ok(Some(ExactRat::new(1, 1).unwrap()))
        );
    }
    #[test]
    fn e11_invalid_counts_overflow_and_trace_identity_boundary() {
        assert_eq!(
            validate_counts(Exposure {
                size: 1,
                local: 2,
                lgg: 1,
                ngd: 1
            }),
            Err(Refusal::LocalExceedsLength)
        );
        assert_eq!(
            conditional_ngd(Exposure {
                size: 1,
                local: 0,
                lgg: 0,
                ngd: 1
            }),
            Err(Refusal::Decomposition)
        );
        assert_eq!(
            validate_counts(Exposure {
                size: 2,
                local: 2,
                lgg: 0,
                ngd: 1
            }),
            Err(Refusal::Decomposition)
        );
        let max = usize::MAX;
        assert_eq!(
            validate_counts(Exposure {
                size: max,
                local: max,
                lgg: max,
                ngd: 1
            }),
            Err(Refusal::Arithmetic)
        );
        assert_eq!(
            conditional_ngd(Exposure {
                size: max,
                local: max,
                lgg: 0,
                ngd: max
            }),
            Ok(Some(ExactRat::new(1, 1).unwrap()))
        );
        assert_eq!(
            conditional_ngd(Exposure {
                size: max,
                local: max,
                lgg: max,
                ngd: 0
            }),
            Ok(Some(ExactRat::new(0, 1).unwrap()))
        );
        let false_counts = Exposure {
            size: 1,
            local: 0,
            lgg: 0,
            ngd: 0,
        };
        assert!(validate_counts(false_counts).is_ok());
        assert_ne!(false_counts, exposure(&[point(6)])); // Arithmetic admission alone is not trace correspondence.
    }
    #[test]
    fn e11_exhaustive_decomposition_bound_and_e1_rate_agreement() {
        let mut count = 0;
        for n in 0..=5 {
            for code in 0..8u32.pow(n) {
                let ts = sample(n, code);
                let e = exposure(&ts);
                validate_counts(e).unwrap();
                assert_eq!(e.local, e.lgg + e.ngd);
                assert!(e.ngd <= e.local);
                assert!(e.local != 0 || e.ngd == 0);
                assert!(e.ngd == 0 || e.local > 0);
                let q = conditional_ngd(e).unwrap();
                match q {
                    None => assert_eq!((e.local, e.ngd), (0, 0)),
                    Some(q) => {
                        assert!(q.num() >= 0 && q.num() <= q.den());
                        assert!(e.local > 0);
                    }
                }
                if !ts.is_empty() {
                    let m = metrics(&ts).unwrap();
                    assert_eq!((m.local, m.ngd, m.ngd_cond), (e.local, e.ngd, q));
                }
                let reversed: Vec<_> = ts.iter().rev().copied().collect();
                assert_eq!(exposure(&reversed), e);
                count += 1;
            }
        }
        assert_eq!(count, 37449);
    }
    #[test]
    #[ignore = "requires pinned Lean; checks exact E11 source/Omega counts on shared E2/E6 tables"]
    fn e11_actual_lean_comparison() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .find(|p| p.join("lakefile.toml").is_file())
            .expect("repository root containing lakefile.toml")
            .to_path_buf();
        let (a, b) = comparison_texts();
        for (text, p) in [
            (
                &a,
                "dag/derivations/09_information/der_9110/evidence/comparison.tsv",
            ),
            (
                &b,
                "dag/derivations/09_information/der_9106/evidence/comparison.tsv",
            ),
        ] {
            assert_eq!(
                std::fs::read_to_string(root.join(p))
                    .unwrap()
                    .replace("\r\n", "\n"),
                *text
            );
        }
        let pa = root.join(".lake/e11-fresh-defects.tsv");
        let pb = root.join(".lake/e11-fresh-gaps.tsv");
        std::fs::write(&pa, &a).unwrap();
        std::fs::write(&pb, &b).unwrap();
        let build = std::process::Command::new("lake")
            .args(["build", "WitnessedDifference.LggrINgdExposure"])
            .current_dir(&root)
            .output()
            .unwrap();
        assert!(
            build.status.success(),
            "{}{}",
            String::from_utf8_lossy(&build.stdout),
            String::from_utf8_lossy(&build.stderr)
        );
        let run = |x: &std::path::Path, y: &std::path::Path| {
            std::process::Command::new("lake")
                .args([
                    "env",
                    "lean",
                    "--run",
                    "fm/lean/ProofChecks/DerivationSources/N09Information/Der9115/Evidence/E11Oracle.lean",
                ])
                .arg(x)
                .arg(y)
                .current_dir(&root)
                .output()
                .unwrap()
        };
        let good = run(&pa, &pb);
        assert!(
            good.status.success(),
            "{}{}",
            String::from_utf8_lossy(&good.stdout),
            String::from_utf8_lossy(&good.stderr)
        );
        assert_eq!(String::from_utf8(good.stdout).unwrap().trim(),"E11 VERIFIED: 37449 source/Omega lists; local = LGG + NGD, NGD bound, zero/positive implications, exact counts and occurrence identity on reused E6/E2 tables");
        let ar: Vec<_> = a.lines().map(str::to_owned).collect();
        let br: Vec<_> = b.lines().map(str::to_owned).collect();
        let mut mutants = Vec::new();
        for (label, table, row, field, value, expected) in [
            ("ngd_exceeds_local", 1, 7, 2, "0", "NGD exposure bound"),
            ("ngd_lost", 0, 7, 4, "0", "source exposure decomposition"),
            ("local_exceeds_length", 1, 8, 2, "2", "local length bound"),
            (
                "lgg_misclassified",
                0,
                8,
                4,
                "1",
                "source exposure decomposition",
            ),
            ("global_count", 1, 7, 3, "1", "source global count"),
            ("gap_signed_sum", 1, 7, 5, "0", "cross-table signed sum"),
            ("defect_signed_sum", 0, 7, 7, "0", "cross-table signed sum"),
            ("pass_gap", 1, 7, 4, "0", "signed pass gap"),
            ("egd_count", 0, 7, 2, "0", "source EGD"),
            ("zdr_count", 0, 7, 6, "1", "source class counts"),
            ("occurrence_flags", 0, 7, 8, "0", "occurrence flags"),
            ("pointwise_delta", 1, 7, 6, "0", "pointwise defects"),
        ] {
            let mut x = ar.clone();
            let mut y = br.clone();
            let rows = if table == 0 { &mut x } else { &mut y };
            let mut f: Vec<_> = rows[row].split(' ').map(str::to_owned).collect();
            assert_ne!(f[field], value);
            f[field] = value.into();
            rows[row] = f.join(" ");
            mutants.push((label, x.join("\n") + "\n", y.join("\n") + "\n", expected));
        }
        let mut x = ar.clone();
        let mut y = br.clone();
        x[7] = "1 6 1 0 0 0 0 -1 1".into();
        y[7] = "1 6 0 0 0 -1 -1".into();
        mutants.push((
            "balanced_false_packet",
            x.join("\n") + "\n",
            y.join("\n") + "\n",
            "source NGD count",
        ));
        let mut y = br.clone();
        y.swap(1, 2);
        mutants.push((
            "cross_table_identity",
            a.clone(),
            y.join("\n") + "\n",
            "cross-table identity/order",
        ));
        mutants.push((
            "missing_coverage",
            ar[..ar.len() - 1].join("\n") + "\n",
            b.clone(),
            "sample coverage",
        ));
        assert_eq!(mutants.len(), 15);
        for (label, x, y, expected) in mutants {
            let xa = root.join(format!(".lake/e11-mutant-{label}-a.tsv"));
            let xb = root.join(format!(".lake/e11-mutant-{label}-b.tsv"));
            std::fs::write(&xa, x).unwrap();
            std::fs::write(&xb, y).unwrap();
            let bad = run(&xa, &xb);
            let log = format!(
                "{}{}",
                String::from_utf8_lossy(&bad.stdout),
                String::from_utf8_lossy(&bad.stderr)
            );
            assert!(!bad.status.success(), "survived {label}");
            assert!(log.contains(expected), "{label}: {log}");
        }
    }
}
