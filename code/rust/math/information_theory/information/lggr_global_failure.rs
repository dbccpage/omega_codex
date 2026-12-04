//! E18: global failures split into disjoint NGD and LRGR occurrences.
use super::lggr_cancellation::Triple;
use super::lggr_count_gap::comparison_text as gap_text;
use super::lggr_zero_gate::comparison_text as defect_text;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FailureCounts {
    pub size: usize,
    pub global_pass: usize,
    pub failure: usize,
    pub ngd: usize,
    pub lrgr: usize,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    EmptySample,
    MissingWitnesses,
    Arithmetic,
    Partition,
    Total,
}
pub fn counts(ts: &[Triple]) -> FailureCounts {
    FailureCounts {
        size: ts.len(),
        global_pass: ts.iter().filter(|t| t.global).count(),
        failure: ts.iter().filter(|t| !t.global).count(),
        ngd: ts.iter().filter(|t| t.left && t.right && !t.global).count(),
        lrgr: ts
            .iter()
            .filter(|t| !(t.left && t.right) && !t.global)
            .count(),
    }
}
/// Checks supplied arithmetic only; it does not certify a trace list or evaluator.
pub fn validate_counts(c: FailureCounts) -> Result<(), Refusal> {
    let split = c.ngd.checked_add(c.lrgr).ok_or(Refusal::Arithmetic)?;
    if split != c.failure {
        return Err(Refusal::Partition);
    }
    let total = c
        .global_pass
        .checked_add(c.failure)
        .ok_or(Refusal::Arithmetic)?;
    if total != c.size {
        return Err(Refusal::Total);
    }
    Ok(())
}
/// Published Python API boundary, distinct from the empty-list count theorem.
pub fn failure_partition(ts: &[Triple]) -> Result<(usize, usize, usize), Refusal> {
    if ts.is_empty() {
        return Err(Refusal::EmptySample);
    }
    let c = counts(ts);
    Ok((c.failure, c.ngd, c.lrgr))
}
pub fn failure_partition_holds(ts: &[Triple]) -> Result<bool, Refusal> {
    let (f, n, r) = failure_partition(ts)?;
    Ok(f == n + r)
}
/// Both witnesses are required by the historical helper, although LRGR alone
/// suffices for NGD < failures. Neither condition is inferred from aggregate rates.
pub fn ngd_below_failure_given_both_witnesses(ts: &[Triple]) -> Result<bool, Refusal> {
    let (f, n, r) = failure_partition(ts)?;
    if n == 0 || r == 0 {
        return Err(Refusal::MissingWitnesses);
    }
    Ok(n < f)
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
/// Regenerate the retained E6/E2 occurrence tables; independently counted LRGR
/// must agree with their global and NGD counts. No new large table is duplicated.
pub fn comparison_texts() -> (String, String) {
    let a = defect_text();
    let b = gap_text();
    let mut ar = a.lines();
    let mut br = b.lines();
    for n in 0..=5 {
        for code in 0..8u32.pow(n) {
            let ts = sample(n, code);
            let c = counts(&ts);
            validate_counts(c).unwrap();
            let x: Vec<_> = ar.next().unwrap().split(' ').collect();
            let y: Vec<_> = br.next().unwrap().split(' ').collect();
            assert_eq!(
                (x[0], x[1]),
                (n.to_string().as_str(), code.to_string().as_str())
            );
            assert_eq!((x[0], x[1]), (y[0], y[1]));
            let g: usize = y[3].parse().unwrap();
            let ng: usize = x[4].parse().unwrap();
            let f = (n as usize).checked_sub(g).unwrap();
            let lr = f.checked_sub(ng).unwrap();
            assert_eq!((c.global_pass, c.failure, c.ngd, c.lrgr), (g, f, ng, lr));
        }
    }
    assert!(ar.next().is_none() && br.next().is_none());
    (a, b)
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn e18_exhaustive_lists_and_witness_guards() {
        let mut checked = 0;
        for n in 0..=5 {
            for code in 0..8u32.pow(n) {
                let ts = sample(n, code);
                let c = counts(&ts);
                validate_counts(c).unwrap();
                let ng = ts
                    .iter()
                    .filter(|t| i8::from(t.global) - i8::from(t.left) * i8::from(t.right) == -1)
                    .count();
                let lr = ts
                    .iter()
                    .filter(|t| {
                        matches!(
                            (t.left, t.right, t.global),
                            (false, false, false) | (false, true, false) | (true, false, false)
                        )
                    })
                    .count();
                assert_eq!((c.ngd, c.lrgr), (ng, lr));
                assert_eq!(c.failure, ng + lr);
                assert_eq!(c.ngd < c.failure, c.lrgr > 0);
                for t in &ts {
                    let n = t.left && t.right && !t.global;
                    let r = !(t.left && t.right) && !t.global;
                    assert!(!(n && r));
                    assert_eq!(!t.global, n || r);
                }
                if n == 0 {
                    assert_eq!(failure_partition(&ts), Err(Refusal::EmptySample));
                } else {
                    assert_eq!(failure_partition_holds(&ts), Ok(true));
                    let m = super::super::lggr_metric_definitions::metrics(&ts).unwrap();
                    assert_eq!((m.size, m.global, m.ngd), (c.size, c.global_pass, c.ngd));
                }
                let expected = if n == 0 {
                    Err(Refusal::EmptySample)
                } else if ng == 0 || lr == 0 {
                    Err(Refusal::MissingWitnesses)
                } else {
                    Ok(true)
                };
                assert_eq!(ngd_below_failure_given_both_witnesses(&ts), expected);
                let reversed: Vec<_> = ts.iter().rev().copied().collect();
                assert_eq!(counts(&reversed), c);
                checked += 1;
            }
        }
        assert_eq!(checked, 37449);
    }
    #[test]
    fn e18_empty_exact_legacy_and_refusal_boundaries() {
        assert_eq!(
            counts(&[]),
            FailureCounts {
                size: 0,
                global_pass: 0,
                failure: 0,
                ngd: 0,
                lrgr: 0
            }
        );
        assert_eq!(failure_partition(&[]), Err(Refusal::EmptySample));
        assert_eq!(failure_partition_holds(&[]), Err(Refusal::EmptySample));
        let legacy = [point(6), point(0), point(7), point(3)];
        assert_eq!(failure_partition(&legacy), Ok((2, 1, 1)));
        assert_eq!(failure_partition_holds(&legacy), Ok(true));
        assert_eq!(ngd_below_failure_given_both_witnesses(&legacy), Ok(true));
        assert_eq!(
            ngd_below_failure_given_both_witnesses(&[point(6)]),
            Err(Refusal::MissingWitnesses)
        );
        assert_eq!(
            ngd_below_failure_given_both_witnesses(&[point(0)]),
            Err(Refusal::MissingWitnesses)
        );
        assert!(counts(&[point(0)]).ngd < counts(&[point(0)]).failure);
        let twice: Vec<_> = legacy.iter().chain(legacy.iter()).copied().collect();
        assert_eq!(failure_partition(&twice), Ok((4, 2, 2)));
        for size in 0..=5 {
            for global_pass in 0..=5 {
                for failure in 0..=5 {
                    for ngd in 0..=5 {
                        for lrgr in 0..=5 {
                            let c = FailureCounts {
                                size,
                                global_pass,
                                failure,
                                ngd,
                                lrgr,
                            };
                            assert_eq!(
                                validate_counts(c).is_ok(),
                                ngd + lrgr == failure && global_pass + failure == size
                            );
                        }
                    }
                }
            }
        }
        assert_eq!(
            validate_counts(FailureCounts {
                size: usize::MAX,
                global_pass: 0,
                failure: usize::MAX,
                ngd: usize::MAX,
                lrgr: 1
            }),
            Err(Refusal::Arithmetic)
        );
        assert_eq!(
            validate_counts(FailureCounts {
                size: usize::MAX,
                global_pass: usize::MAX,
                failure: 1,
                ngd: 1,
                lrgr: 0
            }),
            Err(Refusal::Arithmetic)
        );
    }
    #[test]
    #[ignore = "requires pinned Lean; checks exact E18 source/Omega counts on shared E2/E6 tables"]
    fn e18_actual_lean_comparison() {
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
        let pa = root.join(".lake/e18-fresh-defects.tsv");
        let pb = root.join(".lake/e18-fresh-gaps.tsv");
        std::fs::write(&pa, &a).unwrap();
        std::fs::write(&pb, &b).unwrap();
        let build = std::process::Command::new("lake")
            .args(["build", "WitnessedDifference.LggrIGlobalFailure"])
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
                    "fm/lean/ProofChecks/DerivationSources/N09Information/Der9122/Evidence/E18Oracle.lean",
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
        assert_eq!(String::from_utf8(good.stdout).unwrap().trim(),"E18 VERIFIED: 37449 source/Omega lists; failures = NGD + LRGR, disjoint classes, empty counts and witness guards on exact reused E6/E2 occurrence tables");
        let ar: Vec<_> = a.lines().map(str::to_owned).collect();
        let br: Vec<_> = b.lines().map(str::to_owned).collect();
        let mut mutants = Vec::new();
        for (label, table, row, field, value, expected) in [
            ("ngd_exceeds_failure", 0, 1, 4, "2", "NGD failure bound"),
            ("ngd_lost", 0, 7, 4, "0", "source failure decomposition"),
            ("global_exceeds_length", 1, 8, 3, "2", "global length bound"),
            ("lrgr_lost", 1, 1, 3, "1", "source global failure count"),
            ("global_ngd_falsepass", 1, 7, 3, "1", "NGD failure bound"),
            ("local_count", 1, 7, 2, "0", "source local count"),
            ("gap_signed_sum", 1, 7, 5, "0", "cross-table signed sum"),
            ("defect_signed_sum", 0, 7, 7, "0", "cross-table signed sum"),
            ("pass_gap", 1, 7, 4, "0", "signed pass gap"),
            ("egd_count", 0, 7, 2, "0", "source EGD"),
            ("zdr_count", 0, 7, 6, "1", "source class counts"),
            ("pgd_count", 0, 2, 5, "0", "source class counts"),
            ("all_zdr_flag", 0, 1, 3, "0", "source all ZDR"),
            ("occurrence_flags", 0, 7, 8, "0", "occurrence flags"),
            ("pointwise_delta", 1, 7, 6, "0", "pointwise defects"),
            ("empty_global", 1, 0, 3, "1", "global length bound"),
            ("negative_count", 0, 7, 4, "-1", "invalid natural count"),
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
            "source failure decomposition",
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
        assert_eq!(mutants.len(), 20);
        for (label, x, y, expected) in mutants {
            let xa = root.join(".lake/e18-mutant-a.tsv");
            let xb = root.join(".lake/e18-mutant-b.tsv");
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
