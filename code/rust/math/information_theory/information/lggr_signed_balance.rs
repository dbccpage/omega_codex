//! E8: count Boolean defect classes separately from the signed per-trace sum.
use super::lggr_cancellation::Triple;
use super::lggr_count_gap::count_gap;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SignedBalance {
    pub local: usize,
    pub global: usize,
    pub ngd: usize,
    pub pgd: usize,
    pub zdr: usize,
    pub delta_sum: i128,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    Arithmetic,
    SignedClassBalance,
    SignedPassGap,
}
/// Check supplied signed count equations. This does not identify the source traces.
pub fn validate_counts(r: SignedBalance) -> Result<(), Refusal> {
    let signed = |v: usize| i128::try_from(v).map_err(|_| Refusal::Arithmetic);
    let classes = signed(r.pgd)?
        .checked_sub(signed(r.ngd)?)
        .ok_or(Refusal::Arithmetic)?;
    let gap = signed(r.global)?
        .checked_sub(signed(r.local)?)
        .ok_or(Refusal::Arithmetic)?;
    if r.delta_sum != classes {
        return Err(Refusal::SignedClassBalance);
    }
    if r.delta_sum != gap {
        return Err(Refusal::SignedPassGap);
    }
    Ok(())
}
pub fn balance(ts: &[Triple]) -> Result<SignedBalance, Refusal> {
    let signed = count_gap(ts).map_err(|_| Refusal::Arithmetic)?;
    // These counters inspect verdict patterns, not signs of the computed defects.
    let ngd = ts.iter().filter(|t| t.left && t.right && !t.global).count();
    let pgd = ts
        .iter()
        .filter(|t| !(t.left && t.right) && t.global)
        .count();
    let zdr = ts
        .iter()
        .filter(|t| (t.left && t.right) == t.global)
        .count();
    let r = SignedBalance {
        local: signed.local,
        global: signed.global,
        ngd,
        pgd,
        zdr,
        delta_sum: signed.defect_sum,
    };
    validate_counts(r)?;
    Ok(r)
}
#[cfg(test)]
mod tests {
    use super::*;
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
    #[test]
    fn e8_empty_singletons_signs_and_cancellation() {
        assert_eq!(
            balance(&[]).unwrap(),
            SignedBalance {
                local: 0,
                global: 0,
                ngd: 0,
                pgd: 0,
                zdr: 0,
                delta_sum: 0
            }
        );
        let expected = [
            (0, 0, 1, 0),
            (0, 1, 0, 1),
            (0, 0, 1, 0),
            (0, 1, 0, 1),
            (0, 0, 1, 0),
            (0, 1, 0, 1),
            (1, 0, 0, -1),
            (0, 0, 1, 0),
        ];
        for (i, (n, p, z, d)) in expected.into_iter().enumerate() {
            let r = balance(&[point(i as u32)]).unwrap();
            assert_eq!((r.ngd, r.pgd, r.zdr, r.delta_sum), (n, p, z, d));
        }
        let neg = balance(&[point(6), point(6)]).unwrap();
        assert_eq!((neg.ngd, neg.pgd, neg.delta_sum), (2, 0, -2));
        assert_ne!(neg.delta_sum, neg.pgd.saturating_sub(neg.ngd) as i128);
        let pos = balance(&[point(1), point(3), point(5)]).unwrap();
        assert_eq!((pos.ngd, pos.pgd, pos.delta_sum), (0, 3, 3));
        let cancel = balance(&[point(6), point(1)]).unwrap();
        assert_eq!(
            (
                cancel.local,
                cancel.global,
                cancel.ngd,
                cancel.pgd,
                cancel.zdr,
                cancel.delta_sum
            ),
            (1, 1, 1, 1, 0, 0)
        );
        let zdr = balance(&[point(0), point(2), point(4), point(7)]).unwrap();
        assert_eq!((zdr.ngd, zdr.pgd, zdr.zdr, zdr.delta_sum), (0, 0, 4, 0));
    }
    #[test]
    fn e8_exhaustive_balance_reversal_and_concatenation() {
        let mut total = 0;
        for n in 0..=5 {
            for code in 0..8u32.pow(n) {
                let ts = sample(n, code);
                let r = balance(&ts).unwrap();
                assert_eq!(r.delta_sum, r.pgd as i128 - r.ngd as i128);
                assert_eq!(r.delta_sum, r.global as i128 - r.local as i128);
                assert_eq!(r.delta_sum == 0, r.ngd == r.pgd);
                assert_eq!(r.global == r.local, r.ngd == r.pgd);
                assert_eq!(r.ngd + r.pgd + r.zdr, ts.len());
                assert_eq!(
                    balance(&ts.iter().rev().copied().collect::<Vec<_>>()).unwrap(),
                    r
                );
                for k in 0..=ts.len() {
                    let a = balance(&ts[..k]).unwrap();
                    let b = balance(&ts[k..]).unwrap();
                    assert_eq!(
                        (
                            a.ngd + b.ngd,
                            a.pgd + b.pgd,
                            a.zdr + b.zdr,
                            a.delta_sum + b.delta_sum
                        ),
                        (r.ngd, r.pgd, r.zdr, r.delta_sum)
                    );
                }
                if n <= 4 {
                    let twice = ts.iter().chain(ts.iter()).copied().collect::<Vec<_>>();
                    let d = balance(&twice).unwrap();
                    assert_eq!(
                        (d.ngd, d.pgd, d.delta_sum),
                        (2 * r.ngd, 2 * r.pgd, 2 * r.delta_sum)
                    );
                }
                total += 1;
            }
        }
        assert_eq!(total, 37449);
    }
    #[test]
    fn e8_supplied_signed_equations_preserve_negatives_and_scope() {
        let r = SignedBalance {
            local: 2,
            global: 0,
            ngd: 2,
            pgd: 0,
            zdr: 0,
            delta_sum: -2,
        };
        assert_eq!(validate_counts(r), Ok(()));
        assert_eq!(
            validate_counts(SignedBalance { delta_sum: 2, ..r }),
            Err(Refusal::SignedClassBalance)
        );
        assert_eq!(
            validate_counts(SignedBalance { delta_sum: 0, ..r }),
            Err(Refusal::SignedClassBalance)
        );
        assert_eq!(
            validate_counts(SignedBalance { local: 0, ..r }),
            Err(Refusal::SignedPassGap)
        );
        assert_eq!(
            validate_counts(SignedBalance {
                delta_sum: i128::MIN,
                ..r
            }),
            Err(Refusal::SignedClassBalance)
        );
        assert_eq!(
            validate_counts(SignedBalance {
                delta_sum: i128::MAX,
                ..r
            }),
            Err(Refusal::SignedClassBalance)
        );
        let max = usize::MAX;
        let signed = i128::try_from(max).unwrap();
        assert_eq!(
            validate_counts(SignedBalance {
                local: max,
                global: 0,
                ngd: max,
                pgd: 0,
                zdr: 0,
                delta_sum: -signed
            }),
            Ok(())
        );
        // Balanced equations admit different traces; the actual comparison must bind identity.
        assert_eq!(
            validate_counts(SignedBalance {
                local: 1,
                global: 1,
                ngd: 0,
                pgd: 0,
                zdr: 2,
                delta_sum: 0
            }),
            Ok(())
        );
    }
    #[test]
    #[ignore = "requires pinned Lean; reuses exact E6/E2 fixtures with fresh generation"]
    fn e8_actual_lean_comparison() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .find(|p| p.join("lakefile.toml").is_file())
            .expect("repository root containing lakefile.toml")
            .to_path_buf();
        let a = super::super::lggr_zero_gate::comparison_text();
        let b = super::super::lggr_count_gap::comparison_text();
        for (p, t) in [
            (
                "dag/derivations/09_information/der_9110/evidence/comparison.tsv",
                &a,
            ),
            (
                "dag/derivations/09_information/der_9106/evidence/comparison.tsv",
                &b,
            ),
        ] {
            assert_eq!(
                std::fs::read_to_string(root.join(p))
                    .unwrap()
                    .replace("\r\n", "\n"),
                *t
            );
        }
        let ar: Vec<String> = a.lines().map(str::to_owned).collect();
        let br: Vec<String> = b.lines().map(str::to_owned).collect();
        assert_eq!(ar.len(), 37449);
        assert_eq!(br.len(), ar.len());
        for (aa, bb) in ar.iter().zip(&br) {
            let aa: Vec<_> = aa.split(' ').collect();
            let bb: Vec<_> = bb.split(' ').collect();
            let n = aa[0].parse::<u32>().unwrap();
            let code = aa[1].parse::<u32>().unwrap();
            assert_eq!(&aa[..2], &bb[..2]);
            let r = balance(&sample(n, code)).unwrap();
            assert_eq!(
                (
                    r.ngd.to_string(),
                    r.pgd.to_string(),
                    r.zdr.to_string(),
                    r.delta_sum.to_string()
                ),
                (aa[4].into(), aa[5].into(), aa[6].into(), aa[7].into())
            );
            assert_eq!(
                (
                    r.local.to_string(),
                    r.global.to_string(),
                    r.delta_sum.to_string(),
                    r.delta_sum.to_string()
                ),
                (bb[2].into(), bb[3].into(), bb[4].into(), bb[5].into())
            );
        }
        let pa = root.join(".lake/e8-fresh-e6.tsv");
        let pb = root.join(".lake/e8-fresh-e2.tsv");
        std::fs::write(&pa, &a).unwrap();
        std::fs::write(&pb, &b).unwrap();
        let build = std::process::Command::new("lake")
            .args(["build", "WitnessedDifference.LggrISignedBalance"])
            .current_dir(&root)
            .output()
            .unwrap();
        assert!(
            build.status.success(),
            "{}{}",
            String::from_utf8_lossy(&build.stdout),
            String::from_utf8_lossy(&build.stderr)
        );
        let run = |p: &std::path::Path, q: &std::path::Path| {
            std::process::Command::new("lake")
                .args([
                    "env",
                    "lean",
                    "--run",
                    "fm/lean/ProofChecks/DerivationSources/N09Information/Der9112/Evidence/E8Oracle.lean",
                ])
                .arg(p)
                .arg(q)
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
        assert_eq!(String::from_utf8(good.stdout).unwrap().trim(),"E8 VERIFIED: 37449 lists; signed PGD-minus-NGD balance, pass gap, zero-balance iff and exact source/Omega occurrences agree on reused E6/E2 fixtures");
        let changes: Vec<(&str, bool, usize, Vec<(usize, &str)>, &str)> = vec![
            (
                "reversed_sign",
                false,
                7,
                vec![(7, "1")],
                "signed class balance",
            ),
            (
                "unsigned_saturation",
                false,
                7,
                vec![(7, "0")],
                "signed class balance",
            ),
            (
                "absolute_cancellation",
                false,
                23,
                vec![(7, "2")],
                "signed class balance",
            ),
            ("omit_pgd", false, 2, vec![(5, "0")], "signed class balance"),
            ("omit_ngd", false, 7, vec![(4, "0")], "signed class balance"),
            (
                "balanced_false_classes",
                false,
                23,
                vec![(4, "0"), (5, "0")],
                "class counts",
            ),
            (
                "occurrence_flags",
                false,
                23,
                vec![(8, "0,0")],
                "occurrence flags",
            ),
            ("wrong_pass_gap", true, 7, vec![(4, "1")], "signed pass gap"),
            (
                "cross_table_sum",
                true,
                7,
                vec![(5, "0")],
                "cross-table signed sum",
            ),
            (
                "balanced_false_pass_counts",
                true,
                7,
                vec![(2, "2"), (3, "1")],
                "local count",
            ),
            (
                "pointwise_sign",
                true,
                7,
                vec![(6, "1")],
                "pointwise defects",
            ),
            (
                "deduplicated_classes",
                false,
                63,
                vec![(4, "1"), (7, "-1")],
                "cross-table signed sum",
            ),
        ];
        let mut mutants = Vec::new();
        for (label, second, row, changes, expected) in changes {
            let mut rows = if second { br.clone() } else { ar.clone() };
            let mut fields: Vec<_> = rows[row].split(' ').map(str::to_owned).collect();
            for (field, value) in changes {
                assert_ne!(fields[field], value);
                fields[field] = value.into();
            }
            rows[row] = fields.join(" ");
            mutants.push((label, second, rows.join("\n") + "\n", expected));
        }
        mutants.push((
            "missing",
            false,
            ar[..ar.len() - 1].join("\n") + "\n",
            "sample coverage",
        ));
        let mut swapped = br.clone();
        swapped.swap(0, 1);
        mutants.push((
            "cross_identity",
            true,
            swapped.join("\n") + "\n",
            "cross-table identity/order",
        ));
        for (label, second, text, expected) in mutants {
            let p = root.join(format!(".lake/e8-mutant-{label}.tsv"));
            std::fs::write(&p, text).unwrap();
            let bad = if second { run(&pa, &p) } else { run(&p, &pb) };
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
