//! E12: full defect-packet descent on the exact diagnostic quotient.
//! Reuses the existing finite quotient/factor engine; target enumeration is reversed.
use super::lggr_cancellation::Triple;
use super::lggr_local_quotient::{source_point, target_point};
use crate::spine::distinction::{unary_congruent, unary_factor, FinKernel, Rel};
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Packet {
    pub delta: i8,
    pub ngd: bool,
    pub pgd: bool,
    pub zdr: bool,
    pub egd: bool,
}
pub fn packet(t: Triple) -> Packet {
    let local = t.left && t.right;
    Packet {
        delta: i8::from(t.global) - i8::from(local),
        ngd: local && !t.global,
        pgd: !local && t.global,
        zdr: local == t.global,
        egd: local != t.global,
    }
}
pub fn source_kernel() -> FinKernel {
    let local = |i| {
        let t = source_point(i);
        u8::from(t.left) * u8::from(t.right)
    };
    FinKernel {
        n: 8,
        delta: (0..8)
            .map(|i| {
                (0..8)
                    .map(|j| {
                        u8::from(
                            local(i) == local(j)
                                && source_point(i).global == source_point(j).global,
                        )
                    })
                    .collect()
            })
            .collect(),
        zero: vec![false, true],
    }
}
pub fn target_setoid() -> Rel {
    Rel::from_fn(8, |i, j| {
        let x = target_point(i);
        let y = target_point(j);
        (x.left && x.right, x.global) == (y.left && y.right, y.global)
    })
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    Shape,
    NotEquivalence,
    Conflict,
    InvalidClass,
}
/// Factorability of supplied values does not establish their truth on the traces.
pub fn factor_packet(s: Rel, values: &[Packet]) -> Result<Vec<Option<Packet>>, Refusal> {
    if s.points() != 8 || values.len() != 8 {
        return Err(Refusal::Shape);
    }
    if !s.is_equivalence() {
        return Err(Refusal::NotEquivalence);
    }
    let columns: [Vec<u8>; 5] = [
        values
            .iter()
            .map(|p| (i16::from(p.delta) + 128) as u8)
            .collect(),
        values.iter().map(|p| u8::from(p.ngd)).collect(),
        values.iter().map(|p| u8::from(p.pgd)).collect(),
        values.iter().map(|p| u8::from(p.zdr)).collect(),
        values.iter().map(|p| u8::from(p.egd)).collect(),
    ];
    let tables = columns
        .iter()
        .map(|c| unary_factor(s, c).ok_or(Refusal::Conflict))
        .collect::<Result<Vec<_>, _>>()?;
    Ok((0..8)
        .map(|i| {
            tables[0][i].map(|d| Packet {
                delta: (i16::from(d) - 128) as i8,
                ngd: tables[1][i].unwrap() == 1,
                pgd: tables[2][i].unwrap() == 1,
                zdr: tables[3][i].unwrap() == 1,
                egd: tables[4][i].unwrap() == 1,
            })
        })
        .collect())
}
pub fn to_target_class(label: usize) -> Result<usize, Refusal> {
    let s = source_kernel();
    if label >= 8 || s.class_of(label) != label {
        return Err(Refusal::InvalidClass);
    }
    Ok(target_setoid().class_label(7 - label))
}
pub fn to_source_class(label: usize) -> Result<usize, Refusal> {
    let t = target_setoid();
    if label >= 8 || t.class_label(label) != label {
        return Err(Refusal::InvalidClass);
    }
    Ok(source_kernel().class_of(7 - label))
}
fn values(code: u32) -> Vec<u8> {
    (0..8).map(|i| ((code >> i) & 1) as u8).collect()
}
fn decisions(v: &[u8]) -> [bool; 4] {
    let s = source_kernel().zero_rel();
    let t = target_setoid();
    let r: Vec<_> = v.iter().rev().copied().collect();
    [
        unary_congruent(s, v),
        unary_factor(s, v).is_some(),
        unary_congruent(t, &r),
        unary_factor(t, &r).is_some(),
    ]
}
fn b(x: bool) -> u8 {
    u8::from(x)
}
pub fn comparison_text() -> String {
    let s = source_kernel();
    let t = target_setoid();
    let sv: Vec<_> = (0..8).map(|i| packet(source_point(i))).collect();
    let tv: Vec<_> = (0..8).map(|i| packet(target_point(i))).collect();
    let sf = factor_packet(s.zero_rel(), &sv).unwrap();
    let tf = factor_packet(t, &tv).unwrap();
    let mut out = String::new();
    for i in 0..8 {
        let x = source_point(i);
        let p = sv[i];
        let sc = s.class_of(i);
        let tc = t.class_label(7 - i);
        assert_eq!(sf[sc], Some(p));
        assert_eq!(tf[tc], Some(p));
        out += &format!(
            "C {i} {} {sc} {tc} {} {} {} {} {} {} {} {} {}\n",
            7 - i,
            to_source_class(to_target_class(sc).unwrap()).unwrap(),
            to_target_class(to_source_class(tc).unwrap()).unwrap(),
            b(x.left && x.right),
            b(x.global),
            p.delta,
            b(p.ngd),
            b(p.pgd),
            b(p.zdr),
            b(p.egd)
        );
    }
    let coarse = super::lggr_local_quotient::source_kernel().zero_rel();
    for i in 0..8 {
        for j in 0..8 {
            out += &format!(
                "P {i} {j} {} {} {} {}\n",
                b(s.zero_rel().holds(i, j)),
                b(t.holds(7 - i, 7 - j)),
                b(coarse.holds(i, j)),
                b(sv[i] == sv[j])
            );
        }
    }
    for code in 0..256 {
        let ds = decisions(&values(code));
        out += &format!(
            "B {code} {} {} {} {}\n",
            b(ds[0]),
            b(ds[1]),
            b(ds[2]),
            b(ds[3])
        );
    }
    out
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn e12_full_packet_and_exact_classes() {
        let s = source_kernel();
        let t = target_setoid();
        assert!(s.laws_hold() && t.is_equivalence());
        assert_eq!((s.class_count(), t.class_count()), (4, 4));
        let expected = [
            (0, false, false, true, false),
            (1, false, true, false, true),
            (0, false, false, true, false),
            (1, false, true, false, true),
            (0, false, false, true, false),
            (1, false, true, false, true),
            (-1, true, false, false, true),
            (0, false, false, true, false),
        ];
        for i in 0..8 {
            let p = packet(source_point(i));
            assert_eq!((p.delta, p.ngd, p.pgd, p.zdr, p.egd), expected[i]);
            assert_eq!(
                to_source_class(to_target_class(s.class_of(i)).unwrap()),
                Ok(s.class_of(i))
            );
            assert_eq!(
                to_target_class(to_source_class(t.class_label(i)).unwrap()),
                Ok(t.class_label(i))
            );
            for j in 0..8 {
                assert_eq!(s.zero_rel().holds(i, j), t.holds(7 - i, 7 - j));
                if s.zero_rel().holds(i, j) {
                    assert_eq!(p, packet(source_point(j)));
                }
            }
        }
        assert!(!s.zero_rel().holds(7, 6));
        assert!(super::super::lggr_local_quotient::source_kernel()
            .zero_rel()
            .holds(7, 6));
        // The complete packet has three values: it does not determine all four diagnostic classes.
        assert_eq!(packet(source_point(0)), packet(source_point(7)));
        assert!(!s.zero_rel().holds(0, 7));
        for i in [0, 1, 2, 3, 4, 5, 6, 7, 8, usize::MAX] {
            assert_eq!(to_target_class(i).is_ok(), [0, 1, 6, 7].contains(&i));
            assert_eq!(to_source_class(i).is_ok(), [0, 1, 2, 3].contains(&i));
        }
    }
    #[test]
    fn e12_factor_constructor_checks_every_field() {
        let s = source_kernel().zero_rel();
        let v: Vec<_> = (0..8).map(|i| packet(source_point(i))).collect();
        let table = factor_packet(s, &v).unwrap();
        for i in 0..8 {
            assert_eq!(table[s.class_label(i)], Some(v[i]));
        }
        for field in 0..5 {
            let mut bad = v.clone();
            let p = &mut bad[2];
            match field {
                0 => p.delta = 1,
                1 => p.ngd = !p.ngd,
                2 => p.pgd = !p.pgd,
                3 => p.zdr = !p.zdr,
                _ => p.egd = !p.egd,
            };
            assert_eq!(factor_packet(s, &bad), Err(Refusal::Conflict));
        }
        assert_eq!(factor_packet(s, &v[..7]), Err(Refusal::Shape));
        assert_eq!(factor_packet(Rel::identity(7), &v), Err(Refusal::Shape));
        let broken = Rel::from_fn(8, |i, j| i == j || (i == 0 && j == 1));
        assert_eq!(factor_packet(broken, &v), Err(Refusal::NotEquivalence));
        for d in [i8::MIN, i8::MAX] {
            let mut w = v.clone();
            for i in [0, 2, 4] {
                w[i].delta = d;
            }
            let f = factor_packet(s, &w).unwrap();
            assert_eq!(f[s.class_label(0)].unwrap().delta, d);
        }
    }
    #[test]
    fn e12_factorability_is_separate_from_trace_truth() {
        let s = source_kernel().zero_rel();
        let v: Vec<_> = (0..8).map(|i| packet(source_point(i))).collect();
        let mut wrong = v.clone();
        for i in [0, 2, 4] {
            wrong[i].ngd = true;
        }
        assert!(factor_packet(s, &wrong).is_ok());
        assert_ne!(wrong[0], packet(source_point(0)));
        let coarse = super::super::lggr_local_quotient::source_kernel().zero_rel();
        assert_eq!(factor_packet(coarse, &v), Err(Refusal::Conflict));
        let mut arbitrary = v.clone();
        arbitrary[2].delta = 42;
        assert!(factor_packet(Rel::identity(8), &arbitrary).is_ok());
        assert_eq!(factor_packet(s, &arbitrary), Err(Refusal::Conflict));
    }
    #[test]
    fn e12_exhaustive_boolean_readout_factors() {
        let s = source_kernel().zero_rel();
        let coarse = super::super::lggr_local_quotient::source_kernel().zero_rel();
        let (mut diagnostic_count, mut local_count) = (0, 0);
        for code in 0..256 {
            let v = values(code);
            let ds = decisions(&v);
            assert!(ds.iter().all(|d| *d == ds[0]));
            if ds[0] {
                diagnostic_count += 1;
                let f = unary_factor(s, &v).unwrap();
                for i in 0..8 {
                    assert_eq!(f[s.class_label(i)], Some(v[i]));
                }
            }
            if unary_factor(coarse, &v).is_some() {
                local_count += 1;
            }
        }
        assert_eq!((diagnostic_count, local_count), (16, 4));
    }
    #[test]
    #[ignore = "requires pinned Lean; executes both quotient maps and full packet factors"]
    fn e12_actual_lean_comparison() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .find(|p| p.join("lakefile.toml").is_file())
            .expect("repository root containing lakefile.toml")
            .to_path_buf();
        let text = comparison_text();
        assert_eq!(text.lines().count(), 328);
        assert_eq!(
            std::fs::read_to_string(
                root.join("dag/derivations/09_information/der_9116/evidence/comparison.tsv")
            )
            .unwrap()
            .replace("\r\n", "\n"),
            text
        );
        let fresh = root.join(".lake/e12-fresh.tsv");
        std::fs::write(&fresh, &text).unwrap();
        let build = std::process::Command::new("lake")
            .args(["build", "WitnessedDifference.LggrIDiagnosticQuotient"])
            .current_dir(&root)
            .output()
            .unwrap();
        assert!(
            build.status.success(),
            "{}{}",
            String::from_utf8_lossy(&build.stdout),
            String::from_utf8_lossy(&build.stderr)
        );
        let run = |p: &std::path::Path| {
            std::process::Command::new("lake")
                .args([
                    "env",
                    "lean",
                    "--run",
                    "fm/lean/ProofChecks/DerivationSources/N09Information/Der9116/Evidence/E12Oracle.lean",
                ])
                .arg(p)
                .current_dir(&root)
                .output()
                .unwrap()
        };
        let good = run(&fresh);
        assert!(
            good.status.success(),
            "{}{}",
            String::from_utf8_lossy(&good.stdout),
            String::from_utf8_lossy(&good.stderr)
        );
        assert_eq!(String::from_utf8(good.stdout).unwrap().trim(),"E12 VERIFIED: 8 full packets; 64 pairs; 256 Boolean readouts; actual source/Omega quotient factors and both maps");
        let rows: Vec<_> = text.lines().map(str::to_owned).collect();
        let mut mutants = Vec::new();
        for (label, row, field, value, expected) in [
            ("carrier", 0, 2, "0", "carrier identity"),
            ("source_class", 0, 3, "1", "source class"),
            ("target_class", 0, 4, "0", "target class"),
            ("roundtrip", 0, 5, "1", "source roundtrip"),
            ("local", 0, 7, "1", "local readout"),
            ("global", 0, 8, "1", "global readout"),
            ("delta", 6, 9, "1", "full packet"),
            ("ngd", 6, 10, "0", "full packet"),
            ("pgd", 1, 11, "0", "full packet"),
            ("zdr", 7, 12, "0", "full packet"),
            ("egd", 6, 13, "0", "full packet"),
            ("relation", 8, 3, "0", "pair relation"),
            ("coarse", 8, 5, "0", "coarse refinement"),
            ("packet_equality", 15, 6, "0", "packet equality"),
            ("factor", 72, 3, "0", "factor decision"),
        ] {
            let mut m = rows.clone();
            let mut f: Vec<_> = m[row].split(' ').map(str::to_owned).collect();
            assert_ne!(f[field], value);
            f[field] = value.into();
            m[row] = f.join(" ");
            mutants.push((label, m.join("\n") + "\n", expected));
        }
        mutants.push((
            "coverage",
            rows[..rows.len() - 1].join("\n") + "\n",
            "row coverage",
        ));
        assert_eq!(mutants.len(), 16);
        for (label, body, expected) in mutants {
            let p = root.join(format!(".lake/e12-mutant-{label}.tsv"));
            std::fs::write(&p, body).unwrap();
            let bad = run(&p);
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
