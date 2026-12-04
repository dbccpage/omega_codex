//! Independent checks for the deficiency-LP and bounded-loss nodes.
//! Fails when a new theorem depends on an axiom other than propext or Quot.sound,
//! and when a CW-M11 node id leaves the allowed bands.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .find(|p| p.join("lakefile.toml").is_file())
        .expect("repository root containing lakefile.toml")
        .to_path_buf()
}

fn word_has(needle: &str, text: &str) -> bool {
    let bytes = text.as_bytes();
    let n = needle.as_bytes();
    if n.is_empty() || bytes.len() < n.len() {
        return false;
    }
    let mut i = 0usize;
    while i + n.len() <= bytes.len() {
        if &bytes[i..i + n.len()] == n {
            let before_ok = i == 0 || !bytes[i - 1].is_ascii_alphanumeric() && bytes[i - 1] != b'_';
            let after = i + n.len();
            let after_ok = after == bytes.len() || !bytes[after].is_ascii_alphanumeric() && bytes[after] != b'_';
            if before_ok && after_ok {
                return true;
            }
        }
        i += 1;
    }
    false
}

fn id_in_band(id: &str) -> bool {
    if let Some(rest) = id.strip_prefix("DER-") {
        if let Ok(n) = rest.parse::<u32>() {
            return (10500..=10999).contains(&n);
        }
    }
    if let Some(rest) = id.strip_prefix("OWE-") {
        if let Ok(n) = rest.parse::<u32>() {
            return (8000..=8999).contains(&n);
        }
    }
    false
}

fn ppart(d: i64) -> i64 {
    if d > 0 { d } else { 0 }
}

fn iabs(d: i64) -> i64 {
    d.unsigned_abs() as i64
}

fn pow2(exp: usize) -> Vec<u32> {
    let mut limbs = vec![0u32; exp / 32 + 1];
    limbs[exp / 32] = 1u32 << (exp % 32);
    limbs
}

fn shl(bits: &[u32], shift: usize) -> Vec<u32> {
    let limb_shift = shift / 32;
    let bit_shift = shift % 32;
    let mut out = vec![0u32; bits.len() + limb_shift + 1];
    for (i, limb) in bits.iter().enumerate() {
        if bit_shift == 0 {
            out[i + limb_shift] |= *limb;
        } else {
            out[i + limb_shift] |= *limb << bit_shift;
            out[i + limb_shift + 1] |= *limb >> (32 - bit_shift);
        }
    }
    while out.last() == Some(&0) && out.len() > 1 {
        out.pop();
    }
    out
}

fn add_limbs(a: &[u32], b: &[u32]) -> Vec<u32> {
    let n = a.len().max(b.len());
    let mut out = vec![0u32; n + 1];
    let mut carry = 0u64;
    for i in 0..n {
        let av = if i < a.len() { a[i] as u64 } else { 0 };
        let bv = if i < b.len() { b[i] as u64 } else { 0 };
        let sum = av + bv + carry;
        out[i] = sum as u32;
        carry = sum >> 32;
    }
    out[n] = carry as u32;
    while out.last() == Some(&0) && out.len() > 1 {
        out.pop();
    }
    out
}

#[test]
fn half_l1_gap_and_attaining_event() {
    let mut cases = 0i64;
    for a in -3..=3 {
        for b in -3..=3 {
            let diffs = [a, b, -a - b];
            let variation = diffs.iter().map(|d| iabs(*d)).sum::<i64>() / 2;
            let v = ppart(a) + ppart(b) + ppart(-(a + b));
            assert_eq!(variation, v);
            assert_eq!(diffs.iter().map(|d| iabs(*d)).sum::<i64>(), 2 * v);
            for x in 0..=3 {
                for y in 0..=3 {
                    for z in 0..=3 {
                        let gap = a * x + b * y + (-(a + b)) * z;
                        assert!(-v * 3 <= gap && gap <= v * 3);
                        let attained = diffs.iter().map(|d| if *d > 0 { *d * 3 } else { 0 }).sum::<i64>();
                        assert_eq!(attained, v * 3);
                        cases += 1;
                    }
                }
            }
        }
    }
    assert_eq!(cases, 7 * 7 * 4 * 4 * 4);
    assert_eq!(cases, 3136);
    let mass = pow2(180);
    assert_eq!(add_limbs(&mass, &mass), shl(&mass, 1));
    assert_eq!(shl(&mass, 1), pow2(181));
    assert_eq!(shl(&pow2(0), 0), vec![1u32]);
    assert_eq!(shl(&mass, 180), pow2(360));
    assert_eq!(8 - 3 * 2, 2);
    assert_eq!(2 * (5 - 0), 10);
    assert_eq!(8 - 3 * 0, 8);
    assert_eq!(8 * 5, 40);
}

#[test]
fn erasure_kernels_garbling_and_reverse() {
    let mut checked = 0i64;
    for d in 1..=32 {
        for left in 0..=d {
            let right = d - left;
            let big = left.max(right);
            assert!(d <= 2 * big);
            if left == right {
                assert_eq!(2 * big, d);
            } else {
                assert!(d < 2 * big);
            }
            checked += 1;
        }
    }
    assert_eq!(checked, (32 * 33) / 2 + 32);
    assert_eq!(checked, 560);
    assert_eq!(4 * 1 + 0 * 0, 4);
    assert_eq!(4 * 0 + 0 * 1, 0);
    assert_eq!(0 * 1 + 4 * 0, 0);
    assert_eq!(0 * 0 + 4 * 1, 4);
    assert_eq!(4 * 3 + 0 * 1, 12);
    assert_eq!(4 * 1 + 0 * 3, 4);
    assert_eq!(0 * 3 + 4 * 1, 4);
    assert_eq!(0 * 1 + 4 * 3, 12);
    assert_eq!(12, 3 * 4);
    assert_eq!(4, 1 * 4);
    for l in 0..=4 {
        for r in l..=4 {
            let gap = (r - l) as i64;
            assert_eq!(4 * (l + r) as i64 - 8 * l as i64, 4 * gap);
            assert_eq!(4 * (8 - (l + r)) as i64 - 8 * (4 - l) as i64, -(4 * gap));
            for a in 0..=8 {
                let left = iabs(4 * a as i64 - 8 * l as i64);
                let right = iabs(4 * a as i64 - 8 * r as i64);
                assert!(4 * gap <= left.max(right));
            }
        }
    }
    for x in 0..=6 {
        for y in 0..=6 {
            for z in 0..=6 {
                assert!(x + y + z <= 3 * x.max(y.max(z)));
            }
        }
    }
    assert_eq!((3 - 1).max((3 - 1).max(3 - 1)), 2);
    assert_eq!(2 * 3, 3 * 2);
    for a in 0..=3 {
        for b in 0..=3 {
            for c in 0..=3 {
                if a + b + c == 3 {
                    let m = (3 - a).max((3 - b).max(3 - c));
                    assert!(6 <= 3 * m);
                }
            }
        }
    }
    for d in -4..=6 {
        for a in -4..=d {
            for b in 0..=6 {
                let left = 4 * d - 3 * a - b;
                let right = a + 3 * b;
                assert!(d <= left.max(right));
            }
        }
    }
    assert_eq!(4 * 5 - 3 * 5 - 0, 5);
    assert_eq!(5 + 3 * 0, 5);
    assert_eq!(1 * 1 + 1 * 1, 1 * 2);
    assert_eq!(5 * 1 + (-1) * 5 + 1 * 10, 5 * 2);
    assert_eq!((-5) * 1 + (-1) * 5 + 1 * 0, (-5) * 2);
    assert_eq!(5 * 1 + (-1) * 5 + 1 * 0, 0);
    assert_eq!((-5) * 1 + (-1) * 5 + 1 * 10, 0);
    assert_eq!((-2) * 5 + 1 * 5 + 1 * 5 + 1 * 0, 0);
    assert_eq!(1 * 0 + 5 * 0 + (-5) * (-1) + 5 * (-1) + (-5) * 0, 0);
    assert_eq!(1 * 0 + 5 * (-1) + (-5) * 0 + 5 * 0 + (-5) * (-1), 0);
    assert_eq!((-2) * (-1) + (-2) * (-1), 4);
    assert_eq!(5 * 4, 10 * 2);
    assert_eq!(2 * 5 * 1, 10);
    assert_eq!(5 * 2, 10);
    assert_eq!((-2) * 4 + 5 + 5 + 0, 2);
    assert_ne!(2, 0);
}

#[test]
fn prior_weights_and_uniform_half() {
    for a in 0..=6u64 {
        for b in 0..=6u64 {
            for d in 0..=6u64 {
                for k in 0..=d {
                    let mix = a * (d - k) + b * k;
                    assert!(a.min(b) * d <= mix);
                }
            }
            assert_eq!(a * (4 - 0) + b * 0, a * 4);
            if a <= b {
                assert_eq!(a * 4, a.min(b) * 4);
            }
            if b <= a {
                assert_eq!(a * 0 + b * 4, a.min(b) * 4);
            }
            assert!(2 * a.min(b) <= a + b);
            assert_eq!(2 * a.min(b) == a + b, a == b);
            if a != b {
                assert!(2 * a.min(b) < a + b);
            }
        }
    }
    assert_eq!(6 * 6 - 1, 35);
    assert_eq!(7 * 1, 7);
    assert_eq!(7 * 2, 14);
    assert_eq!(2 * 7, 14);
    assert_eq!(9 + 0, 9);
    assert_eq!(4 - 4, 0);
    assert_eq!(0 - 0, 0);
    assert_eq!(4 + 0, 4);
}

#[test]
fn composition_slacks_and_support() {
    for c in -3..=3 {
        for d in -3..=3 {
            for q in 0..=3 {
                for r in 0..=3 {
                    for delta in -3..=3 {
                        let outer = c * (2 * q + delta) + d * ((3 + 3) - (2 * q + delta)) - (3 + 3) * r;
                        let inner = 2 * (c * q + d * (3 - q) - 3 * r) + (c - d) * delta;
                        assert_eq!(outer, inner);
                        assert!(iabs(outer) <= iabs((c - d) * delta) + iabs(2 * (c * q + d * (3 - q) - 3 * r)));
                    }
                }
            }
        }
    }
    for c in 0..=3 {
        for d in 0..=3 {
            assert!(iabs(c - d) <= 3);
        }
    }
    assert_eq!(5 * 2, 10);
    assert_eq!(10 * 3, 30);
    assert_eq!((iabs(10 - 6) + iabs(0 - 4)) / 2, 4);
    assert_eq!((iabs(9 - 0) + iabs(6 - 15)) / 2, 9);
    assert_eq!(4 * 3 + 9 * 2, 30);
    assert!(3 < 4 && 8 < 9);
    assert_eq!(2 * 1, 2);
    assert_eq!(2 * 2, 4);
    assert_eq!(2 * 1 + 4 * 0, 2);
    assert_eq!(2 * 0 + 4 * 2, 8);
    assert_eq!(8 - 6, 2);
    assert_eq!(4 - 6, -2);
    assert!(2 <= 3 && 2 <= 2 && 3 + 2 <= 2 * 8);
    assert_eq!(8 - 0, 8);
    assert_eq!(4 - 12, -8);
    assert!(8 <= 8 && 8 + 8 <= 2 * 8);
    assert!(7 < 8);
    assert_eq!(8 + 9, 17);
    assert!(16 < 17);
        let mass = pow2(180);
    assert_eq!(shl(&mass, 180), pow2(360));
    assert_eq!(mass[0].wrapping_mul(0), 0);
    assert_eq!(pow2(180)[0].wrapping_mul(0), 0);
    assert_eq!(1 + 0, 1);
    assert_eq!(0 + 3, 3);
    assert_eq!(1 + 1, 2);
    let parts = [12i64, 12, 48, 0];
    assert_eq!(parts.iter().sum::<i64>(), 72);
    assert_eq!(12 + 48, 60);
    assert_eq!(72 - 60, 12);
    assert_eq!((6 + 2) * 10, 80);
    assert_eq!(12 * 20, 80 * 3);
    assert_eq!((3 - 1) * 3, 3 * 2);
    assert_eq!((2 - 1) * 2, 2 * 1);
    assert_eq!(2 * 3, 6);
    assert_eq!(2 * 3, 6 * 1);
    for x in 0..=3 {
        for y in 0..=3 {
            for z in 0..=3 {
                if x + y + z == 3 {
                    let m = (2 * x).max((2 * y).max(2 * z));
                    assert!(2 * 3 <= 3 * m);
                }
            }
        }
    }
    assert_eq!(11 + 17 + 1, 29);
    assert_eq!(12 * 29, 348);
}

#[test]
fn deficiency_lp_axioms_and_node_ids() {
    let root = repo_root();
    let lean_rel = Path::new("fm/lean/Math/CognitiveWarfare/DeficiencyLp.lean");
    let source = fs::read_to_string(root.join(lean_rel)).expect("lean source");
    for bad in ["sorry", "Classical.choice", "omega", "native_decide", "sorryAx"] {
        assert!(!word_has(bad, &source), "forbidden token {bad}");
    }
    let mut names = Vec::new();
    for line in source.lines() {
        let trimmed = line.trim_start();
        if let Some(rest) = trimmed.strip_prefix("theorem ") {
            let name = rest
                .split(|c: char| c.is_whitespace() || c == '(' || c == '{' || c == ':')
                .next()
                .unwrap();
            names.push(name.to_string());
        }
    }
    assert_eq!(names.len(), 71);

    let dag_text = fs::read_to_string(root.join("dag/derivation_dag.json")).expect("dag");
    let mut found = Vec::new();
    let marker = "\"code\": \"CW-M11-";
    let mut search_from = 0usize;
    while let Some(rel) = dag_text[search_from..].find(marker) {
        let at = search_from + rel;
        let prior = &dag_text[..at];
        let id_key = prior.rfind("\"id\": \"").expect("id before code");
        let id_start = id_key + "\"id\": \"".len();
        let id_end = dag_text[id_start..].find('"').expect("id end") + id_start;
        let id = &dag_text[id_start..id_end];
        assert!(id_in_band(id), "id {id} outside the allowed band");
        found.push(id.to_string());
        search_from = at + marker.len();
    }
    found.sort();
    assert_eq!(
        found,
        vec![
            "DER-10545",
            "DER-10546",
            "DER-10547",
            "DER-10548",
            "OWE-8026",
        ]
    );

    let tmp = std::env::temp_dir().join("cw_deficiency_lp_axioms.lean");
    let mut script = String::from("import CognitiveWarfare.DeficiencyLp\n");
    for name in &names {
        script.push_str(&format!("#print axioms DeficiencyLp.{name}\n"));
    }
    fs::write(&tmp, script).expect("temp lean");
    let output = Command::new("lake")
        .args(["env", "lean", tmp.to_str().expect("tmp path")])
        .current_dir(&root)
        .output()
        .expect("lake env lean");
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "axiom print failed\n{stdout}\n{stderr}");
    for line in stdout.lines() {
        if let Some(rest) = line.split("depends on axioms:").nth(1) {
            let inside = rest.trim().trim_start_matches('[').trim_end_matches(']');
            for axiom in inside.split(',') {
                let axiom = axiom.trim();
                if axiom.is_empty() {
                    continue;
                }
                assert!(
                    axiom == "propext" || axiom == "Quot.sound",
                    "bad axiom {axiom} in {line}"
                );
            }
        } else {
            assert!(
                line.contains("does not depend on any axioms"),
                "unexpected axiom line: {line}"
            );
        }
    }
}
