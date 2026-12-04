//! Independent checks for probabilistic gluing and cycle repair.
//! Fails when a new theorem depends on an axiom other than propext or Quot.sound,
//! and when a CW-M12 node id leaves the allowed bands.

use num_bigint::BigUint;
use std::collections::BTreeSet;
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

const RAYS: [[i32; 4]; 18] = [
    [0, 0, 1, 0],
    [0, 0, 0, 1],
    [1, 1, 0, 0],
    [1, -1, 0, 0],
    [0, 1, 0, 0],
    [1, 0, 1, 0],
    [1, 0, -1, 0],
    [1, 0, 0, 1],
    [1, 0, 0, -1],
    [0, 0, 1, 1],
    [1, -1, 1, -1],
    [1, -1, -1, 1],
    [1, 1, 1, -1],
    [1, 1, -1, 1],
    [0, 1, 0, 1],
    [1, 1, -1, -1],
    [1, -1, 1, 1],
    [0, 1, 1, 0],
];

const ENDPOINTS: [(usize, usize); 18] = [
    (0, 2), (0, 1), (0, 3), (0, 4),
    (1, 2), (1, 5), (1, 6), (2, 7),
    (2, 8), (3, 4), (3, 7), (3, 5),
    (4, 6), (4, 8), (5, 6), (5, 7),
    (6, 8), (7, 8),
];

const LATER: [[usize; 4]; 9] = [
    [0, 1, 2, 3],
    [4, 1, 5, 6],
    [4, 0, 7, 8],
    [2, 9, 10, 11],
    [3, 9, 12, 13],
    [5, 14, 11, 15],
    [6, 14, 12, 16],
    [7, 17, 10, 15],
    [8, 17, 13, 16],
];

const EARLIER: [[usize; 4]; 9] = [
    [1, 0, 2, 3],
    [1, 4, 5, 6],
    [11, 10, 2, 9],
    [11, 15, 5, 14],
    [0, 4, 7, 8],
    [10, 15, 7, 17],
    [3, 9, 12, 13],
    [6, 14, 12, 16],
    [8, 17, 13, 16],
];

const REMAP: [usize; 9] = [0, 1, 3, 5, 2, 7, 4, 6, 8];

fn bit(n: u32, i: u32) -> bool {
    ((n >> i) & 1) == 1
}

fn holds(a: bool, b: bool, u: bool) -> bool {
    (a != b) == u
}

fn dot(x: [i32; 4], y: [i32; 4]) -> i32 {
    x.iter().zip(y).map(|(a, b)| a * b).sum()
}

fn det3(a: [i32; 3], b: [i32; 3], c: [i32; 3]) -> i32 {
    a[0] * (b[1] * c[2] - b[2] * c[1])
        + a[1] * (b[2] * c[0] - b[0] * c[2])
        + a[2] * (b[0] * c[1] - b[1] * c[0])
}

fn normal(x: [i32; 4], y: [i32; 4], z: [i32; 4]) -> [i32; 4] {
    [
        det3([x[1], x[2], x[3]], [y[1], y[2], y[3]], [z[1], z[2], z[3]]),
        -det3([x[0], x[2], x[3]], [y[0], y[2], y[3]], [z[0], z[2], z[3]]),
        det3([x[0], x[1], x[3]], [y[0], y[1], y[3]], [z[0], z[1], z[3]]),
        -det3([x[0], x[1], x[2]], [y[0], y[1], y[2]], [z[0], z[1], z[2]]),
    ]
}

#[test]
fn triangle_census() {
    let mut even = 0u32;
    for mask in 0..8u32 {
        let mut any = false;
        for assign in 0..8u32 {
            let sat = holds(bit(assign, 0), bit(assign, 1), bit(mask, 0))
                && holds(bit(assign, 1), bit(assign, 2), bit(mask, 1))
                && holds(bit(assign, 2), bit(assign, 0), bit(mask, 2));
            any |= sat;
        }
        let mut pair_ok = true;
        for pair in 0..3u32 {
            let mut found = false;
            for assign in 0..8u32 {
                let e0 = holds(bit(assign, 0), bit(assign, 1), bit(mask, 0));
                let e1 = holds(bit(assign, 1), bit(assign, 2), bit(mask, 1));
                let e2 = holds(bit(assign, 2), bit(assign, 0), bit(mask, 2));
                let sat = match pair {
                    0 => e0 && e1,
                    1 => e1 && e2,
                    _ => e2 && e0,
                };
                found |= sat;
            }
            pair_ok &= found;
        }
        assert!(pair_ok);
        let parity = {
            let ab = bit(mask, 0) != bit(mask, 1);
            !(ab != bit(mask, 2))
        };
        assert_eq!(any, parity);
        if parity {
            even += 1;
        }
        for edge in 0..3u32 {
            for side in 0..2u32 {
                for value in 0..2u32 {
                    let mut found = false;
                    for assign in 0..8u32 {
                        let a = bit(assign, 0);
                        let b = bit(assign, 1);
                        let c = bit(assign, 2);
                        let e0 = holds(a, b, bit(mask, 0));
                        let e1 = holds(b, c, bit(mask, 1));
                        let e2 = holds(c, a, bit(mask, 2));
                        let want = value == 1;
                        let sat = match (edge, side) {
                            (0, 0) => e0 && (a == want),
                            (0, 1) => e0 && (b == want),
                            (1, 0) => e1 && (b == want),
                            (1, 1) => e1 && (c == want),
                            (2, 0) => e2 && (c == want),
                            (2, 1) => e2 && (a == want),
                            _ => false,
                        };
                        found |= sat;
                    }
                    assert!(found);
                }
            }
        }
    }
    assert!(!any_sat(7));
    assert_eq!(even, 4);
}

fn any_sat(mask: u32) -> bool {
    (0..8u32).any(|assign| {
        holds(bit(assign, 0), bit(assign, 1), bit(mask, 0))
            && holds(bit(assign, 1), bit(assign, 2), bit(mask, 1))
            && holds(bit(assign, 2), bit(assign, 0), bit(mask, 2))
    })
}

#[test]
fn cycle_prices_chsh_and_biased_rows() {
    for n in 3..=8u32 {
        let price = |i: u32| 2 + (i + 2) % n;
        let best = price(n - 2);
        assert_eq!(best, 2);
        for i in 0..n {
            assert!(best <= price(i));
            if i != n - 2 {
                assert!(best < price(i));
            }
        }
        assert_eq!(2 * n * n - n * (n - 1), n * (n + 1));
        assert_eq!(2 * 2 * (n + 1) * (3 * n), 2 * (n + 1) * (3 * 2 * n));
    }
    assert_eq!(20 - 4 * 3, 8);
    assert_eq!(8 * 5, 20 * 2);
    assert_eq!(2 * 8 * 5, 4 * 20);
    assert_eq!(25 + 25 + 25 + 81, 156);
    assert_eq!(250 - 156, 94);
    assert_eq!(94 * 125, 250 * 47);
    assert_eq!(2 * 47, 94);
    let mut grid = 0u32;
    for a in 0..11 {
        for b in 0..11 {
            for c in 0..11 {
                for d in 0..11 {
                    if a + b + c + d <= 10 {
                        grid += 1;
                    }
                }
            }
        }
    }
    assert_eq!(grid, 1001);
    assert_eq!(14 * 13 * 12 * 11, 24 * 1001);
    for k in 0..30u32 {
        assert_eq!(2 * k * 5, k * 10);
    }
    let mut positive = 0u32;
    for s in 0..16u32 {
        let score = (0..4u32)
            .map(|context| {
                let alice = (s >> (3 - (context >> 1))) & 1;
                let bob = (s >> (1 - (context & 1))) & 1;
                let outcome = alice * 2 + bob;
                let positive = if context == 3 {
                    outcome == 1 || outcome == 2
                } else {
                    outcome == 0 || outcome == 3
                };
                if positive { 1 } else { -1 }
            })
            .sum::<i32>();
        assert!(score == 2 || score == -2);
        if score == 2 {
            positive += 1;
        }
    }
    assert_eq!(positive, 8);
    for c in 0..4usize {
        for o in 0..4u32 {
            let hits = [0u32, 3, 12, 15]
                .into_iter()
                .filter(|s| {
                    let alice = (s >> (3 - (c as u32 >> 1))) & 1;
                    let bob = (s >> (1 - (c as u32 & 1))) & 1;
                    alice * 2 + bob == o
                })
                .count();
            assert_eq!(hits, 1);
        }
    }
    fn step20(lo: i32, hi: i32, p: i32) -> (i32, i32) {
        (0.max((lo - p).max(p - hi)), 20.min((hi + p).min(40 - lo - p)))
    }
    let run3 = |p0, p1, p2| {
        let s0 = step20(0, 0, p0);
        let s1 = step20(s0.0, s0.1, p1);
        step20(s1.0, s1.1, p2).0
    };
    assert_eq!(run3(20, 20, 20), 20);
    assert_eq!(run3(0, 0, 10), 10);
    assert_eq!(run3(1, 2, 15), 12);
    assert_eq!(2 * 2 * 1, 4);
    assert_eq!(2 * 0 * 1, 0);
    assert_eq!(2 * 4 * 3 * 5, 8 * 3 * 5);
    fn step3(lo: i32, hi: i32, mis: i32) -> (i32, i32) {
        (0.max((lo - mis).max(mis - hi)), 3.min((hi + mis).min(6 - lo - mis)))
    }
    let s0 = step3(0, 0, 0);
    let s1 = step3(s0.0, s0.1, 0);
    let close = step3(s1.0, s1.1, 2).0;
    assert_eq!(close, 2);
    fn mass_step(m: i32, lower: i32, upper: i32, t: [i32; 4]) -> (i32, i32) {
        let next_lower = 0.max((m - t[0] - t[2]).max((m - upper - t[0]).max(lower - t[2])));
        let next_upper = m.min((t[1] + t[3]).min((upper + t[1]).min(m - lower + t[3])));
        (next_lower, next_upper)
    }
    let b0 = mass_step(1, 1, 1, [2, 0, 0, 1]);
    let b1 = mass_step(1, b0.0, b0.1, [2, 0, 0, 1]);
    let interval = mass_step(1, b1.0, b1.1, [1, 1, 1, 0]);
    assert_eq!(interval, (0, 0));
    assert_eq!(2 * (1 - 0), close);
    assert_eq!(2 + 0 + 0 + 1, 3);
    assert_eq!(1 + 1 + 1 + 0, 3);
    let mut compositions = Vec::new();
    for a in 0..3u32 {
        for b in 0..(3 - a) {
            for c in 0..(3 - a - b) {
                let d = 2 - a - b - c;
                compositions.push((a, b, c, d));
            }
        }
    }
    assert_eq!(compositions.len(), 10);
    let mut consistent = 0u32;
    for a in &compositions {
        for b in &compositions {
            for c in &compositions {
                let right = |r: &(u32, u32, u32, u32)| r.1 + r.3;
                let left = |r: &(u32, u32, u32, u32)| r.2 + r.3;
                if right(a) == left(b) && right(b) == left(c) && right(c) == left(a) {
                    consistent += 1;
                }
            }
        }
    }
    assert_eq!(consistent, 40);
    assert_eq!(2 * 1 + 0, 2);
    assert_eq!(2 + 1, 3);
    assert_eq!(0 + 0, 0);
}

#[test]
fn separator_packing_and_components() {
    for x in 0..5u32 {
        for y in 0..5 {
            for z in 0..5 {
                assert_eq!((y + z) + (x + z) + (x + y), (x + y + z) + (x + y + z));
                assert_eq!(2 * ((y + z) + (x + z) + (x + y)), 4 * (x + y + z));
            }
        }
    }
    assert_eq!(3 * 1 * 2, 2 * 3);
    assert!(2 < 3);
    assert_eq!(4, 2 * 2);
    assert_eq!(1 * 2 * 6, 4 * 3 * 1);
    assert_eq!(4 + 5, 9);
    assert_eq!(2 + 5, 7);
    assert_eq!(2 + 4, 6);
    assert!(6 < 7 && 7 < 9);
    assert_eq!(2 + 2, 4);
    assert_eq!(1 * 2 + 1 * 3, 5);
    assert_eq!(2 * 5 * 3, 6 * 5);
    assert_eq!(10 * 3, 6 * 5);
    assert_eq!(2 * 2, 4);
    assert!(1 * 3 < 4 * 2);
    assert!(1 <= 3 && 2 <= 3 && 3 <= 3);
    assert!(0 < 1 && 1 < 2 && 1 < 3);
    assert!(3 < 4 && 2 < 4);
    let mut roots = [0usize, 1, 2, 3, 4];
    let union = |roots: &mut [usize; 5], a: usize, b: usize| {
        let ra = roots[a];
        let rb = roots[b];
        for slot in roots.iter_mut() {
            if *slot == ra {
                *slot = rb;
            }
        }
    };
    union(&mut roots, 3, 0);
    union(&mut roots, 0, 4);
    assert_eq!(roots, [4, 1, 2, 4, 4]);
    assert_eq!((3 - 2) + (3 - 2), 2);
    assert_eq!(5 - 2, 3);
    assert_eq!(BigUint::from(1u32) << 130, BigUint::from(2u32).pow(130));
    assert_eq!(2u32.pow(5), 32);
    assert_eq!(1u32 << 5, 32);
    assert_eq!((0..130).count(), 130);
}

#[test]
fn archived_rays_matchings_and_hyperplanes() {
    for (i, ray) in RAYS.iter().enumerate() {
        assert!(ray.iter().all(|c| *c == -1 || *c == 0 || *c == 1));
        let first = ray.iter().find(|c| **c != 0).copied().unwrap();
        assert_eq!(first, 1);
        for other in RAYS.iter().take(i) {
            assert_ne!(ray, other);
        }
    }
    for (c, earlier) in EARLIER.iter().enumerate() {
        let mut left = earlier.to_vec();
        let mut right = LATER[REMAP[c]].to_vec();
        left.sort_unstable();
        right.sort_unstable();
        assert_eq!(left, right);
        for i in 0..4 {
            for j in (i + 1)..4 {
                assert_eq!(dot(RAYS[earlier[i]], RAYS[earlier[j]]), 0);
            }
        }
    }
    assert_eq!(9 * 6, 54);
    for (ray, expected) in ENDPOINTS.iter().enumerate() {
        let mut hits = Vec::new();
        for (c, basis) in LATER.iter().enumerate() {
            if basis.contains(&ray) {
                hits.push(c);
            }
        }
        assert_eq!(hits.len(), 2);
        assert!(hits[0] == expected.0 && hits[1] == expected.1 || hits[0] == expected.1 && hits[1] == expected.0);
    }
    let hits = |rays: [usize; 4], extra: usize, ray: usize| {
        let chosen = |c: usize| {
            rays.into_iter()
                .find(|r| ENDPOINTS[*r].0 == c || ENDPOINTS[*r].1 == c)
                .unwrap_or(extra)
        };
        let (a, b) = ENDPOINTS[ray];
        usize::from(chosen(a) == ray) + usize::from(chosen(b) == ray)
    };
    let sum = |rays: [usize; 4], extra: usize| (0..18).map(|r| hits(rays, extra, r)).sum::<usize>();
    assert_eq!(sum([1, 11, 7, 12], 16), 9);
    assert_eq!(hits([1, 11, 7, 12], 16, 16), 1);
    assert_eq!(hits([1, 11, 7, 12], 16, 1), 2);
    assert_eq!(hits([1, 11, 7, 12], 16, 11), 2);
    assert_eq!(hits([1, 11, 7, 12], 16, 7), 2);
    assert_eq!(hits([1, 11, 7, 12], 16, 12), 2);
    assert_eq!(sum([1, 7, 9, 14], 17), 9);
    assert_eq!(hits([1, 7, 9, 14], 17, 17), 1);
    let k4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];
    let incident = |c: usize, slot: usize| match (c, slot) {
        (0, 0) => 0,
        (0, 1) => 1,
        (0, 2) => 2,
        (1, 0) => 0,
        (1, 1) => 3,
        (1, 2) => 4,
        (2, 0) => 1,
        (2, 1) => 3,
        (2, 2) => 5,
        (3, 0) => 2,
        (3, 1) => 4,
        (3, 2) => 5,
        _ => 0,
    };
    for s0 in 0..3 {
        for s1 in 0..3 {
            for s2 in 0..3 {
                for s3 in 0..3 {
                    let choice = [incident(0, s0), incident(1, s1), incident(2, s2), incident(3, s3)];
                    let mut defect = 0usize;
                    for (r, &(a, b)) in k4.iter().enumerate() {
                        defect += usize::from(choice[a] == r) + usize::from(choice[b] == r);
                    }
                    assert_eq!(defect, 4);
                }
            }
        }
    }
    let mut feasible = 0u32;
    for mask in 0..4096u32 {
        let ok = (0..4u32).all(|c| {
            (0..6u32).any(|i| {
                let (a, b) = k4[i as usize];
                (a as u32 == c && (mask >> (2 * i)) & 1 == 1)
                    || (b as u32 == c && (mask >> (2 * i + 1)) & 1 == 1)
            })
        });
        if ok {
            feasible += 1;
        }
    }
    assert_eq!(feasible, 2401);
    assert_eq!(7 * 7 * 7 * 7, 2401);
    let mut seen = BTreeSet::new();
    let mut max_off = 0usize;
    for i in 0..18 {
        for j in (i + 1)..18 {
            for k in (j + 1)..18 {
                let n = normal(RAYS[i], RAYS[j], RAYS[k]);
                if n == [0; 4] {
                    continue;
                }
                assert_eq!(dot(RAYS[i], n), 0);
                assert_eq!(dot(RAYS[j], n), 0);
                assert_eq!(dot(RAYS[k], n), 0);
                let mut mask = 0u32;
                let mut off = 0usize;
                for (r, ray) in RAYS.iter().enumerate() {
                    if dot(*ray, n) != 0 {
                        mask |= 1 << r;
                    } else {
                        off += 1;
                    }
                }
                seen.insert(mask);
                max_off = max_off.max(off);
            }
        }
    }
    assert_eq!(seen.len(), 96);
    assert_eq!(max_off, 7);
    assert_eq!(dot(RAYS[0], [0, 0, 1, 0]), 1);
    assert_eq!(dot(RAYS[1], [0, 0, 1, 0]), 0);
    assert_eq!(dot(RAYS[2], [0, 0, 1, 0]), 0);
    assert_eq!(dot(RAYS[3], [0, 0, 1, 0]), 0);
}

#[test]
fn probabilistic_gluing_axioms_and_node_ids() {
    let root = repo_root();
    let lean_rel = Path::new("fm/lean/CognitiveWarfare/ProbabilisticGluing.lean");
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
    assert_eq!(names.len(), 41);

    let dag_text = fs::read_to_string(root.join("dag/derivation_dag.json")).expect("dag");
    let mut found = Vec::new();
    let marker = "\"code\": \"CW-M12-";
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
            "DER-10549",
            "DER-10550",
            "DER-10551",
            "DER-10552",
            "OWE-8027",
        ]
    );

    let tmp = std::env::temp_dir().join("cw_probabilistic_gluing_axioms.lean");
    let mut script = String::from("import CognitiveWarfare.ProbabilisticGluing\n");
    for name in &names {
        script.push_str(&format!("#print axioms ProbabilisticGluing.{name}\n"));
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
