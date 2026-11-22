//! Independent finite controls for the Agent 1 obligation sheet.
use num_rational::Ratio;
use std::collections::BTreeSet;
type Q = Ratio<i64>;

#[test]
fn pauli_spread() {
    // X=1, Z=2 and Y=3 in each of the two binary symplectic planes.
    let lines = [
        [1u8, 4, 5],
        [2, 8, 10],
        [3, 12, 15],
        [13, 11, 6],
        [9, 7, 14],
    ];
    let labels: BTreeSet<_> = lines.into_iter().flatten().collect();
    assert_eq!(labels, (1..16).collect());
    for line in lines {
        for a in line {
            for b in line {
                let flipped = ((b & 5) << 1) | ((b & 10) >> 1);
                assert_eq!((a & flipped).count_ones() % 2, 0);
                assert!(a == b || line.contains(&(a ^ b)));
            }
        }
    }
}

#[test]
fn triangle_relabelings_and_gluing() {
    let parity = |bits: u32| bits.count_ones() % 2;
    let mut flat = 0;
    for slots in 0u32..64 {
        flat += usize::from(parity(slots) == 1);
    }
    assert_eq!(flat, 32);
    for vertices in 0u32..8 {
        let mut hol = 0;
        for (a, b) in [(0, 1), (1, 2), (2, 0)] {
            hol ^= 1 ^ ((vertices >> a) & 1) ^ ((vertices >> b) & 1);
        }
        assert_eq!(hol, 1);
    }
    // Identify pairs by transitive closure, preserving the two poles of each site.
    let quotient = |n: usize, links: &[(usize, usize)]| {
        let mut cls: Vec<_> = (0..n).collect();
        for &(a, b) in links {
            let (old, new) = (cls[b], cls[a]);
            for x in &mut cls {
                if *x == old {
                    *x = new;
                }
            }
        }
        cls
    };
    for (n, links) in [(4, vec![(0, 2)]), (6, vec![(1, 2), (3, 4), (5, 0)])] {
        let cls = quotient(n, &links);
        assert_eq!(cls.iter().collect::<BTreeSet<_>>().len(), 3);
        assert!(cls.chunks_exact(2).all(|p| p[0] != p[1]));
        if n == 6 {
            assert!(!(0u32..1 << n).any(|bits| cls
                .chunks_exact(2)
                .all(|p| ((bits >> p[0]) ^ (bits >> p[1])) & 1 == 1)));
        }
    }
}

fn descends(report: &[usize], target: &[bool]) -> bool {
    (0..report.len())
        .all(|i| (0..report.len()).all(|j| report[i] != report[j] || target[i] == target[j]))
}

#[test]
fn augmented_reports_and_words() {
    for shadow in 0usize..8 {
        for extra in 0usize..8 {
            for value in 0usize..8 {
                let s: Vec<_> = (0..3).map(|i| (shadow >> i) & 1).collect();
                let e: Vec<_> = (0..3).map(|i| (extra >> i) & 1).collect();
                let v: Vec<_> = (0..3).map(|i| (value >> i) & 1 != 0).collect();
                let both: Vec<_> = s.iter().zip(&e).map(|(a, b)| 2 * a + b).collect();
                let separates =
                    (0..3).all(|i| (0..3).all(|j| s[i] != s[j] || v[i] == v[j] || e[i] != e[j]));
                assert_eq!(descends(&both, &v), separates);
                if s == e {
                    assert_eq!(descends(&both, &v), descends(&s, &v));
                }
            }
        }
    }
    let words = ["a", "ab", "aa"];
    assert_eq!(words.map(|w| w.contains('b')), [false, true, false]);
    assert_eq!(words.map(|w| w.len() > 1), [false, true, true]);
}

#[test]
fn excluded_outcome_and_symmetric_orders() {
    // Both models forbid the first successor. The second model still has a
    // reachable goal, so forbidding that edge does not justify pruning the action.
    let successors = [vec![1usize], vec![1, 2]];
    assert!(successors.iter().all(|model| !model.contains(&0)));
    assert!(successors.iter().any(|model| model.contains(&2)));
    // Exhaust all strict relations on three letters and all transpositions.
    for r in 0u32..512 {
        let rel = |a: u32, b: u32| r & (1 << (3 * a + b)) != 0;
        if (0..3).any(|a| rel(a, a)) {
            continue;
        }
        let invariant = (0..3).all(|i| {
            (0..3).all(|j| {
                let swap = |x| {
                    if x == i {
                        j
                    } else if x == j {
                        i
                    } else {
                        x
                    }
                };
                (0..3).all(|a| (0..3).all(|b| rel(a, b) == rel(swap(a), swap(b))))
            })
        });
        let trans =
            (0..3).all(|a| (0..3).all(|b| (0..3).all(|c| !rel(a, b) || !rel(b, c) || rel(a, c))));
        if trans && invariant {
            assert_eq!(r, 0);
        }
    }
}

#[test]
fn collapse_profiles_and_inert_supply() {
    for a in 0..4 {
        for b in 0..4 {
            let labels = [a, b];
            let collision =
                |edges: &[(usize, usize)]| edges.iter().any(|&(i, j)| labels[i] == labels[j]);
            assert_eq!(collision(&[(0, 1)]), collision(&[(0, 1), (1, 0)]));
        }
    }
    // A supply event preserves the entire state, including an occupied one.
    // One-step derivability consults the available instances and productive rules.
    let supply = |state: &(Vec<u8>, Vec<(u8, u8)>), _item: u8| state.clone();
    for state in [(vec![], vec![]), (vec![1], vec![(1, 2)])] {
        for item in 0..8 {
            assert_eq!(supply(&state, item), state);
        }
        let derivable = |item| {
            state.0.contains(&item)
                || state
                    .1
                    .iter()
                    .any(|(src, dst)| state.0.contains(src) && *dst == item)
        };
        if state.0.is_empty() {
            assert!((0..8).all(|item| !derivable(item)));
        } else {
            assert!(derivable(2));
        }
    }
}

#[test]
fn affine_span_and_even_sector_costs() {
    // In F_3 the affine hull of {0,1} is the line. Enumerate every endomorphism.
    for a in 0..3 {
        for b in 0..3 {
            let f = |x| (a * x + b) % 3;
            if f(0) == 0 && f(1) == 0 {
                assert_eq!(f(2), 0);
            }
            if f(0) == 0 && f(1) == 1 {
                assert_eq!(f(2), 2);
            }
        }
    }
    for x in -4i32..=4 {
        for y in -4i32..=4 {
            let cost = |v: [i32; 2]| v[0].pow(2) + 3 * v[1].pow(4);
            assert_eq!(cost([x, y]), cost([-x, y]));
            assert_eq!(cost([x, y]), cost([x, 0]) + cost([0, y]));
        }
    }
    assert_ne!(2i32.pow(2), 2 * 1i32.pow(2));
}

#[test]
fn task_switch_and_fair_readout() {
    for n in 1..=20 {
        for q in 0..=n {
            let p = Q::new(q, n);
            let saving = p * 8 - Q::from_integer(2);
            assert_eq!(saving, Q::new(8 * q - 2 * n, n));
            assert_eq!(saving > Q::from_integer(0), p > Q::new(1, 4));
        }
    }
    let joint = [[1u32, 0], [0, 1]];
    let mut bits_times_two = 0;
    for (x, row) in joint.iter().enumerate() {
        for (v, &mass) in row.iter().enumerate() {
            if mass == 0 {
                continue;
            }
            let marg_x: u32 = joint[x].iter().sum();
            let marg_v = joint[0][v] + joint[1][v];
            let ratio = 2 * mass / (marg_x * marg_v);
            bits_times_two += mass * ratio.ilog2();
        }
    }
    assert_eq!(bits_times_two, 2);
}

#[test]
fn institution_and_repair_bit() {
    let authorized = |(eval, mandate)| eval && mandate;
    for eval in [false, true] {
        for mandate in [false, true] {
            assert_eq!(authorized((eval, mandate)), eval && mandate);
            assert!(!authorized((false, false)) && !authorized((false, mandate)));
        }
    }
    let mut different = BTreeSet::new();
    for a in 0..=120 {
        let b = 100 - a;
        assert_eq!(a + b, 100);
        let target = a >= 0 && b >= 0;
        assert_eq!(target, b >= 0);
        different.insert(target);
    }
    assert_eq!(different.len(), 2);
}

#[test]
fn weights_mixer_and_bit_shadow() {
    let norm = |a: i64, b: i64| (Q::new(a * a, a * a + b * b), Q::new(b * b, a * a + b * b));
    assert_eq!(norm(1, 1), norm(1, -1));
    assert_eq!(norm(1, 1), (Q::new(1, 2), Q::new(1, 2)));
    assert_eq!(norm(1 + 1, 1 - 1), (Q::from_integer(1), Q::from_integer(0)));
    assert_eq!(norm(1 - 1, 1 + 1), (Q::from_integer(0), Q::from_integer(1)));
    for a in 0..=6 {
        for b in 0..=6 {
            if a + b == 0 {
                continue;
            }
            let (p, q) = norm(a, b);
            assert_eq!(p + q, Q::from_integer(1));
            assert_eq!(norm(3 * a, 3 * b), (p, q));
            assert_eq!(p.cmp(&q), a.cmp(&b));
            assert_eq!(p == Q::from_integer(0), a == 0);
        }
    }
    let normalize = |w: [Q; 2]| {
        let total = w[0] + w[1];
        (total != Q::from_integer(0)).then(|| w.map(|x| x / total))
    };
    let profiles = [[0, 1], [1, 0], [1, 1], [1, 2], [2, 4], [3, 5]].map(|w| w.map(Q::from_integer));
    for u in profiles {
        let report = normalize(u).unwrap();
        assert_eq!(normalize(report), Some(report));
        for v in profiles {
            let scale = (u[0] + u[1]) / (v[0] + v[1]);
            assert_eq!(Some(report) == normalize(v), u == v.map(|x| x * scale));
        }
    }
    assert_eq!(normalize([Q::from_integer(0); 2]), None);
    let cases = [(1, 1), (-1, -1), (0, 0)];
    assert_eq!(cases.map(|(a, b)| a + b), [2, -2, 0]);
    assert_eq!([2i32, 0, 0].map(|v| v * v).iter().sum::<i32>(), 4);
}

const RAYS: [[i64; 4]; 18] = [
    [1, 1, 1, 1],
    [1, 1, 1, -1],
    [1, 1, 0, 0],
    [1, 1, -1, -1],
    [1, 0, 1, 0],
    [1, 0, 0, 1],
    [1, 0, 0, -1],
    [1, 0, -1, 0],
    [1, -1, 1, 1],
    [1, -1, 0, 0],
    [1, -1, -1, 1],
    [1, -1, -1, -1],
    [0, 1, 0, 1],
    [0, 1, 0, 0],
    [0, 1, -1, 0],
    [0, 0, 1, 0],
    [0, 0, 1, -1],
    [0, 0, 0, 1],
];
const BASES: [[usize; 4]; 9] = [
    [2, 9, 15, 17],
    [4, 7, 13, 17],
    [5, 6, 13, 15],
    [0, 3, 9, 16],
    [0, 6, 10, 14],
    [1, 5, 11, 14],
    [1, 7, 8, 12],
    [2, 8, 11, 16],
    [3, 4, 10, 12],
];
fn form(m: [[i64; 4]; 4], v: [i64; 4]) -> i64 {
    (0..4)
        .map(|i| (0..4).map(|j| v[i] * m[i][j] * v[j]).sum::<i64>())
        .sum()
}

#[test]
fn cabello_frames_and_external_vectors() {
    let rho = [[0, -1, 0, 0], [-1, 2, 0, 1], [0, 0, 2, 0], [0, 1, 0, 0]];
    let bad = [[0, 0, 0, 0], [0, 2, 1, -1], [0, 1, 0, -1], [0, -1, -1, 0]];
    for (matrix, scale) in [(rho, 4), (bad, 2)] {
        assert_eq!((0..4).map(|i| matrix[i][i]).sum::<i64>(), scale);
        let values = RAYS.map(|v| {
            Q::new(
                form(matrix, v),
                scale * v.iter().map(|x| x * x).sum::<i64>(),
            )
        });
        assert!(values.iter().all(|p| *p >= Q::from_integer(0)));
        for basis in BASES {
            assert_eq!(
                basis.map(|i| values[i]).into_iter().sum::<Q>(),
                Q::from_integer(1)
            );
        }
    }
    assert_eq!(Q::new(form(rho, [2, 1, 0, 0]), 4), Q::new(-1, 2));
    assert_eq!(Q::new(form(bad, [0, 0, 1, 1]), 2), Q::from_integer(-1));
    assert_eq!(Q::new(form(bad, [0, 0, 1, 1]), 4), Q::new(-1, 2));
}

#[test]
fn hypercharge_and_clock_shift() {
    let q = Q::new;
    for nc in 0..=9 {
        let trace = (q(1, 6).pow(3) * 2 - q(2, 3).pow(3) - q(-1, 3).pow(3)) * nc
            + q(-1, 2).pow(3) * 2
            - q(-1, 1).pow(3);
        assert_eq!(trace, q(3 - nc, 4));
    }
    assert_eq!(
        (1..=6)
            .filter(|&p| 3i64.pow(p) + 4i64.pow(p) == 5i64.pow(p))
            .collect::<Vec<_>>(),
        vec![2]
    );
    for a in -2..=2 {
        for b in -2..=2 {
            for c in -2..=2 {
                for d in -2..=2 {
                    let commutes_x = [b, a, d, c] == [c, d, a, b];
                    let commutes_z = [a, -b, c, -d] == [a, b, -c, -d];
                    assert_eq!(commutes_x && commutes_z, a == d && b == 0 && c == 0);
                }
            }
        }
    }
}

#[test]
fn reversible_quarter_turns() {
    let rot = |[a, b, c, d]: [i32; 4], axis, rev| match (axis, rev) {
        (0, false) => [a, -c, b, d],
        (0, true) => [a, c, -b, d],
        (_, false) => [c, b, -a, d],
        (_, true) => [-c, b, a, d],
    };
    let path = [(1, true), (0, true), (1, false), (0, false)];
    for i in 0..4 {
        let mut v = [0; 4];
        v[i] = 1;
        let end = path.iter().fold(v, |u, &(a, r)| rot(u, a, r));
        if i == 0 {
            assert_eq!(end, [0, 0, 1, 0]);
        }
        assert_eq!(path.iter().rev().fold(end, |u, &(a, r)| rot(u, a, !r)), v);
    }
    assert_eq!(
        path.iter()
            .map(|&(_, inv)| if inv { -1 } else { 1 })
            .sum::<i32>(),
        0
    );
}

#[test]
fn boundary_and_uncoded_interpretation() {
    let boundary = [(1, 1usize, 2usize), (-1, 0, 2), (1, 0, 1)];
    for sign in [-1, 1] {
        let mut degree = [0; 4];
        for &(n, i, j) in &boundary {
            degree[i] -= sign * n;
            degree[j] += sign * n;
        }
        assert_eq!(degree, [0; 4]);
    }
    assert_ne!(boundary.map(|(s, _, _)| s), boundary.map(|(s, _, _)| -s));
    let triangles = [[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]];
    let tetrahedra: Vec<[u8; 4]> = vec![];
    assert!((0..4).all(|v| triangles.iter().any(|face| !face.contains(&v))));
    assert!(!tetrahedra.contains(&[0, 1, 2, 3]));
    // All unary Boolean operations can be assigned to the uncoded input.
    for f in 0u8..4 {
        for b in [false, true] {
            let interp = |code: Option<bool>| match code {
                None => (f >> u8::from(b)) & 1 != 0,
                Some(neg) => neg ^ b,
            };
            assert_eq!(interp(None), (f >> u8::from(b)) & 1 != 0);
            assert_eq!(interp(Some(true)), !b);
            assert_eq!(interp(Some(false)), b);
        }
    }
}

#[test]
fn commutator_on_zero_sum_vectors() {
    let r = |[a, b, c]: [i32; 3]| [c, a, b];
    let k = |v| {
        let a = r(v);
        let b = r(a);
        std::array::from_fn::<_, 3, _>(|i| a[i] - b[i])
    };
    let basis = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];
    let cols = basis.map(k);
    for i in 0..3 {
        for j in 0..3 {
            assert_eq!(cols[i][j], -cols[j][i]);
        }
    }
    for a in -4..=4 {
        for b in -4..=4 {
            for c in -4..=4 {
                let v = [a, b, c];
                let u = k(v);
                for i in 0..3 {
                    assert_eq!(k(k(u))[i] + 3 * u[i], 0);
                    if a + b + c == 0 {
                        assert_eq!(k(u)[i] + 3 * v[i], 0);
                        assert_eq!(v[i] + r(v)[i] + r(r(v))[i], 0);
                    }
                }
            }
        }
    }
}

#[test]
fn completion_and_profile_growth() {
    let mut x = 0i64;
    for n in 0..23 {
        let m = 1 << n;
        assert_eq!((3 * x + 1) % m, 0);
        let next = x - (-2i64).pow(n);
        assert_eq!((next - x) % m, 0);
        x = next;
    }
    for z in -100i64..=100 {
        assert!((1..12).any(|n| (3 * z + 1) % (1 << n) != 0));
    }
    let ratio = |p: &[usize]| {
        Q::new(
            p.len() as i64,
            p.iter().collect::<BTreeSet<_>>().len() as i64,
        )
    };
    let old = vec![0; 100];
    let mut same = old.clone();
    same.push(0);
    let mut new = old.clone();
    new.push(1);
    assert!(ratio(&same) > ratio(&old));
    assert!(ratio(&new) < ratio(&old));
}

#[test]
fn controller_simulations_and_round_bound() {
    // The two halted targets are absorbing, so the two constant maps commute
    // with every source step. Exercise all four endomaps of a two-state source.
    for step in 0u8..4 {
        let transition = |s: u8| (step >> s) & 1;
        for stop in 0..2 {
            let constant = |_: u8| stop;
            for s in 0..2 {
                assert_eq!(constant(transition(s)), constant(s));
            }
        }
    }
    for n in 2u32..7 {
        let pairs: Vec<_> = (0..n)
            .flat_map(|i| (i + 1..n).map(move |j| (i, j)))
            .collect();
        for initial in 0..=pairs.len() {
            let mut state: BTreeSet<_> = pairs[..initial].iter().copied().collect();
            for (round, pair) in pairs[initial..].iter().enumerate() {
                assert!(state.insert(*pair));
                assert!(!state.insert(*pair));
                assert!(2 * (initial + round + 1) <= (n * (n - 1)) as usize);
            }
        }
    }
}

#[test]
fn truthful_guards_and_filling_the_cycle() {
    for mask in 0..128 {
        for obstr in [true, false] {
            let delta = mask & 1 != 0;
            if delta && obstr {
                continue;
            }
            assert!(!(obstr && mask == 127));
        }
    }
    let mut min = i32::MAX;
    for a in -3i32..=3 {
        for b in -3i32..=3 {
            for c in -3i32..=3 {
                let residual = [1 - (b - a), -(c - b), -(a - c)];
                let cost = residual.iter().map(|x| x.abs()).sum();
                min = min.min(cost);
                assert_eq!(residual.iter().sum::<i32>(), 1);
                if a == 0 && b == 0 && c == 0 {
                    assert_eq!(cost, 1);
                }
                let face_reading = |filled: bool| filled.then(|| residual.iter().sum::<i32>());
                assert_eq!((face_reading(false), face_reading(true)), (None, Some(1)));
            }
        }
    }
    assert_eq!(min, 1);
}

#[test]
fn cochain_fixtures_agree_edge_by_edge() {
    use checks_g05::l1_cochain_classifier as graph;
    use num_bigint::BigInt;
    let src = include_str!("../../../../../../lean4/Reasoning/GradeOneCochains.lean");
    for (name, (incidence, weights, defects), flows) in [
        ("k9", graph::k9_instance(), graph::k9_z()),
        ("torus6", graph::torus6_instance(), graph::torus6_z()),
    ] {
        let marker = format!("def {name} : List Edge := [");
        let rows = src
            .split_once(&marker)
            .unwrap()
            .1
            .split_once(']')
            .unwrap()
            .0;
        let parsed = rows
            .lines()
            .filter_map(|line| {
                let row = line
                    .trim()
                    .trim_end_matches(',')
                    .strip_prefix('⟨')?
                    .strip_suffix('⟩')?;
                Some(
                    row.split(',')
                        .map(|v| v.trim().parse::<i64>().unwrap())
                        .collect::<Vec<_>>(),
                )
            })
            .collect::<Vec<_>>();
        assert_eq!(parsed.len(), incidence.len());
        for (e, row) in parsed.iter().enumerate() {
            let scaled = |n: i64| Ratio::new(BigInt::from(n), BigInt::from(60));
            assert_eq!(row.len(), 5);
            for (v, x) in incidence[e].iter().enumerate() {
                let sign = i64::from(v == row[1] as usize) - i64::from(v == row[0] as usize);
                assert_eq!(x, &Ratio::from_integer(sign.into()));
            }
            assert_eq!(
                (scaled(row[2]), scaled(row[3]), scaled(row[4])),
                (weights[e].clone(), defects[e].clone(), flows[e].clone())
            );
        }
    }
}

#[test]
fn local_moves_and_cycle_minima() {
    // The two partial steps commute where the first ordering is defined.
    let run = |mut s: i32, word: &[i32]| -> Option<i32> {
        for &d in word {
            s += d;
            if !(0..=8).contains(&s) {
                return None;
            }
        }
        Some(s)
    };
    for s in 0..=8 {
        if let Some(t) = run(s, &[1, 2]) {
            assert_eq!(run(s, &[2, 1]), Some(t));
        }
    }
    let paths = [vec![1, 2], vec![2, 1], vec![2, 1, 3, -3]];
    assert!(paths.iter().all(|p| p.iter().sum::<i32>() == 3));
    // For every potential the cycle gradients telescope. Test both signs of
    // circulation and the potential concentrating the full defect on one edge.
    // Two length-three cycles share their only defective edge. A single
    // correction repairs both cycles, whereas the sum of their two costs is 2.
    let shared = [1i32, 0, 0, 0, 0];
    assert_eq!(
        (shared[0] + shared[1] + shared[2]).abs() + (shared[0] + shared[3] + shared[4]).abs(),
        2
    );
    assert_eq!(shared.iter().map(|h| h.abs()).sum::<i32>(), 1);
    for data in [vec![1, 0, 0], vec![-2, 3, -4, 1], vec![1, 0, 2, 1, 0]] {
        let circ: i32 = data.iter().sum();
        let mut f = vec![0; data.len()];
        for i in 1..f.len() {
            f[i] = f[i - 1] + data[i - 1];
        }
        let cost = |f: &[i32]| {
            data.iter()
                .enumerate()
                .map(|(i, h)| (h - (f[(i + 1) % f.len()] - f[i])).abs())
                .sum::<i32>()
        };
        assert_eq!(cost(&f), circ.abs());
        for i in 0..f.len() {
            f[i] += 2;
            assert!(cost(&f) >= circ.abs());
        }
    }
}

#[test]
fn finite_descent_exhausts_the_budget() {
    for initial in 0u32..12 {
        let mut reachable: BTreeSet<u32> = [initial].into_iter().collect();
        for _ in 0..initial {
            reachable = reachable.into_iter().flat_map(|n| 0..n).collect();
        }
        assert_eq!(reachable, [0].into_iter().collect());
        assert!(reachable.into_iter().flat_map(|n| 0..n).next().is_none());
    }
}

#[test]
fn all_62_rows_bind_both_evidence_paths() {
    use codex_check_common::{dag, repo_path};
    use std::collections::BTreeMap;
    let graph = dag().unwrap();
    let nodes: BTreeMap<_, _> = graph["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .map(|n| (n["id"].as_str().unwrap(), n))
        .collect();
    let edges: BTreeSet<_> = graph["edges"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|e| e["kind"] == "extends_to")
        .map(|e| (e["from"].as_str().unwrap(), e["to"].as_str().unwrap()))
        .collect();
    let index = std::fs::read_to_string(repo_path(
        "dag/derivations/integration/grade_one_agent_1/queue.tsv",
    ))
    .unwrap();
    let mut lines = index.lines();
    let header: Vec<_> = lines.next().unwrap().split('\t').collect();
    let mut seen = BTreeSet::new();
    for line in lines {
        let fields: Vec<_> = line.split('\t').collect();
        assert_eq!(fields.len(), header.len());
        let row: BTreeMap<_, _> = header.iter().copied().zip(fields).collect();
        let (owe, der) = (row["obligation"], row["evidence_owner"]);
        assert!(seen.insert(owe));
        assert_eq!(row["status"], "closed");
        assert_eq!(
            nodes[owe]["status_detail"], "DISCHARGED_PROOF_OBLIGATION",
            "{owe}"
        );
        assert!(edges.contains(&(der, owe)), "{der} -> {owe}");
        let artifacts = &nodes[der]["artifacts"];
        assert_eq!(row["lean_module"], artifacts["lean_file"].as_str().unwrap());
        assert_eq!(
            row["lean_receipt"],
            artifacts["receipt_json"].as_str().unwrap()
        );
        let receipt: serde_json::Value =
            serde_json::from_slice(&std::fs::read(repo_path(row["lean_receipt"])).unwrap())
                .unwrap();
        assert_eq!(receipt["verified"], true);
        let mut deps = BTreeSet::new();
        for th in row["lean_theorems"].split_whitespace() {
            assert!(
                artifacts["lean_theorems"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|v| v == th),
                "{owe}: {th}"
            );
            for ax in receipt["dependencies"][th].as_array().unwrap() {
                deps.insert(ax.as_str().unwrap());
            }
        }
        let expected = if deps.is_empty() {
            "none".to_owned()
        } else {
            deps.into_iter().collect::<Vec<_>>().join(" ")
        };
        assert_eq!(expected, row["axioms"]);
        for spec in row["rust_tests"].split(" | ") {
            let (file, names) = spec.split_once('#').unwrap();
            assert!(
                artifacts["rust_checks"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|v| v == file),
                "{owe}: {file}"
            );
            let src = std::fs::read_to_string(repo_path(file)).unwrap();
            for name in names.split(',') {
                assert!(src.contains(&format!("fn {name}(")), "{owe}: {name}");
            }
        }
    }
    assert_eq!(seen.len(), 62);
}
