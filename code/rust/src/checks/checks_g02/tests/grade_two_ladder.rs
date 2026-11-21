//! Finite census at 19L57G1 217130a, research/conservation_ladder/input.json.
type Point = [i64; 2];

fn variation(a: Point, b: Point, va: Point, vb: Point, weights: Point) -> (i64, i64) {
    let mut value = 0;
    let mut tangent = 0;
    for i in 0..2 {
        let delta = b[i] - a[i];
        value += delta * delta - weights[i] * a[i] * a[i];
        tangent += 2 * (delta * (vb[i] - va[i]) - weights[i] * a[i] * va[i]);
    }
    (value, tangent)
}

fn moved(p: Point, v: Point, t: i64) -> Point {
    [p[0] + t * v[0], p[1] + t * v[1]]
}

fn rot(p: Point) -> Point {
    [-p[1], p[0]]
}

fn charge(a: Point, b: Point) -> i64 {
    variation(a, b, [0, 0], rot(b), [0, 0]).1
}

#[test]
fn finite_ladder_census() {
    let grid: Vec<Point> = (-2..=2)
        .flat_map(|x| (-2..=2).map(move |y| [x, y]))
        .collect();
    let zero = [0, 0];
    let mut derivatives = 0;
    let mut anisotropic = 0;
    let mut histories = 0;
    for &a in &grid {
        for &b in &grid {
            anisotropic += usize::from(variation(a, b, rot(a), rot(b), [1, 0]).1 != 0);
            for c in -2..=2 {
                let weights = [c, c];
                assert_eq!(variation(a, b, rot(a), rot(b), weights).1, 0);
                for v in [[1, 0], [0, 1], [2, -1]] {
                    for (va, vb) in [(v, zero), (zero, v)] {
                        let sample =
                            |t| variation(moved(a, va, t), moved(b, vb, t), zero, zero, weights).0;
                        assert_eq!(
                            sample(1) - sample(-1),
                            2 * variation(a, b, va, vb, weights).1
                        );
                    }
                    derivatives += 1;
                }
                let initial = 2 * (a[0] * b[1] - a[1] * b[0]);
                let (mut p, mut q) = (a, b);
                assert_eq!(charge(p, q), initial);
                for _ in 2..8 {
                    let r = [(2 - c) * q[0] - p[0], (2 - c) * q[1] - p[1]];
                    for v in [[1, 0], [0, 1]] {
                        assert_eq!(
                            variation(p, q, zero, v, weights).1
                                + variation(q, r, v, zero, weights).1,
                            0
                        );
                    }
                    assert_eq!(charge(q, r), initial);
                    (p, q) = (q, r);
                }
                histories += 1;
            }
        }
    }
    let sparse: Vec<_> = grid.iter().copied().step_by(grid.len() / 9).collect();
    let mut moving = 0;
    let mut triples = 0;
    for &p in &sparse {
        for &q in &sparse {
            for &r in &sparse {
                triples += 1;
                moving += usize::from(charge(p, q) != charge(q, r));
            }
        }
    }
    assert_eq!(
        (derivatives, anisotropic, histories, moving, triples),
        (9375, 400, 3125, 1528, 2197)
    );
}
