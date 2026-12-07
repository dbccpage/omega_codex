//! Replay the small exact comparisons used in the five-seed and two-tile paper.
//! Integer phase intervals use ticks of 1/512 turn and cosine scale 2^52.

use std::collections::BTreeSet;

mod disjoint_products;

const TURN: i32 = 512;
const UNIT: i128 = 1 << 52;
type Phase = (i32, i32);
type Ray = [Phase; 6];
type Pair = (usize, usize);
type Basis = [usize; 6];

fn checked_constants() {
    // cos(x) >= 1 - x^2/2 + x^4/24 - x^6/720 for 0 <= x <= 319/168.
    // Use pi < 22/7 and the monotonicity of cosine. All five terms share
    // denominator 720 * 168^6. The fixed sixth phasor contributes one.
    let scale = 168_i128;
    let denominator = 720 * scale.pow(6);
    let mut lower = denominator;
    for half_width in [15, 16, 29, 13, 11] {
        let x = 11_i128 * half_width;
        lower += denominator - 360 * x.pow(2) * scale.pow(4)
            + 30 * x.pow(4) * scale.pow(2)
            - x.pow(6);
    }
    assert!(lower > 3 * denominator);
    println!("hitting-box real-part floor: {lower}/{denominator} > 3");

    // sqrt(2)/200 < 1/100 and sqrt(6) > 61/25.
    assert!(2 * 100_i128.pow(2) < 200_i128.pow(2));
    assert!(61_i128.pow(2) < 6 * 25_i128.pow(2));
    let floor = 4 * 99_i128.pow(2) * 143_i128.pow(2);
    let scale = 100_i128.pow(4);
    assert!(floor > 8 * scale);
    println!("feasible branch denominator: D > {floor}/{scale} > 8");
}

fn point_cosine(tick: i32) -> (i128, i128) {
    let tick = tick.rem_euclid(TURN);
    match tick {
        0 => (UNIT, UNIT),
        128 => (0, 0),
        256 => (-UNIT, -UNIT),
        257.. => point_cosine(TURN - tick),
        129..=255 => {
            let (lo, hi) = point_cosine(TURN / 2 - tick);
            (-hi, -lo)
        }
        _ => {
            let (lo, hi) = point_cosine(2 * tick);
            let upper_square = (UNIT + hi) * (UNIT / 2);
            let upper = upper_square.isqrt();
            (
                ((UNIT + lo) * (UNIT / 2)).isqrt(),
                upper + i128::from(upper * upper < upper_square),
            )
        }
    }
}

fn cosine(bounds: &[(i128, i128)], (lo, hi): Phase) -> (i128, i128) {
    let first = bounds[lo.rem_euclid(TURN) as usize];
    let last = bounds[hi.rem_euclid(TURN) as usize];
    let lower = if lo + (TURN / 2 - lo).rem_euclid(TURN) <= hi {
        -UNIT
    } else {
        first.0.min(last.0)
    };
    let upper = if lo + (-lo).rem_euclid(TURN) <= hi {
        UNIT
    } else {
        first.1.max(last.1)
    };
    (lower, upper)
}

struct Overlap {
    projection: (i128, i128),
    cosine_sum: (i128, i128),
}

impl Overlap {
    fn possible(&self, target: i128, covering_cosine: i128) -> bool {
        let (proj_lo, proj_hi) = self.projection;
        let (sum_lo, sum_hi) = self.cosine_sum;
        proj_lo.pow(2) <= target * UNIT.pow(2)
            && target * covering_cosine.pow(2) <= proj_hi.pow(2)
            && sum_lo <= target * UNIT
            && target * UNIT <= sum_hi
    }
}

fn overlap(bounds: &[(i128, i128)], a: Ray, b: Ray) -> Overlap {
    let delta: Ray = std::array::from_fn(|i| (b[i].0 - a[i].1, b[i].1 - a[i].0));
    let mut projection = (0, 0);
    for direction in (0..TURN).step_by(8) {
        let (mut lo, mut hi) = (0, 0);
        for (a, b) in delta {
            let (lower, upper) = cosine(bounds, (a - direction, b - direction));
            lo += lower;
            hi += upper;
        }
        projection = (projection.0.max(lo), projection.1.max(hi));
    }
    let mut cosine_sum = (6 * UNIT, 6 * UNIT);
    for (i, (a, b)) in delta.iter().enumerate() {
        for (c, d) in &delta[i + 1..] {
            let (lo, hi) = cosine(bounds, (a - d, b - c));
            cosine_sum.0 += 2 * lo;
            cosine_sum.1 += 2 * hi;
        }
    }
    Overlap { projection, cosine_sum }
}

fn pair(a: usize, b: usize) -> Pair {
    (a.min(b), a.max(b))
}

fn cliques(
    rows: &[u128],
    mut available: u128,
    depth: usize,
    path: &mut Basis,
    result: &mut BTreeSet<Basis>,
) {
    if depth == path.len() {
        result.insert(*path);
        return;
    }
    while available.count_ones() as usize >= path.len() - depth {
        let vertex = available.trailing_zeros() as usize;
        available ^= 1 << vertex;
        path[depth] = vertex;
        cliques(rows, available & rows[vertex], depth + 1, path, result);
    }
}

fn number(words: &mut std::str::SplitWhitespace<'_>) -> usize {
    words.next().expect("missing witness field").parse().expect("invalid witness integer")
}

fn list(words: &mut std::str::SplitWhitespace<'_>, size: usize) -> Vec<usize> {
    (0..size).map(|_| number(words)).collect()
}

fn read_bases(words: &mut std::str::SplitWhitespace<'_>) -> Vec<Basis> {
    let count = number(words);
    (0..count).map(|_| std::array::from_fn(|_| number(words))).collect()
}

fn count_product(left: &[usize], right: &[usize], edges: &BTreeSet<Pair>) -> usize {
    left.iter().flat_map(|&a| right.iter().map(move |&b| pair(a, b)))
        .filter(|p| edges.contains(p)).count()
}

fn replay(input: &str, expected: (usize, usize, usize, [usize; 2]), disjoint: [usize; 5]) {
    let mut words = input.split_whitespace();
    let tile = words.next().expect("missing tile");
    let size = number(&mut words);
    assert!((6..128).contains(&size));
    let rays: Vec<Ray> = (0..size).map(|_| {
        std::array::from_fn(|_| {
            let a = number(&mut words);
            let b = number(&mut words);
            assert!(a <= b && b <= TURN as usize);
            (a as i32, b as i32)
        })
    }).collect();
    assert!(rays.iter().all(|r| r[0] == (0, 0)));
    let sides: [Vec<usize>; 4] = std::array::from_fn(|_| {
        let count = number(&mut words);
        let side = list(&mut words, count);
        assert!(!side.is_empty() && side.iter().all(|&i| i < size));
        assert_eq!(side.iter().copied().collect::<BTreeSet<_>>().len(), side.len());
        side
    });
    let left = read_bases(&mut words);
    let right = read_bases(&mut words);
    let edge_count = number(&mut words);
    let original: BTreeSet<_> = (0..edge_count).map(|_| {
        let a = number(&mut words);
        let b = number(&mut words);
        assert!(a < b && b < size);
        (a, b)
    }).collect();
    assert_eq!(original.len(), edge_count);
    let constraint_count = number(&mut words);
    let constraints: Vec<_> = (0..constraint_count).map(|_| {
        let first = std::array::from_fn(|_| number(&mut words));
        let second = std::array::from_fn(|_| number(&mut words));
        (first, second)
    }).collect();
    assert!(words.next().is_none());

    let bounds: Vec<_> = (0..TURN).map(point_cosine).collect();
    let covering_cosine = bounds[4].0;
    let mut unbiased = BTreeSet::new();
    let mut orthogonal_count = 0;
    let mut rows = vec![0; size];
    for a in 0..size {
        for b in a..size {
            let enclosure = overlap(&bounds, rays[a], rays[b]);
            if enclosure.possible(6, covering_cosine) {
                assert_ne!(a, b);
                unbiased.insert((a, b));
            }
            if enclosure.possible(0, covering_cosine) {
                assert_ne!(a, b);
                rows[a] |= 1 << b;
                rows[b] |= 1 << a;
                orthogonal_count += 1;
            }
        }
    }
    let mut bases = BTreeSet::new();
    cliques(&rows, (1 << size) - 1, 0, &mut [0; 6], &mut bases);
    assert_eq!((orthogonal_count, unbiased.len(), bases.len()), (expected.0, expected.1, expected.2));
    assert!(unbiased.is_subset(&original));
    for basis in &bases {
        let [l1, r1, l2, r2] = sides.each_ref().map(|side| basis.iter().any(|i| side.contains(i)));
        assert!(matches!([l1, r1, l2, r2],
            [true, true, false, false] | [false, true, true, true] | [true, false, true, true]));
    }
    assert_eq!(left.len(), 2);
    assert!(left.iter().chain(&right).all(|b| bases.contains(b)));
    for &a in &left[0] {
        for &b in &left[1] {
            assert!(right.iter().any(|c| c.iter().all(|&z|
                unbiased.contains(&pair(a, z)) || unbiased.contains(&pair(b, z)))));
        }
    }
    let refined = [
        count_product(&sides[0], &sides[1], &unbiased),
        count_product(&sides[2], &sides[3], &unbiased),
    ];
    let deposited = [
        count_product(&sides[0], &sides[1], &original),
        count_product(&sides[2], &sides[3], &original),
    ];
    assert_eq!(refined, [0, 0]);
    assert_eq!(deposited, expected.3);
    let [p1, p2, pairs, core, states] = disjoint_products::check(size, &bases, &sides, &unbiased, &constraints);
    assert_eq!([p1, p2, pairs, core, states], disjoint);
    println!("{tile}: {orthogonal_count} orthogonality edges, {} unbiased edges, {} candidates",
        unbiased.len(), bases.len());
    println!("  retained product edges {refined:?}; original masks {deposited:?}; 36 one-product refutations");
    println!("  selector {p1}/{p2}; disjoint pairs {pairs}; lower bound {core} constraints, {states} states");
}

fn main() {
    checked_constants();
    replay(include_str!("../tests/fixtures/local-witness/reflected.txt"), (212, 544, 12, [4, 12]), [33, 45, 59, 9, 97]);
    replay(include_str!("../tests/fixtures/local-witness/near_fourier.txt"), (644, 676, 310, [19, 10]), [23_005, 25_200, 24_967, 7, 213]);
}
