//! Exact regression controls for the finite carriers to Born readout paper.
//!
//! AuthorityEffect: None. These controls check the scope of five statements in the paper
//! against small exact examples. They prove nothing new and change no DAG status.
//!
//! Standalone, no dependencies. From the repository root:
//!
//!     rustc --edition 2021 -O atlas/finite_carriers_to_born/review_controls.rs -o review_controls
//!     ./review_controls fm/lean/Math/QuantumInfo/BornGaussianFiniteModel.lean
//!
//! Exit code 0 means every control holds.

use std::collections::HashMap;
use std::env;
use std::fs;

// ---------- exact rationals (i128) ----------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Q {
    n: i128,
    d: i128,
}

fn gcd(a: i128, b: i128) -> i128 {
    let (mut a, mut b) = (a.abs(), b.abs());
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

impl Q {
    fn new(n: i128, d: i128) -> Q {
        assert!(d != 0);
        let g = gcd(n, d).max(1);
        let s = if d < 0 { -1 } else { 1 };
        Q { n: s * n / g, d: s * d / g }
    }
    fn int(n: i128) -> Q {
        Q::new(n, 1)
    }
}

/// Normalized power readout P_p(c) = |c_i|^p / sum_j |c_j|^p for integer amplitudes.
fn power_readout(c: &[i128], p: u32) -> Vec<Q> {
    let pw: Vec<i128> = c.iter().map(|x| x.abs().pow(p)).collect();
    let total: i128 = pw.iter().sum();
    pw.iter().map(|x| Q::new(*x, total)).collect()
}

// ---------- Gaussian-integer vectors ----------

type G = (i128, i128); // a + b i
type V3 = [G; 3];

fn gmul(x: G, y: G) -> G {
    (x.0 * y.0 - x.1 * y.1, x.0 * y.1 + x.1 * y.0)
}
fn gconj(x: G) -> G {
    (x.0, -x.1)
}
fn gsub(x: G, y: G) -> G {
    (x.0 - y.0, x.1 - y.1)
}
fn inner(u: &V3, v: &V3) -> G {
    let mut s = (0, 0);
    for k in 0..3 {
        let t = gmul(gconj(u[k]), v[k]);
        s = (s.0 + t.0, s.1 + t.1);
    }
    s
}
/// Same projective ray over Q(i): all 2x2 minors vanish.
fn same_ray(u: &V3, v: &V3) -> bool {
    for i in 0..3 {
        for j in (i + 1)..3 {
            if gsub(gmul(u[i], v[j]), gmul(u[j], v[i])) != (0, 0) {
                return false;
            }
        }
    }
    true
}

/// Parse `gv a b c d e g` occurrences inside the Lean definition `def <name>` up to the
/// next blank line.
fn parse_block(src: &str, name: &str) -> Vec<V3> {
    let start = src
        .find(&format!("def {} ", name))
        .unwrap_or_else(|| panic!("definition {} not found", name));
    let rest = &src[start..];
    let end = rest.find("\n\n").unwrap_or(rest.len());
    let block = &rest[..end];
    let mut out = Vec::new();
    let mut i = 0;
    let b = block.as_bytes();
    while let Some(k) = block[i..].find("(gv ") {
        let s = i + k + 4;
        let mut nums = Vec::new();
        let mut j = s;
        while nums.len() < 6 {
            while b[j] == b' ' {
                j += 1;
            }
            let neg = b[j] == b'(';
            if neg {
                j += 1;
            }
            let t = j;
            while b[j] == b'-' || b[j].is_ascii_digit() {
                j += 1;
            }
            let v: i128 = block[t..j].parse().expect("integer");
            nums.push(v);
            if neg {
                assert_eq!(b[j], b')');
                j += 1;
            }
        }
        out.push([(nums[0], nums[1]), (nums[2], nums[3]), (nums[4], nums[5])]);
        i = j;
    }
    out
}

fn ray_index(rays: &mut Vec<V3>, v: &V3) -> usize {
    for (k, r) in rays.iter().enumerate() {
        if same_ray(r, v) {
            return k;
        }
    }
    rays.push(*v);
    rays.len() - 1
}

/// Is there a {0,1} assignment with exactly one 1 in every frame? Backtracking.
fn colourable(n_rays: usize, frames: &[[usize; 3]]) -> Option<Vec<u8>> {
    let mut by_ray: HashMap<usize, Vec<usize>> = HashMap::new();
    for (f, fr) in frames.iter().enumerate() {
        for &r in fr {
            by_ray.entry(r).or_default().push(f);
        }
    }
    let mut val = vec![2u8; n_rays]; // 2 = unset
    fn ok(fr: &[usize; 3], val: &[u8]) -> bool {
        let ones = fr.iter().filter(|&&r| val[r] == 1).count();
        let unset = fr.iter().filter(|&&r| val[r] == 2).count();
        ones <= 1 && (ones == 1 || unset > 0)
    }
    fn go(
        k: usize,
        frames: &[[usize; 3]],
        by_ray: &HashMap<usize, Vec<usize>>,
        val: &mut Vec<u8>,
    ) -> bool {
        if k == val.len() {
            return frames.iter().all(|fr| fr.iter().filter(|&&r| val[r] == 1).count() == 1);
        }
        for c in [1u8, 0u8] {
            val[k] = c;
            let fine = by_ray
                .get(&k)
                .map(|fs| fs.iter().all(|&f| ok(&frames[f], val)))
                .unwrap_or(true);
            if fine && go(k + 1, frames, by_ray, val) {
                return true;
            }
        }
        val[k] = 2;
        false
    }
    if go(0, frames, &by_ray, &mut val) {
        Some(val)
    } else {
        None
    }
}

fn main() {
    let path = env::args()
        .nth(1)
        .unwrap_or_else(|| "fm/lean/Math/QuantumInfo/BornGaussianFiniteModel.lean".to_string());
    let src = fs::read_to_string(&path).expect("read the Lean source");

    // 1. Kochen-Specker scenario: 49 box rays, completion rays, 108 frames.
    let box_vecs = parse_block(&src, "ksBoxRaysList");
    let frame_vecs = parse_block(&src, "ksFramesList");
    assert_eq!(frame_vecs.len() % 3, 0);
    let mut rays: Vec<V3> = Vec::new();
    for v in &box_vecs {
        ray_index(&mut rays, v);
    }
    let n_box = rays.len();
    let mut frames: Vec<[usize; 3]> = Vec::new();
    for t in frame_vecs.chunks(3) {
        for (a, b) in [(0, 1), (0, 2), (1, 2)] {
            assert_eq!(inner(&t[a], &t[b]), (0, 0), "listed frame is not orthogonal");
        }
        frames.push([
            ray_index(&mut rays, &t[0]),
            ray_index(&mut rays, &t[1]),
            ray_index(&mut rays, &t[2]),
        ]);
    }
    let n_total = rays.len();
    let mut internal: Vec<[usize; 3]> = frames
        .iter()
        .filter(|fr| fr.iter().all(|&r| r < n_box))
        .map(|fr| {
            let mut s = *fr;
            s.sort();
            s
        })
        .collect();
    internal.sort();
    internal.dedup();
    println!(
        "KS: box rays {}, completion rays {}, total rays {}, listed frames {}, distinct frames inside the box {}",
        n_box,
        n_total - n_box,
        n_total,
        frames.len(),
        internal.len()
    );
    assert_eq!(n_box, 49);
    assert_eq!(n_total, 99);
    assert_eq!(frames.len(), 108);
    assert_eq!(internal.len(), 26);
    assert!(colourable(n_box, &internal).is_some(), "the 26 box frames must be colourable");
    assert!(colourable(n_total, &frames).is_none(), "the 108 frames must not be colourable");
    println!("KS: the 26 box frames admit a 0/1 valuation; the 108 frames do not");

    // 2. Quadratic versus quartic normalized readouts.
    for (c, same) in [(vec![1, 0], true), (vec![1, 1], true), (vec![1, 2], false)] {
        let p2 = power_readout(&c, 2);
        let p4 = power_readout(&c, 4);
        assert_eq!(p2 == p4, same, "power readouts at {:?}", c);
    }
    assert_eq!(power_readout(&[1, 2], 2), vec![Q::new(1, 5), Q::new(4, 5)]);
    assert_eq!(power_readout(&[1, 2], 4), vec![Q::new(1, 17), Q::new(16, 17)]);
    println!("Power rule: P2 = P4 at (1,0) and (1,1); at (1,2) P2 = (1/5,4/5), P4 = (1/17,16/17)");

    // 3. Irrational valuation: v(E) = a E11 + (1-a) E22 with a = sqrt2/2, written p + q sqrt2.
    //    v(I) = a + (1 - a) = 1; v(diag(1,0)) = a has q = 1/2 != 0, so it is not rational.
    let a = (Q::int(0), Q::new(1, 2));
    let one_minus_a = (Q::int(1), Q::new(-1, 2));
    let v_identity = (
        Q::new(a.0.n * one_minus_a.0.d + one_minus_a.0.n * a.0.d, a.0.d * one_minus_a.0.d),
        Q::new(a.1.n * one_minus_a.1.d + one_minus_a.1.n * a.1.d, a.1.d * one_minus_a.1.d),
    );
    assert_eq!(v_identity, (Q::int(1), Q::int(0)));
    assert_ne!(a.1, Q::int(0));
    // 0 < a < 1: a^2 = 1/2 lies strictly between 0 and 1.
    println!("Valuation control: v(I) = 1, v(diag(1,0)) = sqrt2/2 is not rational");

    // 4. Certificate without feasibility: omega = [1], coboundary = 0, w = [1], z = [0], r = [0].
    let (omega, w, z, r) = (1i128, 1i128, 0i128, 0i128);
    assert!(z.abs() <= w); // capacity
    assert_eq!(w * r.abs(), z * omega); // zero gap: 0 = 0
    let feasible_min = w * omega.abs(); // the only feasible residual is omega itself
    assert!(r != omega && w * r.abs() < feasible_min);
    // Positive control: r = [1], z = [1].
    let (z2, r2) = (1i128, 1i128);
    assert!(z2.abs() <= w && w * r2.abs() == z2 * omega && r2 == omega);
    println!("Certificate: r = [0] meets every printed condition but is not feasible; r = [1], z = [1] is a valid certificate");

    // 5. Identity and coordinatewise conjugation agree on rational-real vectors, differ at i e0.
    let real_vec: [G; 3] = [(3, 0), (-2, 0), (5, 0)];
    let conj: Vec<G> = real_vec.iter().map(|x| gconj(*x)).collect();
    assert_eq!(conj, real_vec.to_vec());
    assert_ne!(gconj((0, 1)), (0, 1));
    println!("Operator control: identity and conjugation agree on real vectors and differ at i e0");

    println!("all controls hold");
}
