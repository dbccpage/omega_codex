//! Finite scalar, pairing, tensor and dilation examples from Stage 08.
#[path = "support/gaussian.rs"]
mod gaussian;
use gaussian::Gaussian;
use std::collections::BTreeSet;

#[test]
fn gaussian_parity_norm_and_characteristic_polynomial() {
    let one = Gaussian(1, 0);
    let zero = Gaussian(0, 0);
    let factor = Gaussian(1, 1);
    for a in -12..=12 {
        for b in -12..=12 {
            let z = Gaussian(a, b);
            for value in [factor.times(z), z.times(factor)] {
                assert_eq!(value, Gaussian(a - b, a + b));
                assert_eq!(value.0 + value.1, 2 * a);
                assert_eq!(value.0.rem_euclid(2), value.1.rem_euclid(2));
                assert_ne!(value, one);
            }
        }
    }
    let matrix = [[zero, one], [one, one]];
    let apply = |x: Gaussian, y: Gaussian| matrix.map(|[a, b]| a.times(x).add(b.times(y)));
    for i in 0..2 {
        for j in 0..2 {
            let Gaussian(re, im) = matrix[j][i];
            assert_eq!(matrix[i][j], Gaussian(re, -im));
        }
    }
    // The identities have degree at most two in each integer variable.
    // Agreement on three distinct values per variable determines every coefficient.
    for p in -1i32..=1 {
        assert_eq!((2 * p - 1).pow(2) - 5, 4 * (p * p - p - 1));
        assert_eq!((p - 3) * (p + 3), p * p - 9);
        for q in -1..=1 {
            assert_eq!(p * q + q * p - q, q * (2 * p - 1));
            let lambda = Gaussian(p, q);
            let characteristic = Gaussian(p * p - q * q - p - 1, 2 * p * q - q);
            assert_eq!(
                lambda.times(lambda).add(Gaussian(-p - 1, -q)),
                characteristic
            );
            for r in -1..=1 {
                for s in -1..=1 {
                    let x = Gaussian(r, s);
                    assert_eq!(
                        lambda.times(x).norm_squared(),
                        lambda.norm_squared() * x.norm_squared()
                    );
                    assert_eq!(apply(x, lambda), [lambda, x.add(lambda)]);
                    let y = lambda.times(x);
                    let [first, second] = apply(x, y);
                    assert_eq!(first, y);
                    assert_eq!(lambda.times(y), second.add(characteristic.times(x)));
                }
            }
        }
    }
    assert_eq!([-2i32, -1, 0, 1, 2].map(|n| n * n), [4, 1, 0, 1, 4]);
    assert_eq!(factor.times(one), Gaussian(1, 1));
    assert_eq!(apply(one, zero), [zero, one]);
}

#[test]
fn two_labels_unit_effect_and_one_distinguishing_effect() {
    let labels = [false, true];
    for a in labels {
        for b in labels {
            for c in labels {
                assert!(a == b || a == c || b == c);
            }
        }
    }
    let weights = [2i32, 1].map(|a| a * a);
    assert_eq!(weights, [4, 1]);
    let pair = |effect: [i32; 2]| weights[0] * effect[0] + weights[1] * effect[1];
    for (effect, expected) in [([1, 1], [5, 5]), ([1, 0], [4, 1])] {
        assert_eq!([pair(effect), pair([effect[1], effect[0]])], expected);
    }
}

type Vector = [i32; 2];
type Embed = fn(Vector, Vector, usize, usize) -> i32;

fn tensor(u: Vector, v: Vector, a: usize, b: usize) -> i32 {
    u[a] * v[b]
}

fn dump_right(u: Vector, v: Vector, a: usize, b: usize) -> i32 {
    if b == 0 {
        u[a] * (v[0] + v[1])
    } else {
        0
    }
}

fn check_bilinearity(u: Vector, w: Vector, v: Vector, x: Vector, k: i32) {
    let add = |a: Vector, b: Vector| [a[0] + b[0], a[1] + b[1]];
    for embed in [tensor as Embed, dump_right] {
        for a in 0..2 {
            for b in 0..2 {
                let f = |left, right| embed(left, right, a, b);
                assert_eq!(f(add(u, w), v), f(u, v) + f(w, v));
                assert_eq!(f(u, add(v, x)), f(u, v) + f(u, x));
                assert_eq!(f(u.map(|n| k * n), v), k * f(u, v));
                assert_eq!(f(u, v.map(|n| k * n)), k * f(u, v));
            }
        }
    }
}

#[test]
fn tensor_and_dump_right_have_different_delta_tags() {
    // Each bilinearity residual is multilinear in the eight coordinates and k.
    for mask in 0..512 {
        let bit = |i: u32| (mask >> i) & 1;
        check_bilinearity(
            [bit(0), bit(1)],
            [bit(2), bit(3)],
            [bit(4), bit(5)],
            [bit(6), bit(7)],
            bit(8),
        );
    }
    for a in -2..=2 {
        for b in -2..=2 {
            for c in -2..=2 {
                for d in -2..=2 {
                    check_bilinearity([a, b], [d, a], [c, d], [a, b], b - c);
                }
            }
        }
    }
    let basis = [[1, 0], [0, 1]];
    for mask in 0..16 {
        let bit = |i: u32| (mask >> i) & 1;
        let (u, v) = ([bit(0), bit(1)], [bit(2), bit(3)]);
        for a in 0..2 {
            for b in 0..2 {
                let mut expanded = 0;
                for i in 0..2 {
                    for j in 0..2 {
                        expanded += u[i] * v[j] * i32::from((i, j) == (a, b));
                    }
                }
                assert_eq!(tensor(u, v, a, b), expanded);
                assert_eq!(
                    dump_right(u, v, a, b),
                    u[a] * (v[0] + v[1]) * i32::from(b == 0)
                );
            }
        }
    }
    let mut collapsed = 0;
    for i in 0..2 {
        for j in 0..2 {
            let mut differs = false;
            for a in 0..2 {
                for b in 0..2 {
                    let t = tensor(basis[i], basis[j], a, b);
                    let r = dump_right(basis[i], basis[j], a, b);
                    assert_eq!(t, i32::from((i, j) == (a, b)));
                    assert_eq!(r, i32::from((i, 0) == (a, b)));
                    differs |= t != r;
                }
            }
            collapsed += usize::from(differs);
        }
    }
    assert_eq!(collapsed, 2);
    assert_eq!(tensor(basis[0], basis[1], 0, 1), 1);
    assert_eq!(dump_right(basis[0], basis[1], 0, 1), 0);
}

#[test]
fn four_reversible_extensions_of_boolean_collapse() {
    // Point (system, ancilla) has index 2*system + ancilla.
    let id = [0, 1, 2, 3];
    let reduces = |f: [usize; 4]| (0..2).all(|q| f[2 * q] / 2 == 0);
    let mut named = BTreeSet::new();
    for left in 0..2 {
        for right in 0..2 {
            let f = id.map(|i| {
                let (system, ancilla) = (i / 2, i % 2);
                2 * ancilla + (system ^ [left, right][ancilla])
            });
            let inv = id.map(|i| 2 * (i % 2 ^ [left, right][i / 2]) + i / 2);
            assert_eq!(id.map(|i| f[inv[i]]), id);
            assert_eq!(id.map(|i| inv[f[i]]), id);
            assert!(reduces(f));
            assert!(named.insert(f));
        }
    }
    let mut found = BTreeSet::new();
    for code in 0usize..256 {
        let f = id.map(|i| (code >> (2 * i)) & 3);
        if BTreeSet::from(f).len() == 4 && reduces(f) {
            found.insert(f);
        }
    }
    assert_eq!(found, named);
    assert_eq!(found.len(), 4);
    // Push both input masses onto the first label. The columns give the map
    // on arbitrary integer mass vectors, and the samples test positivity.
    let push = |mass: [i32; 2]| {
        let mut image = [0, 0];
        let collapse = [0usize, 0];
        for i in 0..2 {
            image[collapse[i]] += mass[i];
        }
        image
    };
    for mass in [[1, 0], [0, 1], [0, 0], [0, 4], [7, 1], [2, 3]] {
        let image = push(mass);
        assert_eq!(image, [mass.iter().sum(), 0]);
        assert!(image.iter().all(|&v| v >= 0));
    }
    assert_eq!(push([2, 3]), [5, 0]);
}
