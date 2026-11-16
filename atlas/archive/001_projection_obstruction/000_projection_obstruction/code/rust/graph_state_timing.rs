//! Compare the exact edge and stabilizer formulas with direct state-vector summation.

use linear_algebra::hermitian_eigen::{hermitian_eigen_checked, SpectrumPolicy};
use linear_algebra::linear_algebra::complex_matrix::{CMatrix, C64};
use std::f64::consts::FRAC_PI_4;

fn cycle(n: usize) -> Vec<(usize, usize)> {
    (0..n).map(|u| (u, (u + 1) % n)).collect()
}

fn bipartite(a: usize, b: usize) -> Vec<(usize, usize)> {
    (0..a)
        .flat_map(|u| (a..a + b).map(move |v| (u, v)))
        .collect()
}

fn ising_energies(n: usize, edges: &[(usize, usize)]) -> Vec<f64> {
    (0..1 << n)
        .map(|bits| {
            edges
                .iter()
                .map(|&(u, v)| {
                    if ((bits >> u) ^ (bits >> v)) & 1 == 0 {
                        1.0
                    } else {
                        -1.0
                    }
                })
                .sum()
        })
        .collect()
}

fn edge_defect(state: &[C64], u: usize, v: usize) -> f64 {
    let masks = [0, 1 << v, 1 << u, (1 << u) | (1 << v)];
    let mut pair = CMatrix::zeros(4, 4);
    for base in 0..state.len() {
        if base & masks[3] == 0 {
            for i in 0..4 {
                for j in 0..4 {
                    pair[(i, j)] += state[base | masks[i]] * state[base | masks[j]].conj();
                }
            }
        }
    }
    let a = CMatrix::from_fn(2, 2, |i, j| {
        pair[(2 * i, 2 * j)] + pair[(2 * i + 1, 2 * j + 1)]
    });
    let b = CMatrix::from_fn(2, 2, |i, j| pair[(i, j)] + pair[(i + 2, j + 2)]);
    let residual = pair - CMatrix::from_fn(4, 4, |i, j| a[(i / 2, j / 2)] * b[(i % 2, j % 2)]);
    let policy = SpectrumPolicy::new(4, 4096, 1e-14, 1e-9).unwrap();
    hermitian_eigen_checked(&residual, policy)
        .unwrap()
        .eigenvalues()
        .iter()
        .map(|value| value.abs())
        .sum()
}

fn stabilizer(state: &[C64], energies: &[f64], v: usize) -> f64 {
    // K_v = U(pi/4) X_v U(pi/4)^*, including the orientation sign.
    let sum: C64 = (0..state.len())
        .map(|bits| {
            let flipped = bits ^ (1 << v);
            let phase = C64::from_polar(1.0, FRAC_PI_4 * (energies[bits] - energies[flipped]));
            state[flipped].conj() * phase * state[bits]
        })
        .sum();
    assert!(sum.im.abs() < 1e-11);
    sum.re
}

fn predicted_defect(degree_u: usize, degree_v: usize, offset: f64) -> f64 {
    let cosine = (2.0 * offset).sin().abs();
    let sine = (2.0 * offset).cos().abs();
    let a = sine * cosine.powi(degree_u as i32 - 1);
    let b = sine * cosine.powi(degree_v as i32 - 1);
    a.max(b).max((a + b + a * b) / 2.0)
}

fn product_lower_bound(degree: usize, offset: f64) -> f64 {
    let local = (2.0 * offset).sin().abs().powi(degree as i32);
    let star = (2.0 * offset).cos().abs().powi(degree as i32);
    let (mut lo, mut hi) = (0.0, 1.0);
    for _ in 0..54 {
        let mid: f64 = (lo + hi) / 2.0;
        if mid + (mid + local) * mid.powi(degree as i32) <= star {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    lo
}

fn direct_checks(name: &str, n: usize, edges: &[(usize, usize)], offsets: &[f64]) {
    let energies = ising_energies(n, edges);
    let mut degrees = vec![0; n];
    for &(u, v) in edges {
        degrees[u] += 1;
        degrees[v] += 1;
    }
    let normalization = 1.0 / (energies.len() as f64).sqrt();
    for &offset in offsets {
        let theta = FRAC_PI_4 + offset;
        let state: Vec<_> = energies
            .iter()
            .map(|energy| C64::from_polar(normalization, -theta * energy))
            .collect();
        let mut largest_defect: f64 = 0.0;
        let mut max_edge_error: f64 = 0.0;
        let mut min_stabilizer: f64 = 1.0;
        let mut max_stabilizer_error: f64 = 0.0;
        for &(u, v) in edges {
            let actual = edge_defect(&state, u, v);
            largest_defect = largest_defect.max(actual);
            max_edge_error = max_edge_error
                .max((actual - predicted_defect(degrees[u], degrees[v], offset)).abs());
        }
        for (v, &degree) in degrees.iter().enumerate() {
            let actual = stabilizer(&state, &energies, v);
            min_stabilizer = min_stabilizer.min(actual);
            max_stabilizer_error =
                max_stabilizer_error.max((actual - (2.0 * offset).cos().powi(degree as i32)).abs());
        }
        assert!(max_stabilizer_error < 1e-11);
        if name == "triangle_control" {
            assert!((largest_defect - 1.0).abs() < 1e-12);
        } else {
            assert!(max_edge_error < 1e-11);
        }
        let regular = degrees.iter().all(|&degree| degree == degrees[0]);
        let bound = if regular && name != "triangle_control" {
            product_lower_bound(degrees[0], offset).to_string()
        } else {
            String::new()
        };
        println!("direct,{name},{n},{},{offset:.8},{largest_defect:.16e},{min_stabilizer:.16e},{bound},{max_edge_error:.16e},{max_stabilizer_error:.16e}", edges.len());
    }
}

fn main() {
    let offsets = [-0.11, -0.02, 0.0, 0.02, 0.07, 0.23, -FRAC_PI_4];
    println!("method,graph,sites,edges,scaled_timing_offset,max_edge_defect,min_signed_stabilizer,product_error_lower_bound,max_edge_disagreement,max_stabilizer_disagreement");
    for n in [5, 8] {
        direct_checks(&format!("C{n}"), n, &cycle(n), &offsets);
    }
    for (a, b) in [(2, 3), (3, 3), (4, 4), (6, 6)] {
        direct_checks(&format!("K{a}_{b}"), a + b, &bipartite(a, b), &offsets);
    }
    direct_checks("triangle_control", 3, &cycle(3), &[0.0]);
    for degree in [2, 3, 4, 6, 8, 16, 32] {
        for offset in [0.005, 0.02, 0.05, 0.1] {
            let edge = predicted_defect(degree, degree, offset);
            let star = (2.0_f64 * offset).cos().powi(degree as i32);
            let bound = product_lower_bound(degree, offset);
            println!("formula,K{degree}_{degree},{},{},{offset:.8},{edge:.16e},{star:.16e},{bound:.16e},,", degree*2,degree*degree);
        }
    }
}
