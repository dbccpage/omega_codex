//! Finite numerical check of the PO-000 two-qubit linear-entropy fixture.

use linear_algebra::hermitian_eigen::{hermitian_eigen_checked, SpectrumPolicy};
use linear_algebra::linear_algebra::complex_matrix::{CMatrix, C64};

const ORDER: usize = 12;
const GRID_DENOMINATOR: usize = 4096;
const RELATIVE_TOLERANCE: f64 = 0.01;

fn factorial(n: usize) -> f64 {
    (1..=n).map(|k| k as f64).product()
}

fn entropy_closed(h: f64, t: f64) -> f64 {
    let omega = (1.0 + 4.0 * h * h).sqrt();
    let real = 1.5 * t.sin().powi(2) - (1.5 + 4.0 * h) * ((omega * t).sin() / omega).powi(2);
    let imag = 0.75 * (2.0 * t).sin() - (1.25 / omega) * (2.0 * omega * t).sin();
    (real * real + imag * imag) / 8.0
}

fn coefficients(h: f64, detuning: f64) -> [f64; ORDER + 1] {
    let omega_squared = 1.0 + 4.0 * h * h;
    let mut real = [0.0; ORDER + 1];
    let mut imag = [0.0; ORDER + 1];
    for j in 0..=ORDER / 2 {
        let sign = if j % 2 == 0 { 1.0 } else { -1.0 };
        if j > 0 {
            let k = 2 * j;
            real[k] = -sign * 2.0_f64.powi(k as i32) / factorial(k)
                * (0.75 - (0.75 + 2.0 * h) * omega_squared.powi(j as i32 - 1));
        }
        let k = 2 * j + 1;
        if k <= ORDER {
            imag[k] = sign * 2.0_f64.powi(k as i32) / factorial(k)
                * (0.75 - 1.25 * omega_squared.powi(j as i32));
        }
    }
    let mut entropy = std::array::from_fn(|degree| {
        (0..=degree)
            .map(|k| real[k] * real[degree - k] + imag[k] * imag[degree - k])
            .sum::<f64>()
            / 8.0
    });
    let quartic = detuning * (2.0 + detuning) / 6.0;
    assert!((entropy[2] - 0.125).abs() < 1e-14);
    assert!((entropy[4] - quartic).abs() < 1e-13);
    assert!((1..=ORDER).step_by(2).all(|degree| entropy[degree] == 0.0));
    // Evaluate the algebraic factorization to keep small detunings resolved.
    entropy[4] = quartic;
    entropy
}

fn series(c: &[f64; ORDER + 1], t: f64, order: usize) -> f64 {
    (2..=order)
        .step_by(2)
        .map(|k| c[k] * t.powi(k as i32))
        .sum()
}

fn first_grid_crossings(
    entropy: f64,
    coefficients: &[f64; ORDER + 1],
    t: f64,
    index: usize,
    crossings: &mut [Option<usize>; 4],
) {
    let leading = coefficients[2] * t * t;
    for (order, crossing) in [2, 4, 6, 12].into_iter().zip(crossings) {
        if crossing.is_none()
            && (entropy - series(coefficients, t, order)).abs() > RELATIVE_TOLERANCE * leading
        {
            *crossing = Some(index);
        }
    }
}

fn run_case(detuning: f64) {
    let h = (1.0 + detuning) / 2.0_f64.sqrt();
    let q = 1.0 + 4.0 * h * h;
    let c = coefficients(h, detuning);
    if detuning == 0.0 {
        assert!((c[6] - (0.7 - 1.0 / 2.0_f64.sqrt())).abs() < 1e-13);
    }

    let hamiltonian = CMatrix::from_fn(4, 4, |row, col| {
        let entry = match row ^ col {
            0 => [1.0, -1.0, -1.0, 1.0][row],
            1 | 2 => h,
            _ => 0.0,
        };
        C64::new(entry, 0.0)
    });
    let policy = SpectrumPolicy::new(4, 4096, 1e-14, 1e-10).expect("valid spectrum policy");
    let spectrum =
        hermitian_eigen_checked(&hamiltonian, policy).expect("validated numerical eigensystem");
    let eigenvectors = spectrum.eigenvectors();
    let initial = [
        (2.0 + 3.0_f64.sqrt()) / 4.0,
        0.25,
        0.25,
        (2.0 - 3.0_f64.sqrt()) / 4.0,
    ];
    let overlaps: [C64; 4] = std::array::from_fn(|i| {
        (0..4)
            .map(|row| eigenvectors[(row, i)].conj() * initial[row])
            .sum()
    });
    let mut max_disagreement = 0.0_f64;
    let mut max_norm_defect = 0.0_f64;
    let mut crossings = [None; 4];
    for index in 1..=2 * GRID_DENOMINATOR {
        let t = index as f64 / GRID_DENOMINATOR as f64;
        let phases: [C64; 4] = std::array::from_fn(|i| {
            C64::from_polar(1.0, -t * spectrum.eigenvalues()[i]) * overlaps[i]
        });
        let state: [C64; 4] =
            std::array::from_fn(|row| (0..4).map(|i| eigenvectors[(row, i)] * phases[i]).sum());
        let spectral = 2.0 * (state[0] * state[3] - state[1] * state[2]).norm_sqr();
        let closed = entropy_closed(h, t);
        max_disagreement = max_disagreement.max((spectral - closed).abs());
        max_norm_defect =
            max_norm_defect.max((state.iter().map(|amp| amp.norm_sqr()).sum::<f64>() - 1.0).abs());
        first_grid_crossings(closed, &c, t, index, &mut crossings);

        // Compare the written Taylor bound at the sampled points, with a
        // floating-point allowance. The exact interval check is separate.
        for order in [2, 4, 6, 12] {
            let radius = 4.0 * q.sqrt();
            let envelope = (radius * t).powi((order + 2) as i32) / factorial(order + 2);
            assert!((closed - series(&c, t, order)).abs() <= envelope + 1e-12);
        }
    }
    assert!(max_disagreement < 1e-10 && max_norm_defect < 1e-10);

    let term_ratio = |numerator: f64, denominator: f64| {
        if numerator == 0.0 || denominator == 0.0 {
            String::new()
        } else {
            format!("{:.16e}", (numerator / denominator).abs().sqrt())
        }
    };
    let crossing = |index: Option<usize>| index.map_or_else(String::new, |value| value.to_string());
    println!(
        "{detuning:.16e},{h:.16e},{:.16e},{:.16e},{:.16e},{:.16e},{},{},{},{},{},{},{max_disagreement:.16e},{max_norm_defect:.16e}",
        c[2], c[4], c[6], c[8], term_ratio(c[2], c[4]), term_ratio(c[4], c[6]),
        crossing(crossings[0]), crossing(crossings[1]), crossing(crossings[2]), crossing(crossings[3]),
    );
}

fn main() {
    println!("relative_detuning,h,c2,c4,c6,c8,quadratic_quartic_balance,quartic_sextic_balance,first_grid_index_2,first_grid_index_4,first_grid_index_6,first_grid_index_12,max_entropy_disagreement,max_norm_defect");
    run_case(-1.0);
    run_case(0.0);
    for exponent in [2, 4, 6, 8, 10, 12, 16, 20, 24, 32, 40] {
        let detuning = 2.0_f64.powi(-exponent);
        run_case(detuning);
        run_case(-detuning);
    }
}
