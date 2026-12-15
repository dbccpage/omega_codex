
use std::f64::consts::TAU; // 2π

pub fn euler_characteristic(betti: &[i64]) -> i64 {
    betti
        .iter()
        .enumerate()
        .map(|(i, &b)| if i % 2 == 0 { b } else { -b })
        .sum()
}

pub fn chern_number_approx(curvatures: &[f64], cell_areas: &[f64]) -> f64 {
    let integral: f64 = curvatures.iter().zip(cell_areas).map(|(f, a)| f * a).sum();
    integral / TAU
}

pub fn chern_number_integer(curvatures: &[f64], cell_areas: &[f64]) -> i64 {
    chern_number_approx(curvatures, cell_areas).round() as i64
}

pub fn pontryagin_number(pontryagin_density: &[f64], cell_volumes: &[f64]) -> f64 {
    let integral: f64 = pontryagin_density
        .iter()
        .zip(cell_volumes)
        .map(|(r, v)| r * v)
        .sum();
    integral / (8.0 * std::f64::consts::PI * std::f64::consts::PI)
}

pub fn winding_number(phases: &[f64]) -> i64 {
    let n = phases.len();
    let total: f64 = (0..n)
        .map(|i| {
            let mut delta = phases[(i + 1) % n] - phases[i];
            while delta > std::f64::consts::PI {
                delta -= TAU;
            }
            while delta < -std::f64::consts::PI {
                delta += TAU;
            }
            delta
        })
        .sum();
    (total / TAU).round() as i64
}

pub fn berry_phase(overlaps: &[(f64, f64)]) -> f64 {
    let (mut re, mut im) = (1.0_f64, 0.0_f64);
    for &(or_, oi) in overlaps {
        let new_re = re * or_ - im * oi;
        let new_im = re * oi + im * or_;
        re = new_re;
        im = new_im;
    }
    im.atan2(re) // arg(product) = Berry phase mod 2π
}

pub fn check_cech_cocycle(
    transitions: &std::collections::HashMap<(usize, usize), f64>,
    triples: &[(usize, usize, usize)],
    tol: f64,
) -> Result<(), Vec<(usize, usize, usize)>> {
    let mut failures = Vec::new();
    for &(i, j, k) in triples {
        let gij = transitions.get(&(i, j)).copied().unwrap_or(0.0);
        let gjk = transitions.get(&(j, k)).copied().unwrap_or(0.0);
        let gik = transitions.get(&(i, k)).copied().unwrap_or(0.0);
        let mut diff = gij + gjk - gik;
        while diff > std::f64::consts::PI {
            diff -= TAU;
        }
        while diff < -std::f64::consts::PI {
            diff += TAU;
        }
        if diff.abs() > tol {
            failures.push((i, j, k));
        }
    }
    if failures.is_empty() {
        Ok(())
    } else {
        Err(failures)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashMap;

    #[test]
    fn test_euler_sphere_s2() {
        assert_eq!(euler_characteristic(&[1, 0, 1]), 2);
    }

    #[test]
    fn test_euler_torus_t2() {
        assert_eq!(euler_characteristic(&[1, 2, 1]), 0);
    }

    #[test]
    fn test_euler_circle() {
        assert_eq!(euler_characteristic(&[1, 1]), 0);
    }

    #[test]
    fn test_euler_point() {
        assert_eq!(euler_characteristic(&[1]), 1);
    }

    #[test]
    fn test_chern_number_trivial_bundle() {
        let f = vec![0.0_f64; 10];
        let a = vec![1.0_f64; 10];
        assert_eq!(chern_number_integer(&f, &a), 0);
    }

    #[test]
    fn test_chern_number_unit_monopole() {
        let n = 1000usize;
        let total_area = 1.0_f64;
        let cell_area = total_area / n as f64;
        let curvature = TAU / total_area; // F = 2π everywhere
        let f = vec![curvature; n];
        let a = vec![cell_area; n];
        assert_eq!(
            chern_number_integer(&f, &a),
            1,
            "Dirac monopole should give c₁=1"
        );
    }

    #[test]
    fn test_winding_number_once_around() {
        let n = 100usize;
        let phases: Vec<f64> = (0..n).map(|i| TAU * i as f64 / n as f64).collect();
        assert_eq!(winding_number(&phases), 1);
    }

    #[test]
    fn test_winding_number_constant() {
        let phases = vec![1.0_f64; 50];
        assert_eq!(winding_number(&phases), 0);
    }

    #[test]
    fn test_winding_number_opposite() {
        let n = 100usize;
        let phases: Vec<f64> = (0..n).map(|i| -(TAU * i as f64 / n as f64)).collect();
        assert_eq!(winding_number(&phases), -1);
    }

    #[test]
    fn test_berry_phase_trivial_loop() {
        let overlaps = vec![(1.0_f64, 0.0_f64); 20];
        let gamma = berry_phase(&overlaps);
        assert!(gamma.abs() < 1e-12);
    }

    #[test]
    fn test_berry_phase_half_turn() {
        let theta = std::f64::consts::PI / 4.0;
        let overlaps = vec![(theta.cos(), theta.sin()); 4];
        let gamma = berry_phase(&overlaps);
        assert!(
            (gamma - std::f64::consts::PI).abs() < 1e-12,
            "Expected π, got {}",
            gamma
        );
    }

    #[test]
    fn test_cech_cocycle_trivial_bundle() {
        let mut t = HashMap::new();
        t.insert((0, 1), 0.0_f64);
        t.insert((1, 2), 0.0_f64);
        t.insert((0, 2), 0.0_f64);
        assert!(check_cech_cocycle(&t, &[(0, 1, 2)], 1e-10).is_ok());
    }

    #[test]
    fn test_cech_cocycle_failing() {
        let mut t = HashMap::new();
        t.insert((0, 1), 0.1_f64);
        t.insert((1, 2), 0.2_f64);
        t.insert((0, 2), 0.5_f64); // 0.1 + 0.2 ≠ 0.5
        let result = check_cech_cocycle(&t, &[(0, 1, 2)], 1e-6);
        assert!(result.is_err(), "Cocycle should fail");
    }
}
