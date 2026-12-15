
pub fn action_functional<L: Fn(f64, f64, f64) -> f64>(path: &[f64], dt: f64, lagrangian: L) -> f64 {
    let n = path.len() - 1;
    let t_final = n as f64 * dt;

    crate::ascent::lambdas::l002::integral::simpson(
        |t| {
            let idx_f = t / dt;
            let idx = (idx_f as usize).min(n - 1);
            let frac = idx_f - idx as f64;
            let q = path[idx] * (1.0 - frac) + path[(idx + 1).min(n)] * frac;

            let q_dot = if idx > 0 && idx < n {
                crate::ascent::lambdas::l005::diff::deriv_central(
                    |s| {
                        let i = (s / dt) as usize;
                        let i = i.min(n - 1);
                        let f = s / dt - i as f64;
                        path[i] * (1.0 - f) + path[(i + 1).min(n)] * f
                    },
                    t,
                    dt,
                )
            } else {
                if idx == 0 {
                    (path[1] - path[0]) / dt
                } else {
                    (path[n] - path[n - 1]) / dt
                }
            };

            lagrangian(q, q_dot, t)
        },
        0.0,
        t_final,
        if n % 2 == 0 { n } else { n - 1 }, // Simpson needs even n
    )
}

pub fn gluing_defect(section_a: &[f64], section_b: &[f64]) -> f64 {
    section_a
        .iter()
        .zip(section_b.iter())
        .map(|(a, b)| (a - b).abs())
        .fold(0.0_f64, f64::max)
}

pub fn total_gluing_defect(
    sections: &[Vec<f64>],
    overlaps: &[(usize, usize, usize, usize)],
) -> f64 {
    overlaps
        .iter()
        .map(|&(i, j, start_i, start_j)| {
            let len = (sections[i].len() - start_i).min(sections[j].len() - start_j);
            gluing_defect(
                &sections[i][start_i..start_i + len],
                &sections[j][start_j..start_j + len],
            )
        })
        .sum()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_action_functional_free_particle() {
        let dt = 0.01_f64;
        let v = 2.0_f64; // uniform speed
        let t_final = 1.0_f64;
        let n = (t_final / dt) as usize;
        let path: Vec<f64> = (0..=n).map(|i| v * i as f64 * dt).collect();
        let s = action_functional(&path, dt, |_q, q_dot, _t| 0.5 * q_dot * q_dot);
        assert!((s - 2.0).abs() < 0.05, "Expected S≈2.0, got {}", s);
    }

    #[test]
    fn test_action_functional_constant_path() {
        let path = vec![3.0_f64; 101];
        let s = action_functional(&path, 0.01, |_q, q_dot, _t| 0.5 * q_dot * q_dot);
        assert!(s.abs() < 1e-6, "Constant path should give S≈0, got {}", s);
    }

    #[test]
    fn test_gluing_defect_identical_sections() {
        let s = vec![1.0_f64, 2.0, 3.0];
        assert_eq!(gluing_defect(&s, &s), 0.0);
    }

    #[test]
    fn test_gluing_defect_known_value() {
        let a = vec![0.0_f64, 1.0, 2.0];
        let b = vec![0.5_f64, 1.5, 2.5];
        assert!((gluing_defect(&a, &b) - 0.5).abs() < 1e-14);
    }

    #[test]
    fn test_total_gluing_defect_single_overlap() {
        let sections = vec![vec![0.0_f64, 1.0, 2.0], vec![0.5_f64, 1.5, 2.5]];
        let overlaps = vec![(0usize, 1usize, 0usize, 0usize)];
        let d = total_gluing_defect(&sections, &overlaps);
        assert!((d - 0.5).abs() < 1e-14, "Expected 0.5, got {}", d);
    }
}
