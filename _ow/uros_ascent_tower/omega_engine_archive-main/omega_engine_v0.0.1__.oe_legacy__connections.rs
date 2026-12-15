
#[derive(Debug, Clone)]
pub struct Connection {
    pub one_form: Vec<Vec<Vec<f64>>>,
} // [point][basis_dir][matrix_entry]

impl Connection {
    pub fn flat(n_points: usize, n_dirs: usize, fiber_dim: usize) -> Self {
        Self {
            one_form: vec![vec![vec![0.0; fiber_dim * fiber_dim]; n_dirs]; n_points],
        }
    }
}

pub fn curvature_u1(a: &[f64], dx: f64) -> Vec<f64> {
    let n = a.len();
    (1..n).map(|i| (a[i] - a[i - 1]) / dx).collect() // dA via finite differences
}

pub fn u1_holonomy(a_field: &[f64], dx: f64) -> (f64, f64) {
    let theta: f64 = a_field.iter().map(|&a| a * dx).sum();
    (theta.cos(), theta.sin())
}

pub fn chern_number_approx(curvature: &[f64], area_element: f64) -> f64 {
    curvature.iter().sum::<f64>() * area_element / (2.0 * std::f64::consts::PI)
}

pub fn monopole_connection_north(g_m: f64, theta: f64) -> f64 {
    g_m * (1.0 - theta.cos())
}

pub fn monopole_connection_south(g_m: f64, theta: f64) -> f64 {
    -g_m * (1.0 + theta.cos())
}

pub fn monopole_transition_function(g_m: f64, phi: f64) -> (f64, f64) {
    let arg = -2.0 * g_m * phi;
    (arg.cos(), arg.sin())
}

pub fn transition_winding_number(g_m: f64) -> f64 {
    -2.0 * g_m
}

pub fn dirac_quantization_check(g_m: f64, tolerance: f64) -> (bool, f64) {
    let winding = transition_winding_number(g_m);
    let nearest_int = winding.round();
    let is_quantized = (winding - nearest_int).abs() < tolerance;
    let quantized_charge = -nearest_int / 2.0;
    (is_quantized, quantized_charge)
}

pub fn monopole_curvature(g_m: f64, theta: f64) -> f64 {
    g_m * theta.sin()
}

pub fn monopole_chern_number(g_m: f64) -> f64 {
    2.0 * g_m
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::f64::consts::PI;

    #[test]
    fn test_flat_connection_no_curvature() {
        let a = vec![0.0; 10];
        let f = curvature_u1(&a, 0.1);
        assert!(f.iter().all(|x| x.abs() < 1e-10));
    }

    #[test]
    fn test_monopole_connection_patches_agree_on_equator() {
        let g_m = 1.0;
        let theta = PI / 2.0;
        let a_n = monopole_connection_north(g_m, theta);
        let a_s = monopole_connection_south(g_m, theta);
        let diff = a_s - a_n;
        assert!(
            (diff - (-2.0 * g_m)).abs() < 1e-10,
            "Connection patches must differ by gauge transform on equator"
        );
    }

    #[test]
    fn test_monopole_chern_number_unit_charge() {
        let c1 = monopole_chern_number(0.5);
        assert!(
            (c1 - 1.0).abs() < 1e-10,
            "Minimal monopole must have c_1 = 1"
        );
    }

    #[test]
    fn test_monopole_chern_number_charge_3() {
        let c1 = monopole_chern_number(1.5);
        assert!((c1 - 3.0).abs() < 1e-10, "g_m = 1.5 must give c_1 = 3");
    }

    #[test]
    fn test_dirac_quantization_valid() {
        {
            let mut __iter = (&[0.5, 1.0, 1.5, 2.0, 2.5]).into_iter();
            loop {
                match __iter.next() {
                    Some(&g_m) => {
                        let (is_q, _) = dirac_quantization_check(g_m, 1e-10);
                        assert!(is_q, "g_m = {} should satisfy Dirac quantization", g_m);
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_dirac_quantization_invalid() {
        let (is_q, nearest) = dirac_quantization_check(0.3, 1e-10);
        assert!(!is_q, "g_m = 0.3 should NOT satisfy Dirac quantization");
        assert!(
            (nearest - 0.5).abs() < 1e-10,
            "Nearest quantized charge should be 0.5"
        );
    }

    #[test]
    fn test_transition_winding_number_integrality() {
        {
            let mut __iter = (&[0.5, 1.0, 1.5, 2.0]).into_iter();
            loop {
                match __iter.next() {
                    Some(&g_m) => {
                        let winding = transition_winding_number(g_m);
                        let rounded = winding.round();
                        assert!(
                            (winding - rounded).abs() < 1e-10,
                            "Winding number {} for g_m = {} must be integer",
                            winding,
                            g_m
                        );
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_transition_function_periodicity() {
        let g_m = 1.0; // quantized
        let (re_0, im_0) = monopole_transition_function(g_m, 0.0);
        let (re_2pi, im_2pi) = monopole_transition_function(g_m, 2.0 * PI);
        assert!(
            (re_0 - re_2pi).abs() < 1e-10 && (im_0 - im_2pi).abs() < 1e-10,
            "Transition function must be periodic for quantized charge"
        );
    }

    #[test]
    fn test_curvature_integrates_to_chern_number() {
        let g_m = 1.0;
        let n_theta = 100;
        let n_phi = 100;
        let d_theta = PI / (n_theta as f64);
        let d_phi = 2.0 * PI / (n_phi as f64);

        let mut integral = 0.0;
        {
            let mut __iter = (0..n_theta).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let theta = (i as f64 + 0.5) * d_theta;
                        let f = monopole_curvature(g_m, theta);
                        integral += f * d_theta * d_phi * (n_phi as f64);
                    }
                    None => break,
                }
            }
        }

        let c1 = integral / (2.0 * PI);
        assert!(
            (c1 - 2.0 * g_m).abs() < 0.1,
            "Numerical c_1 = {} should equal 2*g_m = {}",
            c1,
            2.0 * g_m
        );
    }
}
