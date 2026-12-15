
const DIM: usize = 4;

const COUPLING_8PI_G: f64 = 8.0 * std::f64::consts::PI;

const H_METRIC: f64 = 1e-6;

pub struct Metric {
    pub g: Box<dyn Fn(&[f64; DIM]) -> [[f64; DIM]; DIM]>,
}

pub fn inverse_4x4(m: &[[f64; DIM]; DIM]) -> Option<[[f64; DIM]; DIM]> {
    let a = m;
    let det = det_4x4(a);
    if det.abs() < 1e-30 {
        return None;
    }
    let inv_det = 1.0 / det;

    let mut inv = [[0.0; DIM]; DIM];
    {
        let mut __iter = (0..DIM).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    {
                        let mut __iter = (0..DIM).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    inv[i][j] = cofactor_4x4(a, j, i) * inv_det;
                                }
                                None => break,
                            }
                        }
                    }
                }
                None => break,
            }
        }
    }
    Some(inv)
}

fn det_4x4(a: &[[f64; DIM]; DIM]) -> f64 {
    let mut det = 0.0;
    {
        let mut __iter = (0..4).into_iter();
        loop {
            match __iter.next() {
                Some(j) => {
                    let sign = if j % 2 == 0 { 1.0 } else { -1.0 };
                    det += sign * a[0][j] * minor_3x3(a, 0, j);
                }
                None => break,
            }
        }
    }
    det
}

fn minor_3x3(a: &[[f64; DIM]; DIM], r: usize, c: usize) -> f64 {
    let mut sub = [[0.0; 3]; 3];
    let mut si = 0;
    {
        let mut __iter = (0..4).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    if i == r {
                        continue;
                    }
                    let mut sj = 0;
                    {
                        let mut __iter = (0..4).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    if j == c {
                                        continue;
                                    }
                                    sub[si][sj] = a[i][j];
                                    sj += 1;
                                }
                                None => break,
                            }
                        }
                    }
                    si += 1;
                }
                None => break,
            }
        }
    }
    sub[0][0] * (sub[1][1] * sub[2][2] - sub[1][2] * sub[2][1])
        - sub[0][1] * (sub[1][0] * sub[2][2] - sub[1][2] * sub[2][0])
        + sub[0][2] * (sub[1][0] * sub[2][1] - sub[1][1] * sub[2][0])
}

fn cofactor_4x4(a: &[[f64; DIM]; DIM], i: usize, j: usize) -> f64 {
    let sign = if (i + j) % 2 == 0 { 1.0 } else { -1.0 };
    sign * minor_3x3(a, i, j)
}

pub fn christoffel(metric: &Metric, x: &[f64; DIM]) -> [[[f64; DIM]; DIM]; DIM] {
    let g_inv = inverse_4x4(&(metric.g)(x)).expect("metric must be nondegenerate");

    let mut dg = [[[0.0; DIM]; DIM]; DIM]; // dg[sigma][mu][nu]
    {
        let mut __iter = (0..DIM).into_iter();
        loop {
            match __iter.next() {
                Some(sigma) => {
                    let mut x_plus = *x;
                    let mut x_minus = *x;
                    x_plus[sigma] += H_METRIC;
                    x_minus[sigma] -= H_METRIC;
                    let g_plus = (metric.g)(&x_plus);
                    let g_minus = (metric.g)(&x_minus);
                    {
                        let mut __iter = (0..DIM).into_iter();
                        loop {
                            match __iter.next() {
                                Some(mu) => {
                                    let mut __iter = (0..DIM).into_iter();
                                    loop {
                                        match __iter.next() {
                                            Some(nu) => {
                                                dg[sigma][mu][nu] = (g_plus[mu][nu]
                                                    - g_minus[mu][nu])
                                                    / (2.0 * H_METRIC);
                                            }
                                            None => break,
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                }
                None => break,
            }
        }
    }

    let mut gamma = [[[0.0; DIM]; DIM]; DIM]; // gamma[alpha][mu][nu]
    {
        let mut __iter = (0..DIM).into_iter();
        loop {
            match __iter.next() {
                Some(alpha) => {
                    let mut __iter = (0..DIM).into_iter();
                    loop {
                        match __iter.next() {
                            Some(mu) => {
                                let mut __iter = (0..DIM).into_iter();
                                loop {
                                    match __iter.next() {
                                        Some(nu) => {
                                            let mut sum = 0.0;
                                            {
                                                let mut __iter = (0..DIM).into_iter();
                                                loop {
                                                    match __iter.next() {
                                                        Some(beta) => {
                                                            sum += g_inv[alpha][beta]
                                                                * (dg[mu][beta][nu]
                                                                    + dg[nu][beta][mu]
                                                                    - dg[beta][mu][nu]);
                                                        }
                                                        None => break,
                                                    }
                                                }
                                            }
                                            gamma[alpha][mu][nu] = 0.5 * sum;
                                        }
                                        None => break,
                                    }
                                }
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    gamma
}

pub fn riemann(metric: &Metric, x: &[f64; DIM]) -> [[[[f64; DIM]; DIM]; DIM]; DIM] {
    let gamma_x = christoffel(metric, x);

    let mut dgamma = [[[[0.0; DIM]; DIM]; DIM]; DIM]; // dgamma[sigma][alpha][mu][nu]
    {
        let mut __iter = (0..DIM).into_iter();
        loop {
            match __iter.next() {
                Some(sigma) => {
                    let mut x_plus = *x;
                    let mut x_minus = *x;
                    x_plus[sigma] += H_METRIC;
                    x_minus[sigma] -= H_METRIC;
                    let g_plus = christoffel(metric, &x_plus);
                    let g_minus = christoffel(metric, &x_minus);
                    {
                        let mut __iter = (0..DIM).into_iter();
                        loop {
                            match __iter.next() {
                                Some(alpha) => {
                                    let mut __iter = (0..DIM).into_iter();
                                    loop {
                                        match __iter.next() {
                                            Some(mu) => {
                                                let mut __iter = (0..DIM).into_iter();
                                                loop {
                                                    match __iter.next() {
                                                        Some(nu) => {
                                                            dgamma[sigma][alpha][mu][nu] = (g_plus
                                                                [alpha][mu][nu]
                                                                - g_minus[alpha][mu][nu])
                                                                / (2.0 * H_METRIC);
                                                        }
                                                        None => break,
                                                    }
                                                }
                                            }
                                            None => break,
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                }
                None => break,
            }
        }
    }

    let mut r = [[[[0.0; DIM]; DIM]; DIM]; DIM];
    {
        let mut __iter = (0..DIM).into_iter();
        loop {
            match __iter.next() {
                Some(alpha) => {
                    let mut __iter = (0..DIM).into_iter();
                    loop {
                        match __iter.next() {
                            Some(beta) => {
                                let mut __iter = (0..DIM).into_iter();
                                loop {
                                    match __iter.next() {
                                        Some(mu) => {
                                            let mut __iter = (0..DIM).into_iter();
                                            loop {
                                                match __iter.next() {
                                                    Some(nu) => {
                                                        let mut val = dgamma[mu][alpha][nu][beta]
                                                            - dgamma[nu][alpha][mu][beta];
                                                        {
                                                            let mut __iter = (0..DIM).into_iter();
                                                            loop {
                                                                match __iter.next() {
                                                                    Some(lambda) => {
                                                                        val += gamma_x[alpha][mu]
                                                                            [lambda]
                                                                            * gamma_x[lambda][nu]
                                                                                [beta]
                                                                            - gamma_x[alpha][nu]
                                                                                [lambda]
                                                                                * gamma_x[lambda]
                                                                                    [mu][beta];
                                                                    }
                                                                    None => break,
                                                                }
                                                            }
                                                        }
                                                        r[alpha][beta][mu][nu] = val;
                                                    }
                                                    None => break,
                                                }
                                            }
                                        }
                                        None => break,
                                    }
                                }
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    r
}

pub fn ricci_tensor(metric: &Metric, x: &[f64; DIM]) -> [[f64; DIM]; DIM] {
    let r = riemann(metric, x);
    let mut ric = [[0.0; DIM]; DIM];
    {
        let mut __iter = (0..DIM).into_iter();
        loop {
            match __iter.next() {
                Some(mu) => {
                    let mut __iter = (0..DIM).into_iter();
                    loop {
                        match __iter.next() {
                            Some(nu) => {
                                let mut __iter = (0..DIM).into_iter();
                                loop {
                                    match __iter.next() {
                                        Some(alpha) => {
                                            ric[mu][nu] += r[alpha][mu][alpha][nu];
                                        }
                                        None => break,
                                    }
                                }
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    ric
}

pub fn scalar_curvature(metric: &Metric, x: &[f64; DIM]) -> f64 {
    let g_inv = inverse_4x4(&(metric.g)(x)).expect("metric must be nondegenerate");
    let ric = ricci_tensor(metric, x);
    let mut r = 0.0;
    {
        let mut __iter = (0..DIM).into_iter();
        loop {
            match __iter.next() {
                Some(mu) => {
                    let mut __iter = (0..DIM).into_iter();
                    loop {
                        match __iter.next() {
                            Some(nu) => {
                                r += g_inv[mu][nu] * ric[mu][nu];
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    r
}

pub fn einstein_tensor(metric: &Metric, x: &[f64; DIM]) -> [[f64; DIM]; DIM] {
    let g = (metric.g)(x);
    let ric = ricci_tensor(metric, x);
    let r = {
        let g_inv = inverse_4x4(&g).expect("metric must be nondegenerate");
        let mut s = 0.0;
        {
            let mut __iter = (0..DIM).into_iter();
            loop {
                match __iter.next() {
                    Some(mu) => {
                        let mut __iter = (0..DIM).into_iter();
                        loop {
                            match __iter.next() {
                                Some(nu) => {
                                    s += g_inv[mu][nu] * ric[mu][nu];
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        s
    };

    let mut ein = [[0.0; DIM]; DIM];
    {
        let mut __iter = (0..DIM).into_iter();
        loop {
            match __iter.next() {
                Some(mu) => {
                    let mut __iter = (0..DIM).into_iter();
                    loop {
                        match __iter.next() {
                            Some(nu) => {
                                ein[mu][nu] = ric[mu][nu] - 0.5 * r * g[mu][nu];
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    ein
}

pub struct StressEnergy {
    pub t: Box<dyn Fn(&[f64; DIM]) -> [[f64; DIM]; DIM]>,
}

pub fn vacuum_stress_energy() -> StressEnergy {
    StressEnergy {
        t: Box::new(|_| [[0.0; DIM]; DIM]),
    }
}

pub fn perfect_fluid_stress_energy(rho: f64, pressure: f64, metric: &Metric) -> [[f64; DIM]; DIM] {
    let _ = |x: &[f64; DIM]| -> [[f64; DIM]; DIM] {
        let g = (metric.g)(x);
        let mut t = [[0.0; DIM]; DIM];
        t[0][0] = rho;
        {
            let mut __iter = (1..DIM).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        t[i][i] = pressure * g[i][i]; // already has correct sign from metric
                    }
                    None => break,
                }
            }
        }
        t
    };
    let mut t = [[0.0; DIM]; DIM];
    t[0][0] = rho;
    {
        let mut __iter = (1..DIM).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    t[i][i] = pressure;
                }
                None => break,
            }
        }
    }
    t
}

pub fn h1_point(einstein: &[[f64; DIM]; DIM], stress_energy: &[[f64; DIM]; DIM]) -> f64 {
    let mut h1 = 0.0;
    {
        let mut __iter = (0..DIM).into_iter();
        loop {
            match __iter.next() {
                Some(mu) => {
                    let mut __iter = (0..DIM).into_iter();
                    loop {
                        match __iter.next() {
                            Some(nu) => {
                                h1 += (einstein[mu][nu] - COUPLING_8PI_G * stress_energy[mu][nu])
                                    .abs();
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    h1
}

pub fn h1_patch(metric: &Metric, stress_energy: &StressEnergy, points: &[[f64; DIM]]) -> f64 {
    let mut total = 0.0;
    {
        let mut __iter = (points).into_iter();
        loop {
            match __iter.next() {
                Some(x) => {
                    let ein = einstein_tensor(metric, x);
                    let t = (stress_energy.t)(x);
                    total += h1_point(&ein, &t);
                }
                None => break,
            }
        }
    }
    total / (points.len() as f64)
}

#[derive(Debug, Clone)]
pub struct EinsteinFieldVerdict {
    pub h1_obstruction: f64,
    pub max_discrepancy: f64,
    pub is_solution: bool,
    pub n_points: usize,
    pub scalar_curvature_sample: f64,
}

pub fn evaluate_einstein_equations(
    metric: &Metric,
    stress_energy: &StressEnergy,
    points: &[[f64; DIM]],
    tolerance: f64,
) -> EinsteinFieldVerdict {
    let mut total_h1 = 0.0;
    let mut max_disc = 0.0_f64;

    {
        let mut __iter = (points).into_iter();
        loop {
            match __iter.next() {
                Some(x) => {
                    let ein = einstein_tensor(metric, x);
                    let t = (stress_energy.t)(x);
                    let h1 = h1_point(&ein, &t);
                    total_h1 += h1;
                    max_disc = max_disc.max(h1);
                }
                None => break,
            }
        }
    }

    let avg_h1 = if points.is_empty() {
        0.0
    } else {
        total_h1 / points.len() as f64
    };
    let sc = if points.is_empty() {
        0.0
    } else {
        scalar_curvature(metric, &points[0])
    };

    EinsteinFieldVerdict {
        h1_obstruction: avg_h1,
        max_discrepancy: max_disc,
        is_solution: avg_h1 < tolerance,
        n_points: points.len(),
        scalar_curvature_sample: sc,
    }
}

pub fn minkowski_metric() -> Metric {
    Metric {
        g: Box::new(|_| {
            let mut m = [[0.0; DIM]; DIM];
            m[0][0] = -1.0;
            m[1][1] = 1.0;
            m[2][2] = 1.0;
            m[3][3] = 1.0;
            m
        }),
    }
}

pub fn schwarzschild_metric(r_s: f64) -> Metric {
    Metric {
        g: Box::new(move |x: &[f64; DIM]| {
            let r = x[1];
            let theta = x[2];
            let f = 1.0 - r_s / r; // Schwarzschild factor

            let mut m = [[0.0; DIM]; DIM];
            m[0][0] = -f; // g_tt
            m[1][1] = 1.0 / f; // g_rr
            m[2][2] = r * r; // g_θθ
            m[3][3] = r * r * theta.sin().powi(2); // g_φφ
            m
        }),
    }
}

pub fn frw_metric(a: impl Fn(f64) -> f64 + 'static) -> Metric {
    Metric {
        g: Box::new(move |x: &[f64; DIM]| {
            let t = x[0];
            let r = x[1];
            let theta = x[2];
            let scale = a(t);
            let a2 = scale * scale;

            let mut m = [[0.0; DIM]; DIM];
            m[0][0] = -1.0; // g_tt
            m[1][1] = a2; // g_rr
            m[2][2] = a2 * r * r; // g_θθ
            m[3][3] = a2 * r * r * theta.sin().powi(2); // g_φφ
            m
        }),
    }
}

pub fn de_sitter_metric(hubble: f64) -> Metric {
    frw_metric(move |t| (hubble * t).exp())
}

pub fn bianchi_residual(metric: &Metric, x: &[f64; DIM]) -> f64 {
    let g = (metric.g)(x);
    let g_inv = inverse_4x4(&g).expect("metric must be nondegenerate");

    let g_lower = einstein_tensor(metric, x);
    let mut g_upper = [[0.0; DIM]; DIM];
    {
        let mut __iter = (0..DIM).into_iter();
        loop {
            match __iter.next() {
                Some(mu) => {
                    let mut __iter = (0..DIM).into_iter();
                    loop {
                        match __iter.next() {
                            Some(nu) => {
                                let mut __iter = (0..DIM).into_iter();
                                loop {
                                    match __iter.next() {
                                        Some(alpha) => {
                                            let mut __iter = (0..DIM).into_iter();
                                            loop {
                                                match __iter.next() {
                                                    Some(beta) => {
                                                        g_upper[mu][nu] += g_inv[mu][alpha]
                                                            * g_inv[nu][beta]
                                                            * g_lower[alpha][beta];
                                                    }
                                                    None => break,
                                                }
                                            }
                                        }
                                        None => break,
                                    }
                                }
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }

    let gamma = christoffel(metric, x);
    let mut div = [0.0; DIM];

    {
        let mut __iter = (0..DIM).into_iter();
        loop {
            match __iter.next() {
                Some(nu) => {
                    {
                        let mut __iter = (0..DIM).into_iter();
                        loop {
                            match __iter.next() {
                                Some(mu) => {
                                    let mut x_plus = *x;
                                    let mut x_minus = *x;
                                    x_plus[mu] += H_METRIC;
                                    x_minus[mu] -= H_METRIC;

                                    let g_p = einstein_tensor(metric, &x_plus);
                                    let g_m = einstein_tensor(metric, &x_minus);
                                    let g_inv_p =
                                        inverse_4x4(&(metric.g)(&x_plus)).expect("nondegenerate");
                                    let g_inv_m =
                                        inverse_4x4(&(metric.g)(&x_minus)).expect("nondegenerate");

                                    let mut gu_p = 0.0;
                                    let mut gu_m = 0.0;
                                    {
                                        let mut __iter = (0..DIM).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some(a) => {
                                                    let mut __iter = (0..DIM).into_iter();
                                                    loop {
                                                        match __iter.next() {
                                                            Some(b) => {
                                                                gu_p += g_inv_p[mu][a]
                                                                    * g_inv_p[nu][b]
                                                                    * g_p[a][b];
                                                                gu_m += g_inv_m[mu][a]
                                                                    * g_inv_m[nu][b]
                                                                    * g_m[a][b];
                                                            }
                                                            None => break,
                                                        }
                                                    }
                                                }
                                                None => break,
                                            }
                                        }
                                    }
                                    div[nu] += (gu_p - gu_m) / (2.0 * H_METRIC);
                                }
                                None => break,
                            }
                        }
                    }

                    {
                        let mut __iter = (0..DIM).into_iter();
                        loop {
                            match __iter.next() {
                                Some(mu) => {
                                    let mut __iter = (0..DIM).into_iter();
                                    loop {
                                        match __iter.next() {
                                            Some(lambda) => {
                                                div[nu] +=
                                                    gamma[mu][mu][lambda] * g_upper[lambda][nu];
                                                div[nu] +=
                                                    gamma[nu][mu][lambda] * g_upper[mu][lambda];
                                            }
                                            None => break,
                                        }
                                    }
                                }
                                None => break,
                            }
                        }
                    }
                }
                None => break,
            }
        }
    }

    div.iter().map(|d| d.abs()).sum()
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::f64::consts::PI;

    #[test]
    fn test_minkowski_christoffel_vanish() {
        let m = minkowski_metric();
        let x = [0.0, 1.0, PI / 4.0, 0.0];
        let gamma = christoffel(&m, &x);
        let norm: f64 = gamma
            .iter()
            .flat_map(|a| a.iter().flat_map(|b| b.iter()))
            .map(|v| v.abs())
            .sum();
        assert!(
            norm < 1e-8,
            "Minkowski Christoffel symbols must vanish, got L1 = {}",
            norm
        );
    }

    #[test]
    fn test_minkowski_riemann_vanishes() {
        let m = minkowski_metric();
        let x = [0.0, 1.0, PI / 4.0, 0.0];
        let r = riemann(&m, &x);
        let norm: f64 = r
            .iter()
            .flat_map(|a| a.iter().flat_map(|b| b.iter().flat_map(|c| c.iter())))
            .map(|v| v.abs())
            .sum();
        assert!(
            norm < 1e-4,
            "Minkowski Riemann tensor must vanish, got L1 = {}",
            norm
        );
    }

    #[test]
    fn test_minkowski_ricci_vanishes() {
        let m = minkowski_metric();
        let x = [0.0, 1.0, PI / 4.0, 0.0];
        let ric = ricci_tensor(&m, &x);
        let norm: f64 = ric.iter().flat_map(|row| row.iter()).map(|v| v.abs()).sum();
        assert!(
            norm < 1e-4,
            "Minkowski Ricci tensor must vanish, got L1 = {}",
            norm
        );
    }

    #[test]
    fn test_minkowski_einstein_vanishes() {
        let m = minkowski_metric();
        let x = [0.0, 1.0, PI / 4.0, 0.0];
        let ein = einstein_tensor(&m, &x);
        let norm: f64 = ein.iter().flat_map(|row| row.iter()).map(|v| v.abs()).sum();
        assert!(
            norm < 1e-4,
            "Minkowski Einstein tensor must vanish, got L1 = {}",
            norm
        );
    }

    #[test]
    fn test_minkowski_h1_zero() {
        let m = minkowski_metric();
        let se = vacuum_stress_energy();
        let points = vec![[0.0, 1.0, PI / 4.0, 0.0], [1.0, 2.0, PI / 3.0, PI / 6.0]];
        let verdict = evaluate_einstein_equations(&m, &se, &points, 1e-3);
        assert!(
            verdict.is_solution,
            "Minkowski + vacuum must be a solution, h1 = {}",
            verdict.h1_obstruction
        );
    }

    #[test]
    fn test_schwarzschild_is_vacuum_solution() {
        let r_s = 2.0; // Schwarzschild radius
        let m = schwarzschild_metric(r_s);
        let se = vacuum_stress_energy();
        let points = vec![[0.0, 10.0, PI / 2.0, 0.0]];
        let verdict = evaluate_einstein_equations(&m, &se, &points, 0.1);
        assert!(
            verdict.is_solution,
            "Schwarzschild must satisfy vacuum Einstein eqs, h1 = {}",
            verdict.h1_obstruction
        );
    }

    #[test]
    fn test_schwarzschild_scalar_curvature_vanishes() {
        let r_s = 2.0;
        let m = schwarzschild_metric(r_s);
        let x = [0.0, 10.0, PI / 2.0, 0.0];
        let r = scalar_curvature(&m, &x);
        assert!(
            r.abs() < 0.1,
            "Schwarzschild scalar curvature must vanish, got R = {}",
            r
        );
    }

    #[test]
    fn test_schwarzschild_christoffel_nonzero() {
        let r_s = 2.0;
        let m = schwarzschild_metric(r_s);
        let x = [0.0, 10.0, PI / 2.0, 0.0];
        let gamma = christoffel(&m, &x);
        let norm: f64 = gamma
            .iter()
            .flat_map(|a| a.iter().flat_map(|b| b.iter()))
            .map(|v| v.abs())
            .sum();
        assert!(
            norm > 1e-6,
            "Schwarzschild must have nonzero Christoffel symbols"
        );
    }

    #[test]
    fn test_inverse_minkowski() {
        let eta = [
            [-1.0, 0.0, 0.0, 0.0],
            [0.0, 1.0, 0.0, 0.0],
            [0.0, 0.0, 1.0, 0.0],
            [0.0, 0.0, 0.0, 1.0],
        ];
        let inv = inverse_4x4(&eta).expect("Minkowski must be invertible");
        {
            let mut __iter = (0..DIM).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..DIM).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    assert!(
                                        (inv[i][j] - eta[i][j]).abs() < 1e-12,
                                        "η^{{-1}}[{}][{}] = {}, expected {}",
                                        i,
                                        j,
                                        inv[i][j],
                                        eta[i][j]
                                    );
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_inverse_diagonal() {
        let m = [
            [2.0, 0.0, 0.0, 0.0],
            [0.0, 3.0, 0.0, 0.0],
            [0.0, 0.0, 4.0, 0.0],
            [0.0, 0.0, 0.0, 5.0],
        ];
        let inv = inverse_4x4(&m).expect("diagonal must be invertible");
        assert!((inv[0][0] - 0.5).abs() < 1e-12);
        assert!((inv[1][1] - 1.0 / 3.0).abs() < 1e-12);
        assert!((inv[2][2] - 0.25).abs() < 1e-12);
        assert!((inv[3][3] - 0.2).abs() < 1e-12);
    }

    #[test]
    fn test_inverse_product_is_identity() {
        let m = [
            [1.0, 0.2, 0.0, 0.0],
            [0.2, 2.0, 0.1, 0.0],
            [0.0, 0.1, 3.0, 0.3],
            [0.0, 0.0, 0.3, 4.0],
        ];
        let inv = inverse_4x4(&m).expect("must be invertible");
        {
            let mut __iter = (0..DIM).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..DIM).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    let mut prod = 0.0;
                                    {
                                        let mut __iter = (0..DIM).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some(k) => {
                                                    prod += m[i][k] * inv[k][j];
                                                }
                                                None => break,
                                            }
                                        }
                                    }
                                    let expected = if i == j { 1.0 } else { 0.0 };
                                    assert!(
                                        (prod - expected).abs() < 1e-10,
                                        "(M*M^-1)[{}][{}] = {}, expected {}",
                                        i,
                                        j,
                                        prod,
                                        expected
                                    );
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_minkowski_with_matter_fails() {
        let m = minkowski_metric();
        let se = StressEnergy {
            t: Box::new(|_| {
                let mut t = [[0.0; DIM]; DIM];
                t[0][0] = 1.0; // nonzero energy density
                t
            }),
        };
        let points = vec![[0.0, 1.0, PI / 4.0, 0.0]];
        let verdict = evaluate_einstein_equations(&m, &se, &points, 1e-3);
        assert!(
            !verdict.is_solution,
            "Minkowski + matter must NOT be a solution, h1 = {}",
            verdict.h1_obstruction
        );
        assert!(
            verdict.h1_obstruction > 1.0,
            "H¹ should be large for mismatched geometry-matter"
        );
    }

    #[test]
    fn test_schwarzschild_with_matter_fails() {
        let r_s = 2.0;
        let m = schwarzschild_metric(r_s);
        let se = StressEnergy {
            t: Box::new(|_| {
                let mut t = [[0.0; DIM]; DIM];
                t[0][0] = 0.5; // spurious energy density
                t
            }),
        };
        let points = vec![[0.0, 10.0, PI / 2.0, 0.0]];
        let verdict = evaluate_einstein_equations(&m, &se, &points, 1e-3);
        assert!(
            !verdict.is_solution,
            "Schwarzschild + matter must NOT be a solution, h1 = {}",
            verdict.h1_obstruction
        );
    }

    #[test]
    fn test_determinant_identity() {
        let id = [
            [1.0, 0.0, 0.0, 0.0],
            [0.0, 1.0, 0.0, 0.0],
            [0.0, 0.0, 1.0, 0.0],
            [0.0, 0.0, 0.0, 1.0],
        ];
        assert!((det_4x4(&id) - 1.0).abs() < 1e-12);
    }

    #[test]
    fn test_determinant_minkowski() {
        let eta = [
            [-1.0, 0.0, 0.0, 0.0],
            [0.0, 1.0, 0.0, 0.0],
            [0.0, 0.0, 1.0, 0.0],
            [0.0, 0.0, 0.0, 1.0],
        ];
        assert!((det_4x4(&eta) - (-1.0)).abs() < 1e-12);
    }

    #[test]
    fn test_bianchi_identity_schwarzschild() {
        let r_s = 2.0;
        let m = schwarzschild_metric(r_s);
        let x = [0.0, 10.0, PI / 2.0, 0.0];
        let residual = bianchi_residual(&m, &x);
        assert!(
            residual < 1.0,
            "Bianchi identity residual should be small, got {}",
            residual
        );
    }

    #[test]
    fn test_verdict_empty_patch() {
        let m = minkowski_metric();
        let se = vacuum_stress_energy();
        let verdict = evaluate_einstein_equations(&m, &se, &[], 1e-3);
        assert!(
            verdict.is_solution,
            "Empty patch should be trivially satisfied"
        );
        assert_eq!(verdict.n_points, 0);
    }

    #[test]
    fn test_verdict_multi_point_patch() {
        let m = minkowski_metric();
        let se = vacuum_stress_energy();
        let points = vec![
            [0.0, 1.0, PI / 4.0, 0.0],
            [0.0, 2.0, PI / 3.0, PI / 6.0],
            [1.0, 3.0, PI / 2.0, PI / 4.0],
        ];
        let verdict = evaluate_einstein_equations(&m, &se, &points, 1e-3);
        assert!(verdict.is_solution);
        assert_eq!(verdict.n_points, 3);
    }

    #[test]
    fn test_schwarzschild_vacuum_at_multiple_radii() {
        let r_s = 2.0;
        let m = schwarzschild_metric(r_s);
        let se = vacuum_stress_energy();
        let points: Vec<[f64; 4]> = [5.0, 10.0, 20.0, 50.0]
            .iter()
            .map(|&r| [0.0, r, PI / 2.0, 0.0])
            .collect();
        let verdict = evaluate_einstein_equations(&m, &se, &points, 0.5);
        assert!(
            verdict.is_solution,
            "Schwarzschild vacuum at multiple radii must satisfy Einstein eqs, h1 = {}",
            verdict.h1_obstruction
        );
    }
}
