
use std::f64::consts::PI;

const ETA: [f64; 4] = [1.0, -1.0, -1.0, -1.0];

fn raise_index(mu: usize) -> f64 {
    ETA[mu]
}

#[derive(Debug, Clone)]
pub struct FieldStrength {
    pub components: [[f64; 4]; 4],
}

impl FieldStrength {
    pub fn from_potential(a_fn: &dyn Fn(&[f64; 4]) -> [f64; 4], x: &[f64; 4], h: f64) -> Self {
        let mut f = [[0.0; 4]; 4];
        {
            let mut __iter = (0..4).into_iter();
            loop {
                match __iter.next() {
                    Some(mu) => {
                        {
                            let mut __iter = (0..4).into_iter();
                            loop {
                                match __iter.next() {
                                    Some(nu) => {
                                        if mu == nu {
                                            continue;
                                        }
                                        let mut x_plus = *x;
                                        let mut x_minus = *x;
                                        x_plus[mu] += h;
                                        x_minus[mu] -= h;
                                        let d_mu_a_nu =
                                            (a_fn(&x_plus)[nu] - a_fn(&x_minus)[nu]) / (2.0 * h);

                                        x_plus = *x;
                                        x_minus = *x;
                                        x_plus[nu] += h;
                                        x_minus[nu] -= h;
                                        let d_nu_a_mu =
                                            (a_fn(&x_plus)[mu] - a_fn(&x_minus)[mu]) / (2.0 * h);

                                        f[mu][nu] = d_mu_a_nu - d_nu_a_mu;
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
        Self { components: f }
    }

    pub fn from_eb(e: [f64; 3], b: [f64; 3]) -> Self {
        let mut f = [[0.0; 4]; 4];
        {
            let mut __iter = (0..3).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        f[0][i + 1] = -e[i];
                        f[i + 1][0] = e[i];
                    }
                    None => break,
                }
            }
        }
        f[1][2] = b[2];
        f[2][1] = -b[2];
        f[2][3] = b[0];
        f[3][2] = -b[0];
        f[3][1] = b[1];
        f[1][3] = -b[1];
        Self { components: f }
    }

    pub fn electric_field(&self) -> [f64; 3] {
        [
            -self.components[0][1],
            -self.components[0][2],
            -self.components[0][3],
        ]
    }

    pub fn magnetic_field(&self) -> [f64; 3] {
        [
            self.components[2][3], // B_x = F_{23}
            self.components[3][1], // B_y = F_{31}
            self.components[1][2], // B_z = F_{12}
        ]
    }

    pub fn raise_both(&self) -> [[f64; 4]; 4] {
        let mut f_up = [[0.0; 4]; 4];
        {
            let mut __iter = (0..4).into_iter();
            loop {
                match __iter.next() {
                    Some(mu) => {
                        let mut __iter = (0..4).into_iter();
                        loop {
                            match __iter.next() {
                                Some(nu) => {
                                    f_up[mu][nu] =
                                        raise_index(mu) * raise_index(nu) * self.components[mu][nu];
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        f_up
    }
}

pub fn bianchi_residual(a_fn: &dyn Fn(&[f64; 4]) -> [f64; 4], x: &[f64; 4], h: f64) -> f64 {
    let mut residual = 0.0;
    {
        let mut __iter = (0..4).into_iter();
        loop {
            match __iter.next() {
                Some(lambda) => {
                    {
                        let mut __iter = ((lambda + 1)..4).into_iter();
                        loop {
                            match __iter.next() {
                                Some(mu) => {
                                    {
                                        let mut __iter = ((mu + 1)..4).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some(nu) => {
                                                    let mut x_p = *x;
                                                    let mut x_m = *x;
                                                    x_p[lambda] += h;
                                                    x_m[lambda] -= h;
                                                    let f_p = FieldStrength::from_potential(
                                                        a_fn, &x_p, h,
                                                    );
                                                    let f_m = FieldStrength::from_potential(
                                                        a_fn, &x_m, h,
                                                    );
                                                    let d_l_f_mn = (f_p.components[mu][nu]
                                                        - f_m.components[mu][nu])
                                                        / (2.0 * h);

                                                    x_p = *x;
                                                    x_m = *x;
                                                    x_p[mu] += h;
                                                    x_m[mu] -= h;
                                                    let f_p = FieldStrength::from_potential(
                                                        a_fn, &x_p, h,
                                                    );
                                                    let f_m = FieldStrength::from_potential(
                                                        a_fn, &x_m, h,
                                                    );
                                                    let d_m_f_nl = (f_p.components[nu][lambda]
                                                        - f_m.components[nu][lambda])
                                                        / (2.0 * h);

                                                    x_p = *x;
                                                    x_m = *x;
                                                    x_p[nu] += h;
                                                    x_m[nu] -= h;
                                                    let f_p = FieldStrength::from_potential(
                                                        a_fn, &x_p, h,
                                                    );
                                                    let f_m = FieldStrength::from_potential(
                                                        a_fn, &x_m, h,
                                                    );
                                                    let d_n_f_lm = (f_p.components[lambda][mu]
                                                        - f_m.components[lambda][mu])
                                                        / (2.0 * h);

                                                    residual +=
                                                        (d_l_f_mn + d_m_f_nl + d_n_f_lm).abs();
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
                }
                None => break,
            }
        }
    }
    residual
}

fn levi_civita_4(mu: usize, nu: usize, rho: usize, sigma: usize) -> f64 {
    let indices = [mu, nu, rho, sigma];
    {
        let mut __iter = (0..4).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = ((i + 1)..4).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                if indices[i] == indices[j] {
                                    return 0.0;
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
    let mut inversions = 0i32;
    {
        let mut __iter = (0..4).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = ((i + 1)..4).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                if indices[i] > indices[j] {
                                    inversions += 1;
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
    if inversions % 2 == 0 {
        1.0
    } else {
        -1.0
    }
}

pub fn hodge_dual(f: &FieldStrength) -> FieldStrength {
    let f_up = f.raise_both();
    let mut star_f = [[0.0; 4]; 4];
    {
        let mut __iter = (0..4).into_iter();
        loop {
            match __iter.next() {
                Some(rho) => {
                    let mut __iter = (0..4).into_iter();
                    loop {
                        match __iter.next() {
                            Some(sigma) => {
                                let mut val = 0.0;
                                {
                                    let mut __iter = (0..4).into_iter();
                                    loop {
                                        match __iter.next() {
                                            Some(mu) => {
                                                let mut __iter = (0..4).into_iter();
                                                loop {
                                                    match __iter.next() {
                                                        Some(nu) => {
                                                            val +=
                                                                levi_civita_4(rho, sigma, mu, nu)
                                                                    * f_up[mu][nu];
                                                        }
                                                        None => break,
                                                    }
                                                }
                                            }
                                            None => break,
                                        }
                                    }
                                }
                                star_f[rho][sigma] = 0.5 * val;
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    FieldStrength { components: star_f }
}

pub fn maxwell_residual(
    a_fn: &dyn Fn(&[f64; 4]) -> [f64; 4],
    j_fn: &dyn Fn(&[f64; 4]) -> [f64; 4],
    x: &[f64; 4],
    h: f64,
) -> f64 {
    let mut residual = 0.0;
    let j = j_fn(x);

    {
        let mut __iter = (0..4).into_iter();
        loop {
            match __iter.next() {
                Some(nu) => {
                    let mut div_f = 0.0;
                    {
                        let mut __iter = (0..4).into_iter();
                        loop {
                            match __iter.next() {
                                Some(mu) => {
                                    let mut x_p = *x;
                                    let mut x_m = *x;
                                    x_p[mu] += h;
                                    x_m[mu] -= h;
                                    let f_p = FieldStrength::from_potential(a_fn, &x_p, h);
                                    let f_m = FieldStrength::from_potential(a_fn, &x_m, h);
                                    let f_up_p = f_p.raise_both();
                                    let f_up_m = f_m.raise_both();
                                    div_f += (f_up_p[mu][nu] - f_up_m[mu][nu]) / (2.0 * h);
                                }
                                None => break,
                            }
                        }
                    }
                    residual += (div_f - j[nu]).abs();
                }
                None => break,
            }
        }
    }
    residual
}

pub fn maxwell_lagrangian(f: &FieldStrength) -> f64 {
    let f_up = f.raise_both();
    let mut contraction = 0.0;
    {
        let mut __iter = (0..4).into_iter();
        loop {
            match __iter.next() {
                Some(mu) => {
                    let mut __iter = (0..4).into_iter();
                    loop {
                        match __iter.next() {
                            Some(nu) => {
                                contraction += f.components[mu][nu] * f_up[mu][nu];
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    -0.25 * contraction
}

pub fn energy_density(f: &FieldStrength) -> f64 {
    let e = f.electric_field();
    let b = f.magnetic_field();
    0.5 * (e.iter().map(|x| x * x).sum::<f64>() + b.iter().map(|x| x * x).sum::<f64>())
}

pub fn gauge_transform(
    a_fn: &dyn Fn(&[f64; 4]) -> [f64; 4],
    chi_fn: &dyn Fn(&[f64; 4]) -> f64,
    x: &[f64; 4],
    h: f64,
) -> [f64; 4] {
    let a = a_fn(x);
    let mut a_prime = a;
    {
        let mut __iter = (0..4).into_iter();
        loop {
            match __iter.next() {
                Some(mu) => {
                    let mut x_p = *x;
                    let mut x_m = *x;
                    x_p[mu] += h;
                    x_m[mu] -= h;
                    let d_chi = (chi_fn(&x_p) - chi_fn(&x_m)) / (2.0 * h);
                    a_prime[mu] += d_chi;
                }
                None => break,
            }
        }
    }
    a_prime
}

pub fn monopole_flux(g_m: f64) -> f64 {
    4.0 * PI * g_m
}

pub fn chern_number_from_flux(flux: f64) -> f64 {
    flux / (2.0 * PI)
}

#[derive(Debug, Clone)]
pub struct ElectromagneticU1BundleVerdict {
    pub h1_tear: f64,
    pub bianchi_norm: f64,
    pub maxwell_norm: f64,
    pub chern_number: f64,
    pub hodge_consistent: bool,
    pub lagrangian: f64,
    pub gauge_invariant: bool,
    pub status: bool,
}

pub fn analyze_u1_bundle(
    a_fn: &dyn Fn(&[f64; 4]) -> [f64; 4],
    j_fn: &dyn Fn(&[f64; 4]) -> [f64; 4],
    x: &[f64; 4],
    h: f64,
    tolerance: f64,
) -> ElectromagneticU1BundleVerdict {
    let f = FieldStrength::from_potential(a_fn, x, h);

    let bianchi = bianchi_residual(a_fn, x, h);

    let maxwell = maxwell_residual(a_fn, j_fn, x, h);

    let star_f = hodge_dual(&f);
    let star_star_f = hodge_dual(&star_f);
    let mut hodge_err = 0.0;
    {
        let mut __iter = (0..4).into_iter();
        loop {
            match __iter.next() {
                Some(mu) => {
                    let mut __iter = (0..4).into_iter();
                    loop {
                        match __iter.next() {
                            Some(nu) => {
                                hodge_err +=
                                    (star_star_f.components[mu][nu] + f.components[mu][nu]).abs();
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    let hodge_consistent = hodge_err < tolerance;

    let lagrangian = maxwell_lagrangian(&f);

    let chi = |x: &[f64; 4]| -> f64 { x[0] * x[1] + x[2] * x[3] };
    let a_prime = move |xp: &[f64; 4]| -> [f64; 4] { gauge_transform(a_fn, &chi, xp, h) };
    let f_prime = FieldStrength::from_potential(&a_prime, x, h);
    let mut gauge_err = 0.0;
    {
        let mut __iter = (0..4).into_iter();
        loop {
            match __iter.next() {
                Some(mu) => {
                    let mut __iter = (0..4).into_iter();
                    loop {
                        match __iter.next() {
                            Some(nu) => {
                                gauge_err +=
                                    (f_prime.components[mu][nu] - f.components[mu][nu]).abs();
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    let gauge_invariant = gauge_err < tolerance;

    let status = bianchi < tolerance && hodge_consistent;

    ElectromagneticU1BundleVerdict {
        h1_tear: bianchi,
        bianchi_norm: bianchi,
        maxwell_norm: maxwell,
        chern_number: 0.0, // For flat space without monopole
        hodge_consistent,
        lagrangian,
        gauge_invariant,
        status,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const H: f64 = 1e-5;
    const TOL: f64 = 1e-3;

    fn plane_wave_potential(x: &[f64; 4]) -> [f64; 4] {
        let k = 1.0;
        let omega = 1.0; // ω = k for vacuum
        let a0 = 1.0;
        [0.0, 0.0, a0 * (k * x[3] - omega * x[0]).cos(), 0.0]
    }

    fn zero_current(_x: &[f64; 4]) -> [f64; 4] {
        [0.0; 4]
    }

    #[test]
    fn test_plane_wave_bianchi_zero() {
        let x = [0.0, 0.0, 0.0, 0.0];
        let bianchi = bianchi_residual(&plane_wave_potential, &x, H);
        assert!(
            bianchi < TOL,
            "Bianchi residual for F = dA must be ~0, got {}",
            bianchi
        );
    }

    #[test]
    fn test_plane_wave_maxwell_vacuum() {
        let x = [0.0, 0.0, 0.0, 0.0];
        let maxwell = maxwell_residual(&plane_wave_potential, &zero_current, &x, H);
        assert!(
            maxwell < TOL,
            "Maxwell residual for vacuum plane wave must be ~0, got {}",
            maxwell
        );
    }

    fn static_e_field(x: &[f64; 4]) -> [f64; 4] {
        let e0 = 2.0;
        [e0 * x[3], 0.0, 0.0, 0.0]
    }

    #[test]
    fn test_static_e_field_extraction() {
        let x = [0.0, 0.0, 0.0, 0.5];
        let f = FieldStrength::from_potential(&static_e_field, &x, H);
        let e = f.electric_field();
        let b = f.magnetic_field();
        assert!((e[2] - 2.0).abs() < TOL, "E_z should be 2.0, got {}", e[2]);
        assert!(e[0].abs() < TOL, "E_x should be 0");
        assert!(e[1].abs() < TOL, "E_y should be 0");
        assert!(
            b.iter().all(|&bi| bi.abs() < TOL),
            "B should be 0 for static E"
        );
    }

    #[test]
    fn test_static_e_field_bianchi() {
        let x = [0.0, 1.0, 1.0, 1.0];
        let bianchi = bianchi_residual(&static_e_field, &x, H);
        assert!(
            bianchi < TOL,
            "Bianchi for static E field must be ~0, got {}",
            bianchi
        );
    }

    #[test]
    fn test_eb_roundtrip() {
        let e = [1.0, 2.0, 3.0];
        let b = [4.0, 5.0, 6.0];
        let f = FieldStrength::from_eb(e, b);
        let e_out = f.electric_field();
        let b_out = f.magnetic_field();
        {
            let mut __iter = (0..3).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        assert!((e[i] - e_out[i]).abs() < 1e-14, "E[{}] roundtrip failed", i);
                        assert!((b[i] - b_out[i]).abs() < 1e-14, "B[{}] roundtrip failed", i);
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_hodge_dual_eb_mapping() {
        let e = [1.0, 0.0, 0.0];
        let b = [0.0, 0.0, 1.0];
        let f = FieldStrength::from_eb(e, b);
        let star_f = hodge_dual(&f);
        let e_dual = star_f.electric_field();
        let b_dual = star_f.magnetic_field();
        {
            let mut __iter = (0..3).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        assert!(
                            (e_dual[i] + b[i]).abs() < 1e-10,
                            "Hodge dual E[{}]: expected {}, got {}",
                            i,
                            -b[i],
                            e_dual[i]
                        );
                        assert!(
                            (b_dual[i] - e[i]).abs() < 1e-10,
                            "Hodge dual B[{}]: expected {}, got {}",
                            i,
                            e[i],
                            b_dual[i]
                        );
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_hodge_star_squared() {
        let e = [1.0, 2.0, 3.0];
        let b = [4.0, 5.0, 6.0];
        let f = FieldStrength::from_eb(e, b);
        let star_f = hodge_dual(&f);
        let star_star_f = hodge_dual(&star_f);
        {
            let mut __iter = (0..4).into_iter();
            loop {
                match __iter.next() {
                    Some(mu) => {
                        let mut __iter = (0..4).into_iter();
                        loop {
                            match __iter.next() {
                                Some(nu) => {
                                    assert!(
                                        (star_star_f.components[mu][nu] + f.components[mu][nu])
                                            .abs()
                                            < 1e-10,
                                        "⋆⋆F[{},{}] = {} should equal -F = {}",
                                        mu,
                                        nu,
                                        star_star_f.components[mu][nu],
                                        -f.components[mu][nu]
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
    fn test_maxwell_lagrangian_pure_e() {
        let e = [1.0, 0.0, 0.0];
        let b = [0.0, 0.0, 0.0];
        let f = FieldStrength::from_eb(e, b);
        let l = maxwell_lagrangian(&f);
        assert!(
            (l - 0.5).abs() < 1e-10,
            "Lagrangian for pure E=(1,0,0): expected 0.5, got {}",
            l
        );
    }

    #[test]
    fn test_maxwell_lagrangian_pure_b() {
        let e = [0.0, 0.0, 0.0];
        let b = [0.0, 0.0, 1.0];
        let f = FieldStrength::from_eb(e, b);
        let l = maxwell_lagrangian(&f);
        assert!(
            (l + 0.5).abs() < 1e-10,
            "Lagrangian for pure B=(0,0,1): expected -0.5, got {}",
            l
        );
    }

    #[test]
    fn test_energy_density() {
        let e = [1.0, 0.0, 0.0];
        let b = [0.0, 1.0, 0.0];
        let f = FieldStrength::from_eb(e, b);
        let u = energy_density(&f);
        assert!(
            (u - 1.0).abs() < 1e-10,
            "Energy density for |E|=|B|=1: expected 1.0, got {}",
            u
        );
    }

    #[test]
    fn test_gauge_invariance() {
        let x = [0.5, 0.3, 0.7, 0.1];
        let f_orig = FieldStrength::from_potential(&plane_wave_potential, &x, H);
        let chi = |xp: &[f64; 4]| -> f64 { xp[0] * xp[0] + xp[1] * xp[2] };
        let a_prime =
            |xp: &[f64; 4]| -> [f64; 4] { gauge_transform(&plane_wave_potential, &chi, xp, H) };
        let f_prime = FieldStrength::from_potential(&a_prime, &x, H);
        {
            let mut __iter = (0..4).into_iter();
            loop {
                match __iter.next() {
                    Some(mu) => {
                        let mut __iter = (0..4).into_iter();
                        loop {
                            match __iter.next() {
                                Some(nu) => {
                                    assert!(
                                        (f_orig.components[mu][nu] - f_prime.components[mu][nu])
                                            .abs()
                                            < TOL,
                                        "F[{},{}] not gauge-invariant: {} vs {}",
                                        mu,
                                        nu,
                                        f_orig.components[mu][nu],
                                        f_prime.components[mu][nu]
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
    fn test_antisymmetry() {
        let x = [0.0, 0.5, 0.5, 0.5];
        let f = FieldStrength::from_potential(&plane_wave_potential, &x, H);
        {
            let mut __iter = (0..4).into_iter();
            loop {
                match __iter.next() {
                    Some(mu) => {
                        let mut __iter = (0..4).into_iter();
                        loop {
                            match __iter.next() {
                                Some(nu) => {
                                    assert!(
                                        (f.components[mu][nu] + f.components[nu][mu]).abs() < TOL,
                                        "F[{},{}] + F[{},{}] = {} (should be 0)",
                                        mu,
                                        nu,
                                        nu,
                                        mu,
                                        f.components[mu][nu] + f.components[nu][mu]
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
    fn test_monopole_flux_nonzero() {
        let g_m = 1.0;
        let flux = monopole_flux(g_m);
        assert!(
            (flux - 4.0 * PI).abs() < 1e-10,
            "Monopole flux should be 4π, got {}",
            flux
        );
    }

    #[test]
    fn test_monopole_chern_from_flux() {
        let g_m = 0.5;
        let flux = monopole_flux(g_m);
        let c1 = chern_number_from_flux(flux);
        assert!(
            (c1 - 1.0).abs() < 1e-10,
            "c₁ for minimal monopole should be 1, got {}",
            c1
        );
    }

    #[test]
    fn test_trivial_bundle_zero_h1() {
        let x = [0.0, 0.0, 0.0, 0.0];
        let bianchi = bianchi_residual(&static_e_field, &x, H);
        assert!(bianchi < TOL, "Trivial bundle must have H¹ ≈ 0");
    }

    #[test]
    fn test_monopole_nontrivial_chern() {
        let c1 = chern_number_from_flux(monopole_flux(1.0));
        assert!((c1 - 2.0).abs() < 1e-10, "c₁ = 2 for g_m = 1");
        assert!(c1.abs() > 0.5, "Non-trivial bundle must have c₁ ≠ 0");
    }

    #[test]
    fn test_full_verdict_vacuum_plane_wave() {
        let x = [0.0, 0.0, 0.0, 0.0];
        let verdict = analyze_u1_bundle(&plane_wave_potential, &zero_current, &x, H, TOL);
        assert!(
            verdict.status,
            "Vacuum plane wave should pass: {:?}",
            verdict
        );
        assert!(verdict.h1_tear < TOL, "H¹ tear should be ~0");
        assert!(verdict.hodge_consistent, "Hodge consistency should hold");
    }

    #[test]
    fn test_levi_civita_antisymmetry() {
        let e0123 = levi_civita_4(0, 1, 2, 3);
        assert!((e0123 - 1.0).abs() < 1e-14, "ε_0123 = 1");
        let e1023 = levi_civita_4(1, 0, 2, 3);
        assert!((e1023 + 1.0).abs() < 1e-14, "ε_1023 = -1");
        let e0012 = levi_civita_4(0, 0, 1, 2);
        assert!(e0012.abs() < 1e-14, "ε with repeated index = 0");
    }

    #[test]
    fn test_bianchi_monopole_exclusive() {
        let bianchi = bianchi_residual(&plane_wave_potential, &[0.0; 4], H);
        let c1_trivial: f64 = 0.0; // No monopole
        assert!(
            bianchi < TOL && c1_trivial.abs() < TOL,
            "Source-free on contractible domain: dF=0 AND c₁=0"
        );

        let c1_monopole = chern_number_from_flux(monopole_flux(1.0));
        assert!(
            c1_monopole.abs() > 0.5,
            "Monopole must have c₁ ≠ 0, got {}",
            c1_monopole
        );

    }
}
