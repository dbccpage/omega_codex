// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l055__elasticity.rs bytes=27325 sha256=d0752c8923c30650dc83322a308e6ce0e92acfc5ee3c5f51a2d58d5cba09ba15
// ── Lambda 513: Volume VII (Theory of Elasticity) ──
// Stress-strain tensor as presheaf morphism; Hooke's law is the linear
// approximation of the material's response functor.
//
// Strain presheaf: U ↦ ε|_U (symmetric rank-2 tensor)
// Stress presheaf: U ↦ σ|_U (symmetric rank-2 tensor)
// Hooke's law: σ_ij = C_ijkl ε_kl (linear presheaf morphism)
//
// H¹ = 0  ⟹ elastic regime, Hooke's law exact, deformation reversible
// H¹ > 0  ⟹ plastic regime, nonlinear corrections, irreversible
//
// Compressed into L055 (Connections): stiffness tensor C_ijkl is a
// fiber-metric object relating tensor presheaves over the material body.

/// Spatial dimension.
pub const DIM: usize = 3;

/// Symmetric strain tensor ε_ij (Voigt: 6 independent components).
/// Storage: [ε_11, ε_22, ε_33, ε_23, ε_13, ε_12] (Voigt notation).
pub type StrainVoigt = [f64; 6];

/// Symmetric stress tensor σ_ij (Voigt notation).
pub type StressVoigt = [f64; 6];

/// 6×6 stiffness matrix C (Voigt form of C_ijkl).
pub type StiffnessMatrix = [[f64; 6]; 6];

/// Material point with strain, stress, and material properties.
#[derive(Clone, Debug)]
pub struct MaterialPoint {
    pub strain: StrainVoigt,
    pub label: usize,
}

/// Material properties for an isotropic linear elastic solid.
#[derive(Clone, Debug, Copy)]
pub struct IsotropicMaterial {
    /// Young's modulus E (Pa).
    pub young: f64,
    /// Poisson's ratio ν.
    pub poisson: f64,
    /// Yield strain (von Mises equivalent).
    pub yield_strain: f64,
}

/// Nonlinear material response: stress = f(strain).
/// Returns (stress, is_yielded).
pub type ResponseFn = Box<dyn Fn(&StrainVoigt, &IsotropicMaterial) -> (StressVoigt, bool)>;

/// Verdict from evaluating the stress-strain presheaf morphism.
#[derive(Clone, Debug)]
pub struct ElasticityVerdict {
    pub h1_obstruction: f64,
    pub max_departure: f64,
    pub n_points: usize,
    pub n_yielded: usize,
    pub fraction_elastic: f64,
    pub von_mises_max: f64,
    pub is_elastic: bool,
}

// ── Isotropic stiffness matrix ──

/// Build the 6×6 isotropic stiffness matrix from (E, ν).
/// C = (E / ((1+ν)(1-2ν))) * [...] for 3D isotropic.
pub fn isotropic_stiffness(mat: &IsotropicMaterial) -> StiffnessMatrix {
    let e = mat.young;
    let nu = mat.poisson;
    let factor = e / ((1.0 + nu) * (1.0 - 2.0 * nu));
    let mut c = [[0.0; 6]; 6];

    // Diagonal: normal components
    c[0][0] = factor * (1.0 - nu);
    c[1][1] = factor * (1.0 - nu);
    c[2][2] = factor * (1.0 - nu);

    // Off-diagonal: normal-normal coupling
    c[0][1] = factor * nu;
    c[0][2] = factor * nu;
    c[1][0] = factor * nu;
    c[1][2] = factor * nu;
    c[2][0] = factor * nu;
    c[2][1] = factor * nu;

    // Shear components: we want 2G, because StrainVoigt uses tensor shear components ε_ij (not γ_ij)
    c[3][3] = factor * (1.0 - 2.0 * nu);
    c[4][4] = factor * (1.0 - 2.0 * nu);
    c[5][5] = factor * (1.0 - 2.0 * nu);

    c
}

/// Compliance matrix S = C⁻¹ for isotropic material.
pub fn isotropic_compliance(mat: &IsotropicMaterial) -> StiffnessMatrix {
    let e = mat.young;
    let nu = mat.poisson;
    let mut s = [[0.0; 6]; 6];

    s[0][0] = 1.0 / e;
    s[1][1] = 1.0 / e;
    s[2][2] = 1.0 / e;

    s[0][1] = -nu / e;
    s[0][2] = -nu / e;
    s[1][0] = -nu / e;
    s[1][2] = -nu / e;
    s[2][0] = -nu / e;
    s[2][1] = -nu / e;

    s[3][3] = (1.0 + nu) / e;
    s[4][4] = (1.0 + nu) / e;
    s[5][5] = (1.0 + nu) / e;

    s
}

// ── Hooke's law (linear presheaf morphism) ──

/// σ = C · ε (matrix-vector product in Voigt notation).
pub fn hooke_stress(strain: &StrainVoigt, c: &StiffnessMatrix) -> StressVoigt {
    let mut sigma = [0.0; 6];
    {
        let mut __iter = (0..6).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..6).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                sigma[i] += c[i][j] * strain[j];
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    sigma
}

/// Recover strain from stress: ε = S · σ.
pub fn hooke_strain(stress: &StressVoigt, s: &StiffnessMatrix) -> StrainVoigt {
    let mut eps = [0.0; 6];
    {
        let mut __iter = (0..6).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..6).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                eps[i] += s[i][j] * stress[j];
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    eps
}

// ── Von Mises equivalent strain ──

/// Von Mises equivalent strain:
/// ε_eq = sqrt(2/3) * sqrt(Σ (ε_ij - ε_m δ_ij)²)
/// where ε_m = (ε_11 + ε_22 + ε_33)/3 is the mean strain.
pub fn von_mises_strain(strain: &StrainVoigt) -> f64 {
    let em = (strain[0] + strain[1] + strain[2]) / 3.0;
    let d0 = strain[0] - em;
    let d1 = strain[1] - em;
    let d2 = strain[2] - em;
    // Deviatoric: d_ij d_ij = d0² + d1² + d2² + 2*(ε_23² + ε_13² + ε_12²)
    // Note: Voigt shear components store engineering strain (2*ε_ij for i≠j)
    // but we treat them as tensor components here for consistency.
    let dev_sq = d0 * d0
        + d1 * d1
        + d2 * d2
        + 2.0 * (strain[3] * strain[3] + strain[4] * strain[4] + strain[5] * strain[5]);
    (2.0 / 3.0 * dev_sq).sqrt()
}

/// Von Mises equivalent stress from stress tensor.
pub fn von_mises_stress(stress: &StressVoigt) -> f64 {
    let s1 = stress[0];
    let s2 = stress[1];
    let s3 = stress[2];
    let s4 = stress[3]; // σ_23
    let s5 = stress[4]; // σ_13
    let s6 = stress[5]; // σ_12
    let vm_sq = 0.5 * ((s1 - s2).powi(2) + (s2 - s3).powi(2) + (s3 - s1).powi(2))
        + 3.0 * (s4 * s4 + s5 * s5 + s6 * s6);
    vm_sq.sqrt()
}

// ── Nonlinear response (elastic-plastic) ──

/// Elastic-perfectly-plastic response: linear up to yield, then constant stress.
pub fn elastic_perfectly_plastic(
    strain: &StrainVoigt,
    mat: &IsotropicMaterial,
) -> (StressVoigt, bool) {
    let c = isotropic_stiffness(mat);
    let linear_stress = hooke_stress(strain, &c);
    let vm = von_mises_strain(strain);

    if vm <= mat.yield_strain {
        (linear_stress, false)
    } else {
        // Scale back to yield surface
        let scale = mat.yield_strain / vm;
        let mut capped = [0.0; 6];
        let mean_stress = (linear_stress[0] + linear_stress[1] + linear_stress[2]) / 3.0;
        {
            let mut __iter = (0..3).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let dev = linear_stress[i] - mean_stress;
                        capped[i] = mean_stress + dev * scale;
                    }
                    None => break,
                }
            }
        }
        {
            let mut __iter = (3..6).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        capped[i] = linear_stress[i] * scale;
                    }
                    None => break,
                }
            }
        }
        (capped, true)
    }
}

/// Linear hardening response: beyond yield, reduced stiffness (hardening modulus H).
pub fn linear_hardening(
    strain: &StrainVoigt,
    mat: &IsotropicMaterial,
    hardening_ratio: f64,
) -> (StressVoigt, bool) {
    let c = isotropic_stiffness(mat);
    let linear_stress = hooke_stress(strain, &c);
    let vm = von_mises_strain(strain);

    if vm <= mat.yield_strain {
        (linear_stress, false)
    } else {
        // Beyond yield: σ = σ_yield + H*(ε - ε_yield)
        let excess = vm - mat.yield_strain;
        let effective_vm = mat.yield_strain + hardening_ratio * excess;
        let scale = effective_vm / vm;
        let mean_stress = (linear_stress[0] + linear_stress[1] + linear_stress[2]) / 3.0;
        let mut result = [0.0; 6];
        {
            let mut __iter = (0..3).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let dev = linear_stress[i] - mean_stress;
                        result[i] = mean_stress + dev * scale;
                    }
                    None => break,
                }
            }
        }
        {
            let mut __iter = (3..6).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        result[i] = linear_stress[i] * scale;
                    }
                    None => break,
                }
            }
        }
        (result, true)
    }
}

// ── H¹ obstruction: departure from Hooke's law ──

/// H¹ for a single point: |σ_actual - σ_hooke| / |σ_hooke|
/// (relative departure from linearity).
pub fn h1_point(strain: &StrainVoigt, actual_stress: &StressVoigt, c: &StiffnessMatrix) -> f64 {
    let linear = hooke_stress(strain, c);
    let mut num = 0.0;
    let mut den = 0.0;
    {
        let mut __iter = (0..6).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let diff = actual_stress[i] - linear[i];
                    num += diff * diff;
                    den += linear[i] * linear[i];
                }
                None => break,
            }
        }
    }
    if den < 1e-30 {
        return 0.0;
    }
    (num / den).sqrt()
}

/// H¹ over a collection of material points: max departure.
pub fn h1_field(
    points: &[MaterialPoint],
    response: &dyn Fn(&StrainVoigt, &IsotropicMaterial) -> (StressVoigt, bool),
    mat: &IsotropicMaterial,
) -> f64 {
    let c = isotropic_stiffness(mat);
    let mut max_h1 = 0.0_f64;
    {
        let mut __iter = (points).into_iter();
        loop {
            match __iter.next() {
                Some(pt) => {
                    let (actual, _) = response(&pt.strain, mat);
                    let h = h1_point(&pt.strain, &actual, &c);
                    max_h1 = max_h1.max(h);
                }
                None => break,
            }
        }
    }
    max_h1
}

// ── Standard strain configurations ──

/// Uniaxial tension: ε_11 = ε, all others zero.
pub fn uniaxial_tension(epsilon: f64) -> StrainVoigt {
    [epsilon, 0.0, 0.0, 0.0, 0.0, 0.0]
}

/// Pure shear: ε_12 = γ/2 (engineering shear strain γ).
pub fn pure_shear(gamma: f64) -> StrainVoigt {
    [0.0, 0.0, 0.0, 0.0, 0.0, gamma / 2.0]
}

/// Hydrostatic compression: ε_11 = ε_22 = ε_33 = ε.
pub fn hydrostatic(epsilon: f64) -> StrainVoigt {
    [epsilon, epsilon, epsilon, 0.0, 0.0, 0.0]
}

/// Biaxial tension: ε_11 = ε_22 = ε.
pub fn biaxial_tension(epsilon: f64) -> StrainVoigt {
    [epsilon, epsilon, 0.0, 0.0, 0.0, 0.0]
}

/// Generate a sweep of uniaxial strains from 0 to max_strain.
pub fn uniaxial_sweep(n: usize, max_strain: f64) -> Vec<MaterialPoint> {
    (0..n)
        .map(|i| {
            let eps = max_strain * (i + 1) as f64 / n as f64;
            MaterialPoint {
                strain: uniaxial_tension(eps),
                label: i,
            }
        })
        .collect()
}

// ── Standard materials ──

/// Structural steel (E ≈ 200 GPa, ν ≈ 0.3, yield ≈ 0.1%).
pub fn steel() -> IsotropicMaterial {
    IsotropicMaterial {
        young: 200e9,
        poisson: 0.3,
        yield_strain: 0.001,
    }
}

/// Aluminum (E ≈ 70 GPa, ν ≈ 0.33, yield ≈ 0.2%).
pub fn aluminum() -> IsotropicMaterial {
    IsotropicMaterial {
        young: 70e9,
        poisson: 0.33,
        yield_strain: 0.002,
    }
}

/// Rubber (E ≈ 0.01 GPa, ν ≈ 0.499, yield ≈ 50%).
pub fn rubber() -> IsotropicMaterial {
    IsotropicMaterial {
        young: 0.01e9,
        poisson: 0.499,
        yield_strain: 0.5,
    }
}

/// Perfectly rigid (infinite yield — always elastic).
pub fn rigid_elastic() -> IsotropicMaterial {
    IsotropicMaterial {
        young: 200e9,
        poisson: 0.3,
        yield_strain: f64::INFINITY,
    }
}

// ── Full evaluation ──

/// Evaluate the stress-strain presheaf morphism over a set of material points.
pub fn evaluate_elasticity(
    points: &[MaterialPoint],
    mat: &IsotropicMaterial,
    response: &dyn Fn(&StrainVoigt, &IsotropicMaterial) -> (StressVoigt, bool),
) -> ElasticityVerdict {
    let c = isotropic_stiffness(mat);
    let mut max_departure = 0.0_f64;
    let mut n_yielded = 0usize;
    let mut vm_max = 0.0_f64;

    {
        let mut __iter = (points).into_iter();
        loop {
            match __iter.next() {
                Some(pt) => {
                    let (actual, yielded) = response(&pt.strain, mat);
                    let h = h1_point(&pt.strain, &actual, &c);
                    max_departure = max_departure.max(h);
                    if yielded {
                        n_yielded += 1;
                    }
                    let vm = von_mises_strain(&pt.strain);
                    vm_max = vm_max.max(vm);
                }
                None => break,
            }
        }
    }

    let n = points.len();
    let n_elastic = n - n_yielded;

    ElasticityVerdict {
        h1_obstruction: max_departure,
        max_departure,
        n_points: n,
        n_yielded,
        fraction_elastic: if n > 0 {
            n_elastic as f64 / n as f64
        } else {
            1.0
        },
        von_mises_max: vm_max,
        is_elastic: n_yielded == 0,
    }
}

// ═══════════════════════════════════════════════════════════════════
// Tests (20)
// ═══════════════════════════════════════════════════════════════════
#[cfg(test)]
mod tests {
    use super::*;

    const TOL: f64 = 1e-10;

    fn mat() -> IsotropicMaterial {
        steel()
    }

    // --- 1. Hooke's law: zero strain → zero stress ---
    #[test]
    fn test_zero_strain_zero_stress() {
        let c = isotropic_stiffness(&mat());
        let sigma = hooke_stress(&[0.0; 6], &c);
        {
            let mut __iter = (0..6).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        assert!(sigma[i].abs() < TOL, "σ[{i}] = {} should be 0", sigma[i]);
                    }
                    None => break,
                }
            }
        }
    }

    // --- 2. Uniaxial tension: σ_11 = E * ε_11 (for ν=0) ---
    #[test]
    fn test_uniaxial_no_poisson() {
        let m = IsotropicMaterial {
            young: 100.0,
            poisson: 0.0,
            yield_strain: 1.0,
        };
        let c = isotropic_stiffness(&m);
        let eps = uniaxial_tension(0.01);
        let sigma = hooke_stress(&eps, &c);
        assert!(
            (sigma[0] - 1.0).abs() < TOL,
            "σ_11 = {} expected 1.0",
            sigma[0]
        );
        assert!(sigma[1].abs() < TOL, "σ_22 should be 0 for ν=0");
        assert!(sigma[2].abs() < TOL, "σ_33 should be 0 for ν=0");
    }

    // --- 3. Stiffness-compliance inverse: S * C ≈ I ---
    #[test]
    fn test_stiffness_compliance_inverse() {
        let m = mat();
        let c = isotropic_stiffness(&m);
        let s = isotropic_compliance(&m);
        // SC should be identity
        {
            let mut __iter = (0..6).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..6).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    let mut val = 0.0;
                                    {
                                        let mut __iter = (0..6).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some(k) => {
                                                    val += s[i][k] * c[k][j];
                                                }
                                                None => break,
                                            }
                                        }
                                    }
                                    let expected = if i == j { 1.0 } else { 0.0 };
                                    assert!(
                                        (val - expected).abs() < 1e-6,
                                        "SC[{i}][{j}] = {val}, expected {expected}"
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

    // --- 4. Round-trip: ε → σ → ε ---
    #[test]
    fn test_round_trip() {
        let m = mat();
        let c = isotropic_stiffness(&m);
        let s = isotropic_compliance(&m);
        let eps = [0.001, -0.0003, -0.0003, 0.0002, 0.0, 0.0001];
        let sigma = hooke_stress(&eps, &c);
        let eps_back = hooke_strain(&sigma, &s);
        {
            let mut __iter = (0..6).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        assert!(
                            (eps[i] - eps_back[i]).abs() < 1e-8,
                            "Round-trip ε[{i}]: {} vs {}",
                            eps[i],
                            eps_back[i]
                        );
                    }
                    None => break,
                }
            }
        }
    }

    // --- 5. Symmetry: C_ij = C_ji ---
    #[test]
    fn test_stiffness_symmetry() {
        let c = isotropic_stiffness(&mat());
        {
            let mut __iter = (0..6).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..6).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    assert!(
                                        (c[i][j] - c[j][i]).abs() < TOL,
                                        "C[{i}][{j}] ≠ C[{j}][{i}]"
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

    // --- 6. Elastic regime: H¹ = 0 ---
    #[test]
    fn test_elastic_h1_zero() {
        let m = mat();
        let eps = uniaxial_tension(m.yield_strain * 0.5);
        let (stress, yielded) = elastic_perfectly_plastic(&eps, &m);
        assert!(!yielded);
        let c = isotropic_stiffness(&m);
        let h = h1_point(&eps, &stress, &c);
        assert!(h < TOL, "H¹ = {h} should be 0 in elastic regime");
    }

    // --- 7. Plastic regime: H¹ > 0 ---
    #[test]
    fn test_plastic_h1_positive() {
        let m = mat();
        let eps = uniaxial_tension(m.yield_strain * 3.0);
        let (stress, yielded) = elastic_perfectly_plastic(&eps, &m);
        assert!(yielded);
        let c = isotropic_stiffness(&m);
        let h = h1_point(&eps, &stress, &c);
        assert!(h > 0.0, "H¹ = {h} should be > 0 in plastic regime");
    }

    // --- 8. Von Mises zero for zero strain ---
    #[test]
    fn test_von_mises_zero() {
        let vm = von_mises_strain(&[0.0; 6]);
        assert!(vm < TOL, "VM should be 0 for zero strain, got {vm}");
    }

    // --- 9. Von Mises for uniaxial constraints: ε_eq = 2/3 ε ---
    #[test]
    fn test_von_mises_uniaxial() {
        let eps = uniaxial_tension(0.01);
        let vm = von_mises_strain(&eps);
        assert!(
            (vm - 0.01 * 2.0 / 3.0).abs() < 1e-6,
            "VM uniaxial restricted = {vm}, expected {}",
            0.01 * 2.0 / 3.0
        );
    }

    // --- 10. Hydrostatic strain: von Mises = 0 ---
    #[test]
    fn test_hydrostatic_von_mises_zero() {
        let eps = hydrostatic(0.01);
        let vm = von_mises_strain(&eps);
        assert!(vm < TOL, "Hydrostatic VM should be 0, got {vm}");
    }

    // --- 11. Yield boundary: exactly at yield ---
    #[test]
    fn test_at_yield_still_elastic() {
        let m = mat();
        let eps = uniaxial_tension(m.yield_strain);
        let (_, yielded) = elastic_perfectly_plastic(&eps, &m);
        assert!(!yielded, "At yield boundary should still be elastic (≤)");
    }

    // --- 12. Above yield: plastic ---
    #[test]
    fn test_above_yield_plastic() {
        let m = mat();
        // VM restricted is 2/3 * epsilon. We need 2/3 * epsilon > yield_strain
        let eps = uniaxial_tension(m.yield_strain * 1.6);
        let (_, yielded) = elastic_perfectly_plastic(&eps, &m);
        assert!(yielded, "Strain equivalent > yield should be plastic");
    }

    // --- 13. Linear hardening: intermediate between elastic and perfectly plastic ---
    #[test]
    fn test_linear_hardening() {
        let m = mat();
        let eps = uniaxial_tension(m.yield_strain * 3.0);
        let (s_pp, _) = elastic_perfectly_plastic(&eps, &m);
        let (s_lh, _) = linear_hardening(&eps, &m, 0.5);
        let c = isotropic_stiffness(&m);
        let s_hooke = hooke_stress(&eps, &c);
        // Hardening stress should be between perfect plastic and Hooke
        let vm_pp = von_mises_stress(&s_pp);
        let vm_lh = von_mises_stress(&s_lh);
        let vm_h = von_mises_stress(&s_hooke);
        assert!(
            vm_lh > vm_pp && vm_lh < vm_h,
            "Hardening VM {vm_lh} should be between PP {vm_pp} and Hooke {vm_h}"
        );
    }

    // --- 14. More strain beyond yield = more H¹ ---
    #[test]
    fn test_h1_monotone_past_yield() {
        let m = mat();
        let c = isotropic_stiffness(&m);
        let eps1 = uniaxial_tension(m.yield_strain * 2.0);
        let eps2 = uniaxial_tension(m.yield_strain * 5.0);
        let (s1, _) = elastic_perfectly_plastic(&eps1, &m);
        let (s2, _) = elastic_perfectly_plastic(&eps2, &m);
        let h1 = h1_point(&eps1, &s1, &c);
        let h2 = h1_point(&eps2, &s2, &c);
        assert!(h2 > h1, "H¹(5ε_y) = {h2} should exceed H¹(2ε_y) = {h1}");
    }

    // --- 15. H¹ ≥ 0 always ---
    #[test]
    fn test_h1_nonnegative() {
        let m = mat();
        let c = isotropic_stiffness(&m);
        let strains = [
            uniaxial_tension(0.0),
            uniaxial_tension(0.0005),
            uniaxial_tension(0.005),
            pure_shear(0.01),
            hydrostatic(0.001),
            biaxial_tension(0.002),
        ];
        {
            let mut __iter = (strains.iter().enumerate()).into_iter();
            loop {
                match __iter.next() {
                    Some((i, eps)) => {
                        let (stress, _) = elastic_perfectly_plastic(eps, &m);
                        let h = h1_point(eps, &stress, &c);
                        assert!(h >= -TOL, "Config {i}: H¹ = {h} violates H¹ ≥ 0");
                    }
                    None => break,
                }
            }
        }
    }

    // --- 16. Rigid elastic: never yields ---
    #[test]
    fn test_rigid_never_yields() {
        let m = rigid_elastic();
        let eps = uniaxial_tension(100.0); // absurdly large
        let (_, yielded) = elastic_perfectly_plastic(&eps, &m);
        assert!(!yielded, "Rigid material should never yield");
    }

    // --- 17. Field evaluation: mixed elastic/plastic ---
    #[test]
    fn test_field_mixed() {
        let m = mat();
        let points = uniaxial_sweep(20, m.yield_strain * 3.0);
        let verdict = evaluate_elasticity(&points, &m, &elastic_perfectly_plastic);
        assert!(verdict.n_yielded > 0, "Some points should yield");
        assert!(verdict.n_yielded < verdict.n_points, "Not all should yield");
        assert!(!verdict.is_elastic);
        assert!(verdict.h1_obstruction > 0.0);
    }

    // --- 18. Field evaluation: all elastic ---
    #[test]
    fn test_field_all_elastic() {
        let m = mat();
        let points = uniaxial_sweep(10, m.yield_strain * 0.5);
        let verdict = evaluate_elasticity(&points, &m, &elastic_perfectly_plastic);
        assert!(verdict.is_elastic);
        assert_eq!(verdict.n_yielded, 0);
        assert!(verdict.h1_obstruction < TOL);
    }

    // --- 19. Pure shear stress ---
    #[test]
    fn test_pure_shear_stress() {
        let m = IsotropicMaterial {
            young: 100.0,
            poisson: 0.0,
            yield_strain: 1.0,
        };
        let c = isotropic_stiffness(&m);
        let eps = pure_shear(0.02); // ε_12 = 0.01
        let sigma = hooke_stress(&eps, &c);
        // For ν=0: G = E/2, σ_12 = 2G*ε_12 = E*ε_12 = 100*0.01 = 1.0
        assert!(
            (sigma[5] - 1.0).abs() < 1e-6,
            "σ_12 = {}, expected 1.0",
            sigma[5]
        );
        // Normal components should be zero
        assert!(sigma[0].abs() < TOL);
    }

    // --- 20. Different materials, same strain: stiffer = more stress ---
    #[test]
    fn test_stiffer_more_stress() {
        let s = steel();
        let a = aluminum();
        let c_s = isotropic_stiffness(&s);
        let c_a = isotropic_stiffness(&a);
        let eps = uniaxial_tension(0.0001); // well within elastic for both
        let sig_s = hooke_stress(&eps, &c_s);
        let sig_a = hooke_stress(&eps, &c_a);
        assert!(
            sig_s[0].abs() > sig_a[0].abs(),
            "Steel σ = {} should exceed aluminum σ = {}",
            sig_s[0],
            sig_a[0]
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l055__elasticity.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__elasticity.rs bytes=21809 sha256=f55ebfefc965c971027d5f3ebd35db91db01786cca542558ccc07349ff491bf0

pub const DIM: usize = 3;

pub type StrainVoigt = [f64; 6];

pub type StressVoigt = [f64; 6];

pub type StiffnessMatrix = [[f64; 6]; 6];

#[derive(Clone, Debug)]
pub struct MaterialPoint {
    pub strain: StrainVoigt,
    pub label: usize,
}

#[derive(Clone, Debug, Copy)]
pub struct IsotropicMaterial {
    pub young: f64,
    pub poisson: f64,
    pub yield_strain: f64,
}

pub type ResponseFn = Box<dyn Fn(&StrainVoigt, &IsotropicMaterial) -> (StressVoigt, bool)>;

#[derive(Clone, Debug)]
pub struct ElasticityVerdict {
    pub h1_obstruction: f64,
    pub max_departure: f64,
    pub n_points: usize,
    pub n_yielded: usize,
    pub fraction_elastic: f64,
    pub von_mises_max: f64,
    pub is_elastic: bool,
}

pub fn isotropic_stiffness(mat: &IsotropicMaterial) -> StiffnessMatrix {
    let e = mat.young;
    let nu = mat.poisson;
    let factor = e / ((1.0 + nu) * (1.0 - 2.0 * nu));
    let mut c = [[0.0; 6]; 6];

    c[0][0] = factor * (1.0 - nu);
    c[1][1] = factor * (1.0 - nu);
    c[2][2] = factor * (1.0 - nu);

    c[0][1] = factor * nu;
    c[0][2] = factor * nu;
    c[1][0] = factor * nu;
    c[1][2] = factor * nu;
    c[2][0] = factor * nu;
    c[2][1] = factor * nu;

    c[3][3] = factor * (1.0 - 2.0 * nu);
    c[4][4] = factor * (1.0 - 2.0 * nu);
    c[5][5] = factor * (1.0 - 2.0 * nu);

    c
}

pub fn isotropic_compliance(mat: &IsotropicMaterial) -> StiffnessMatrix {
    let e = mat.young;
    let nu = mat.poisson;
    let mut s = [[0.0; 6]; 6];

    s[0][0] = 1.0 / e;
    s[1][1] = 1.0 / e;
    s[2][2] = 1.0 / e;

    s[0][1] = -nu / e;
    s[0][2] = -nu / e;
    s[1][0] = -nu / e;
    s[1][2] = -nu / e;
    s[2][0] = -nu / e;
    s[2][1] = -nu / e;

    s[3][3] = (1.0 + nu) / e;
    s[4][4] = (1.0 + nu) / e;
    s[5][5] = (1.0 + nu) / e;

    s
}

pub fn hooke_stress(strain: &StrainVoigt, c: &StiffnessMatrix) -> StressVoigt {
    let mut sigma = [0.0; 6];
    {
        let mut __iter = (0..6).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..6).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                sigma[i] += c[i][j] * strain[j];
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    sigma
}

pub fn hooke_strain(stress: &StressVoigt, s: &StiffnessMatrix) -> StrainVoigt {
    let mut eps = [0.0; 6];
    {
        let mut __iter = (0..6).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..6).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                eps[i] += s[i][j] * stress[j];
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    eps
}

pub fn von_mises_strain(strain: &StrainVoigt) -> f64 {
    let em = (strain[0] + strain[1] + strain[2]) / 3.0;
    let d0 = strain[0] - em;
    let d1 = strain[1] - em;
    let d2 = strain[2] - em;
    let dev_sq = d0 * d0
        + d1 * d1
        + d2 * d2
        + 2.0 * (strain[3] * strain[3] + strain[4] * strain[4] + strain[5] * strain[5]);
    (2.0 / 3.0 * dev_sq).sqrt()
}

pub fn von_mises_stress(stress: &StressVoigt) -> f64 {
    let s1 = stress[0];
    let s2 = stress[1];
    let s3 = stress[2];
    let s4 = stress[3]; // σ_23
    let s5 = stress[4]; // σ_13
    let s6 = stress[5]; // σ_12
    let vm_sq = 0.5 * ((s1 - s2).powi(2) + (s2 - s3).powi(2) + (s3 - s1).powi(2))
        + 3.0 * (s4 * s4 + s5 * s5 + s6 * s6);
    vm_sq.sqrt()
}

pub fn elastic_perfectly_plastic(
    strain: &StrainVoigt,
    mat: &IsotropicMaterial,
) -> (StressVoigt, bool) {
    let c = isotropic_stiffness(mat);
    let linear_stress = hooke_stress(strain, &c);
    let vm = von_mises_strain(strain);

    if vm <= mat.yield_strain {
        (linear_stress, false)
    } else {
        let scale = mat.yield_strain / vm;
        let mut capped = [0.0; 6];
        let mean_stress = (linear_stress[0] + linear_stress[1] + linear_stress[2]) / 3.0;
        {
            let mut __iter = (0..3).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let dev = linear_stress[i] - mean_stress;
                        capped[i] = mean_stress + dev * scale;
                    }
                    None => break,
                }
            }
        }
        {
            let mut __iter = (3..6).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        capped[i] = linear_stress[i] * scale;
                    }
                    None => break,
                }
            }
        }
        (capped, true)
    }
}

pub fn linear_hardening(
    strain: &StrainVoigt,
    mat: &IsotropicMaterial,
    hardening_ratio: f64,
) -> (StressVoigt, bool) {
    let c = isotropic_stiffness(mat);
    let linear_stress = hooke_stress(strain, &c);
    let vm = von_mises_strain(strain);

    if vm <= mat.yield_strain {
        (linear_stress, false)
    } else {
        let excess = vm - mat.yield_strain;
        let effective_vm = mat.yield_strain + hardening_ratio * excess;
        let scale = effective_vm / vm;
        let mean_stress = (linear_stress[0] + linear_stress[1] + linear_stress[2]) / 3.0;
        let mut result = [0.0; 6];
        {
            let mut __iter = (0..3).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let dev = linear_stress[i] - mean_stress;
                        result[i] = mean_stress + dev * scale;
                    }
                    None => break,
                }
            }
        }
        {
            let mut __iter = (3..6).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        result[i] = linear_stress[i] * scale;
                    }
                    None => break,
                }
            }
        }
        (result, true)
    }
}

pub fn h1_point(strain: &StrainVoigt, actual_stress: &StressVoigt, c: &StiffnessMatrix) -> f64 {
    let linear = hooke_stress(strain, c);
    let mut num = 0.0;
    let mut den = 0.0;
    {
        let mut __iter = (0..6).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let diff = actual_stress[i] - linear[i];
                    num += diff * diff;
                    den += linear[i] * linear[i];
                }
                None => break,
            }
        }
    }
    if den < 1e-30 {
        return 0.0;
    }
    (num / den).sqrt()
}

pub fn h1_field(
    points: &[MaterialPoint],
    response: &dyn Fn(&StrainVoigt, &IsotropicMaterial) -> (StressVoigt, bool),
    mat: &IsotropicMaterial,
) -> f64 {
    let c = isotropic_stiffness(mat);
    let mut max_h1 = 0.0_f64;
    {
        let mut __iter = (points).into_iter();
        loop {
            match __iter.next() {
                Some(pt) => {
                    let (actual, _) = response(&pt.strain, mat);
                    let h = h1_point(&pt.strain, &actual, &c);
                    max_h1 = max_h1.max(h);
                }
                None => break,
            }
        }
    }
    max_h1
}

pub fn uniaxial_tension(epsilon: f64) -> StrainVoigt {
    [epsilon, 0.0, 0.0, 0.0, 0.0, 0.0]
}

pub fn pure_shear(gamma: f64) -> StrainVoigt {
    [0.0, 0.0, 0.0, 0.0, 0.0, gamma / 2.0]
}

pub fn hydrostatic(epsilon: f64) -> StrainVoigt {
    [epsilon, epsilon, epsilon, 0.0, 0.0, 0.0]
}

pub fn biaxial_tension(epsilon: f64) -> StrainVoigt {
    [epsilon, epsilon, 0.0, 0.0, 0.0, 0.0]
}

pub fn uniaxial_sweep(n: usize, max_strain: f64) -> Vec<MaterialPoint> {
    (0..n)
        .map(|i| {
            let eps = max_strain * (i + 1) as f64 / n as f64;
            MaterialPoint {
                strain: uniaxial_tension(eps),
                label: i,
            }
        })
        .collect()
}

pub fn steel() -> IsotropicMaterial {
    IsotropicMaterial {
        young: 200e9,
        poisson: 0.3,
        yield_strain: 0.001,
    }
}

pub fn aluminum() -> IsotropicMaterial {
    IsotropicMaterial {
        young: 70e9,
        poisson: 0.33,
        yield_strain: 0.002,
    }
}

pub fn rubber() -> IsotropicMaterial {
    IsotropicMaterial {
        young: 0.01e9,
        poisson: 0.499,
        yield_strain: 0.5,
    }
}

pub fn rigid_elastic() -> IsotropicMaterial {
    IsotropicMaterial {
        young: 200e9,
        poisson: 0.3,
        yield_strain: f64::INFINITY,
    }
}

pub fn evaluate_elasticity(
    points: &[MaterialPoint],
    mat: &IsotropicMaterial,
    response: &dyn Fn(&StrainVoigt, &IsotropicMaterial) -> (StressVoigt, bool),
) -> ElasticityVerdict {
    let c = isotropic_stiffness(mat);
    let mut max_departure = 0.0_f64;
    let mut n_yielded = 0usize;
    let mut vm_max = 0.0_f64;

    {
        let mut __iter = (points).into_iter();
        loop {
            match __iter.next() {
                Some(pt) => {
                    let (actual, yielded) = response(&pt.strain, mat);
                    let h = h1_point(&pt.strain, &actual, &c);
                    max_departure = max_departure.max(h);
                    if yielded {
                        n_yielded += 1;
                    }
                    let vm = von_mises_strain(&pt.strain);
                    vm_max = vm_max.max(vm);
                }
                None => break,
            }
        }
    }

    let n = points.len();
    let n_elastic = n - n_yielded;

    ElasticityVerdict {
        h1_obstruction: max_departure,
        max_departure,
        n_points: n,
        n_yielded,
        fraction_elastic: if n > 0 {
            n_elastic as f64 / n as f64
        } else {
            1.0
        },
        von_mises_max: vm_max,
        is_elastic: n_yielded == 0,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const TOL: f64 = 1e-10;

    fn mat() -> IsotropicMaterial {
        steel()
    }

    #[test]
    fn test_zero_strain_zero_stress() {
        let c = isotropic_stiffness(&mat());
        let sigma = hooke_stress(&[0.0; 6], &c);
        {
            let mut __iter = (0..6).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        assert!(sigma[i].abs() < TOL, "σ[{i}] = {} should be 0", sigma[i]);
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_uniaxial_no_poisson() {
        let m = IsotropicMaterial {
            young: 100.0,
            poisson: 0.0,
            yield_strain: 1.0,
        };
        let c = isotropic_stiffness(&m);
        let eps = uniaxial_tension(0.01);
        let sigma = hooke_stress(&eps, &c);
        assert!(
            (sigma[0] - 1.0).abs() < TOL,
            "σ_11 = {} expected 1.0",
            sigma[0]
        );
        assert!(sigma[1].abs() < TOL, "σ_22 should be 0 for ν=0");
        assert!(sigma[2].abs() < TOL, "σ_33 should be 0 for ν=0");
    }

    #[test]
    fn test_stiffness_compliance_inverse() {
        let m = mat();
        let c = isotropic_stiffness(&m);
        let s = isotropic_compliance(&m);
        {
            let mut __iter = (0..6).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..6).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    let mut val = 0.0;
                                    {
                                        let mut __iter = (0..6).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some(k) => {
                                                    val += s[i][k] * c[k][j];
                                                }
                                                None => break,
                                            }
                                        }
                                    }
                                    let expected = if i == j { 1.0 } else { 0.0 };
                                    assert!(
                                        (val - expected).abs() < 1e-6,
                                        "SC[{i}][{j}] = {val}, expected {expected}"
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
    fn test_round_trip() {
        let m = mat();
        let c = isotropic_stiffness(&m);
        let s = isotropic_compliance(&m);
        let eps = [0.001, -0.0003, -0.0003, 0.0002, 0.0, 0.0001];
        let sigma = hooke_stress(&eps, &c);
        let eps_back = hooke_strain(&sigma, &s);
        {
            let mut __iter = (0..6).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        assert!(
                            (eps[i] - eps_back[i]).abs() < 1e-8,
                            "Round-trip ε[{i}]: {} vs {}",
                            eps[i],
                            eps_back[i]
                        );
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_stiffness_symmetry() {
        let c = isotropic_stiffness(&mat());
        {
            let mut __iter = (0..6).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..6).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    assert!(
                                        (c[i][j] - c[j][i]).abs() < TOL,
                                        "C[{i}][{j}] ≠ C[{j}][{i}]"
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
    fn test_elastic_h1_zero() {
        let m = mat();
        let eps = uniaxial_tension(m.yield_strain * 0.5);
        let (stress, yielded) = elastic_perfectly_plastic(&eps, &m);
        assert!(!yielded);
        let c = isotropic_stiffness(&m);
        let h = h1_point(&eps, &stress, &c);
        assert!(h < TOL, "H¹ = {h} should be 0 in elastic regime");
    }

    #[test]
    fn test_plastic_h1_positive() {
        let m = mat();
        let eps = uniaxial_tension(m.yield_strain * 3.0);
        let (stress, yielded) = elastic_perfectly_plastic(&eps, &m);
        assert!(yielded);
        let c = isotropic_stiffness(&m);
        let h = h1_point(&eps, &stress, &c);
        assert!(h > 0.0, "H¹ = {h} should be > 0 in plastic regime");
    }

    #[test]
    fn test_von_mises_zero() {
        let vm = von_mises_strain(&[0.0; 6]);
        assert!(vm < TOL, "VM should be 0 for zero strain, got {vm}");
    }

    #[test]
    fn test_von_mises_uniaxial() {
        let eps = uniaxial_tension(0.01);
        let vm = von_mises_strain(&eps);
        assert!(
            (vm - 0.01 * 2.0 / 3.0).abs() < 1e-6,
            "VM uniaxial restricted = {vm}, expected {}",
            0.01 * 2.0 / 3.0
        );
    }

    #[test]
    fn test_hydrostatic_von_mises_zero() {
        let eps = hydrostatic(0.01);
        let vm = von_mises_strain(&eps);
        assert!(vm < TOL, "Hydrostatic VM should be 0, got {vm}");
    }

    #[test]
    fn test_at_yield_still_elastic() {
        let m = mat();
        let eps = uniaxial_tension(m.yield_strain);
        let (_, yielded) = elastic_perfectly_plastic(&eps, &m);
        assert!(!yielded, "At yield boundary should still be elastic (≤)");
    }

    #[test]
    fn test_above_yield_plastic() {
        let m = mat();
        let eps = uniaxial_tension(m.yield_strain * 1.6);
        let (_, yielded) = elastic_perfectly_plastic(&eps, &m);
        assert!(yielded, "Strain equivalent > yield should be plastic");
    }

    #[test]
    fn test_linear_hardening() {
        let m = mat();
        let eps = uniaxial_tension(m.yield_strain * 3.0);
        let (s_pp, _) = elastic_perfectly_plastic(&eps, &m);
        let (s_lh, _) = linear_hardening(&eps, &m, 0.5);
        let c = isotropic_stiffness(&m);
        let s_hooke = hooke_stress(&eps, &c);
        let vm_pp = von_mises_stress(&s_pp);
        let vm_lh = von_mises_stress(&s_lh);
        let vm_h = von_mises_stress(&s_hooke);
        assert!(
            vm_lh > vm_pp && vm_lh < vm_h,
            "Hardening VM {vm_lh} should be between PP {vm_pp} and Hooke {vm_h}"
        );
    }

    #[test]
    fn test_h1_monotone_past_yield() {
        let m = mat();
        let c = isotropic_stiffness(&m);
        let eps1 = uniaxial_tension(m.yield_strain * 2.0);
        let eps2 = uniaxial_tension(m.yield_strain * 5.0);
        let (s1, _) = elastic_perfectly_plastic(&eps1, &m);
        let (s2, _) = elastic_perfectly_plastic(&eps2, &m);
        let h1 = h1_point(&eps1, &s1, &c);
        let h2 = h1_point(&eps2, &s2, &c);
        assert!(h2 > h1, "H¹(5ε_y) = {h2} should exceed H¹(2ε_y) = {h1}");
    }

    #[test]
    fn test_h1_nonnegative() {
        let m = mat();
        let c = isotropic_stiffness(&m);
        let strains = [
            uniaxial_tension(0.0),
            uniaxial_tension(0.0005),
            uniaxial_tension(0.005),
            pure_shear(0.01),
            hydrostatic(0.001),
            biaxial_tension(0.002),
        ];
        {
            let mut __iter = (strains.iter().enumerate()).into_iter();
            loop {
                match __iter.next() {
                    Some((i, eps)) => {
                        let (stress, _) = elastic_perfectly_plastic(eps, &m);
                        let h = h1_point(eps, &stress, &c);
                        assert!(h >= -TOL, "Config {i}: H¹ = {h} violates H¹ ≥ 0");
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_rigid_never_yields() {
        let m = rigid_elastic();
        let eps = uniaxial_tension(100.0); // absurdly large
        let (_, yielded) = elastic_perfectly_plastic(&eps, &m);
        assert!(!yielded, "Rigid material should never yield");
    }

    #[test]
    fn test_field_mixed() {
        let m = mat();
        let points = uniaxial_sweep(20, m.yield_strain * 3.0);
        let verdict = evaluate_elasticity(&points, &m, &elastic_perfectly_plastic);
        assert!(verdict.n_yielded > 0, "Some points should yield");
        assert!(verdict.n_yielded < verdict.n_points, "Not all should yield");
        assert!(!verdict.is_elastic);
        assert!(verdict.h1_obstruction > 0.0);
    }

    #[test]
    fn test_field_all_elastic() {
        let m = mat();
        let points = uniaxial_sweep(10, m.yield_strain * 0.5);
        let verdict = evaluate_elasticity(&points, &m, &elastic_perfectly_plastic);
        assert!(verdict.is_elastic);
        assert_eq!(verdict.n_yielded, 0);
        assert!(verdict.h1_obstruction < TOL);
    }

    #[test]
    fn test_pure_shear_stress() {
        let m = IsotropicMaterial {
            young: 100.0,
            poisson: 0.0,
            yield_strain: 1.0,
        };
        let c = isotropic_stiffness(&m);
        let eps = pure_shear(0.02); // ε_12 = 0.01
        let sigma = hooke_stress(&eps, &c);
        assert!(
            (sigma[5] - 1.0).abs() < 1e-6,
            "σ_12 = {}, expected 1.0",
            sigma[5]
        );
        assert!(sigma[0].abs() < TOL);
    }

    #[test]
    fn test_stiffer_more_stress() {
        let s = steel();
        let a = aluminum();
        let c_s = isotropic_stiffness(&s);
        let c_a = isotropic_stiffness(&a);
        let eps = uniaxial_tension(0.0001); // well within elastic for both
        let sig_s = hooke_stress(&eps, &c_s);
        let sig_a = hooke_stress(&eps, &c_a);
        assert!(
            sig_s[0].abs() > sig_a[0].abs(),
            "Steel σ = {} should exceed aluminum σ = {}",
            sig_s[0],
            sig_a[0]
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__elasticity.rs
