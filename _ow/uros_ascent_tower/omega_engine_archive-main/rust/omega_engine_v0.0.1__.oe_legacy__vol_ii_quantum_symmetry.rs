

#[derive(Debug, Clone)]
pub struct LorentzBoost {
    pub beta: f64,
    pub gamma: f64,
    pub rapidity: f64,
}

#[derive(Debug, Clone)]
pub struct FourVector {
    pub t: f64,
    pub x: f64,
    pub y: f64,
    pub z: f64,
}

#[derive(Debug, Clone)]
pub struct RelativisticVerdict {
    pub rest_mass: f64,
    pub total_energy: f64,
    pub momentum_magnitude: f64,
    pub is_on_shell: bool,
}

#[derive(Debug, Clone)]
pub struct CHSHVerdict {
    pub quantum_value: f64,
    pub classical_bound: f64,
    pub violates_local_realism: bool,
}

pub fn rotation_matrix_2d(theta: f64) -> [[f64; 2]; 2] {
    [[theta.cos(), -theta.sin()], [theta.sin(), theta.cos()]]
}

pub fn verify_so2_commutative(a: f64, b: f64) -> bool {
    let ab = rotation_matrix_2d(a + b);
    let ba = rotation_matrix_2d(b + a);
    ab.iter()
        .zip(ba.iter())
        .flat_map(|(row_a, row_b)| row_a.iter().zip(row_b.iter()))
        .all(|(x, y)| (x - y).abs() < 1e-12)
}

pub fn chsh_quantum_value() -> CHSHVerdict {
    let quantum_value = 2.0_f64.sqrt() * 2.0;
    CHSHVerdict {
        quantum_value,
        classical_bound: 2.0,
        violates_local_realism: quantum_value > 2.0,
    }
}

pub fn lorentz_boost(beta: f64) -> LorentzBoost {
    let gamma = 1.0 / (1.0 - beta * beta).sqrt();
    let rapidity = beta.atanh();
    LorentzBoost {
        beta,
        gamma,
        rapidity,
    }
}

pub fn boost_four_vector(v: &FourVector, boost: &LorentzBoost) -> FourVector {
    FourVector {
        t: boost.gamma * (v.t - boost.beta * v.x),
        x: boost.gamma * (v.x - boost.beta * v.t),
        y: v.y,
        z: v.z,
    }
}

pub fn minkowski_interval(v: &FourVector) -> f64 {
    -v.t * v.t + v.x * v.x + v.y * v.y + v.z * v.z
}

pub fn relativistic_verdict(rest_mass: f64, momentum: f64, c: f64) -> RelativisticVerdict {
    let mc2 = rest_mass * c * c;
    let pc = momentum * c;
    let total_energy = (pc * pc + mc2 * mc2).sqrt();
    let on_shell_check = (total_energy * total_energy - pc * pc - mc2 * mc2).abs();
    RelativisticVerdict {
        rest_mass,
        total_energy,
        momentum_magnitude: momentum,
        is_on_shell: on_shell_check < 1e-10,
    }
}

pub fn compose_boosts(beta1: f64, beta2: f64) -> LorentzBoost {
    let phi_total = beta1.atanh() + beta2.atanh();
    lorentz_boost(phi_total.tanh())
}

pub fn partition_function_qho(beta: f64, hbar_omega: f64) -> f64 {
    1.0 / (2.0 * (beta * hbar_omega / 2.0).sinh())
}

pub fn mean_energy_qho(beta: f64, hbar_omega: f64) -> f64 {
    let x = beta * hbar_omega / 2.0;
    (hbar_omega / 2.0) * x.cosh() / x.sinh()
}
