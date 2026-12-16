// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l055_3__two_port_networks.rs bytes=41920 sha256=c76f2fd172d50cece93ffed13c682ca9da8be979d3cb0970dbfd59c1c596084c
//! # L055_3 — Impedance Network Functor (Two-Port Networks)
//!
//! ```yaml
//! title: Two-Port Network Theory
//! lambda: L055_3
//! status: Coal
//! invariance_level: Tier 5
//! logic_system: Two-Port Network Theory
//! substrate: Rust
//! ```
//!
//! Two-port networks are 2x2 matrix functors mapping input (V1, I1) to output (V2, I2).
//! The cascade composition forms a category where morphisms are two-port matrices
//! and composition is matrix multiplication.
//!
//! ## Physics Content
//!
//! ### ABCD (Transmission) Parameters
//!
//! The ABCD matrix relates input to output:
//!
//! ```text
//! [V1]   [A  B] [V2]
//! [I1] = [C  D] [I2]
//! ```
//!
//! Cascade composition: M_total = M1 * M2 * ... * Mn (matrix multiplication)
//! This is the FUNCTORIAL composition: two-ports form a category under cascade.
//!
//! ### Z (Impedance) Parameters
//!
//! ```text
//! [V1]   [Z11  Z12] [I1]
//! [V2] = [Z21  Z22] [I2]
//! ```
//!
//! ### Y (Admittance) Parameters
//!
//! Y = Z^(-1) (inverse of impedance matrix)
//!
//! ### S (Scattering) Parameters
//!
//! For microwave/RF applications:
//!
//! ```text
//! [b1]   [S11  S12] [a1]
//! [b2] = [S21  S22] [a2]
//! ```
//!
//! Where a = incident wave, b = reflected wave.
//! Passivity condition: |S11|^2 + |S21|^2 <= 1
//!
//! ## H1 Obstruction
//!
//! - H1 = 0: Network is reciprocal (AD - BC = 1 for ABCD, Z12 = Z21 for Z-params)
//! - H1 > 0: Non-reciprocal (contains active elements like transistors, gyrators)
//! - The reciprocity condition is a cohomological constraint
//!
//! ## Standard Two-Ports
//!
//! | Element | A | B | C | D |
//! |---------|---|---|---|---|
//! | Series impedance Z | 1 | Z | 0 | 1 |
//! | Shunt admittance Y | 1 | 0 | Y | 1 |
//! | Ideal transformer (n:1) | n | 0 | 0 | 1/n |
//! | Transmission line | cosh(gamma*l) | Z0*sinh(gamma*l) | sinh(gamma*l)/Z0 | cosh(gamma*l) |
//!
//! ## Tower Bridges
//!
//! - down -> L013 (Linear Algebra: 2x2 matrix ops)
//! - peer -> impedance_network.rs (circuit topology)
//! - peer -> L055 (EM U(1): wave propagation)
//! - up -> L010_1 (Transfer Function: ABCD -> H(s))

// ============================================================================
// 1. Complex Arithmetic (Minimal -- no external crate dependency)
// ============================================================================

/// Complex number z = re + i*im.
/// Minimal implementation for two-port network calculations.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Complex {
    pub re: f64,
    pub im: f64,
}

impl Complex {
    /// Create a new complex number.
    pub fn new(re: f64, im: f64) -> Self {
        Self { re, im }
    }

    /// Create a real number (im = 0).
    pub fn real(x: f64) -> Self {
        Self { re: x, im: 0.0 }
    }

    /// Zero complex number.
    pub fn zero() -> Self {
        Self { re: 0.0, im: 0.0 }
    }

    /// One (multiplicative identity).
    pub fn one() -> Self {
        Self { re: 1.0, im: 0.0 }
    }

    /// Imaginary unit i.
    pub fn i() -> Self {
        Self { re: 0.0, im: 1.0 }
    }

    /// Magnitude |z| = sqrt(re^2 + im^2).
    pub fn mag(&self) -> f64 {
        (self.re * self.re + self.im * self.im).sqrt()
    }

    /// Phase angle arg(z) in radians.
    pub fn phase(&self) -> f64 {
        self.im.atan2(self.re)
    }

    /// Squared magnitude |z|^2 = re^2 + im^2.
    pub fn norm_sq(&self) -> f64 {
        self.re * self.re + self.im * self.im
    }

    /// Complex conjugate z* = re - i*im.
    pub fn conj(&self) -> Self {
        Self {
            re: self.re,
            im: -self.im,
        }
    }

    /// Addition: z1 + z2.
    pub fn add(&self, other: &Self) -> Self {
        Self {
            re: self.re + other.re,
            im: self.im + other.im,
        }
    }

    /// Subtraction: z1 - z2.
    pub fn sub(&self, other: &Self) -> Self {
        Self {
            re: self.re - other.re,
            im: self.im - other.im,
        }
    }

    /// Multiplication: z1 * z2.
    pub fn mul(&self, other: &Self) -> Self {
        Self {
            re: self.re * other.re - self.im * other.im,
            im: self.re * other.im + self.im * other.re,
        }
    }

    /// Division: z1 / z2.
    pub fn div(&self, other: &Self) -> Self {
        let d = other.norm_sq();
        if d < 1e-300 {
            return Self::zero();
        }
        Self {
            re: (self.re * other.re + self.im * other.im) / d,
            im: (self.im * other.re - self.re * other.im) / d,
        }
    }

    /// Scale by real number: s * z.
    pub fn scale(&self, s: f64) -> Self {
        Self {
            re: self.re * s,
            im: self.im * s,
        }
    }

    /// Multiplicative inverse: 1/z.
    pub fn inv(&self) -> Self {
        Self::one().div(self)
    }

    /// Hyperbolic cosine: cosh(z) = (e^z + e^(-z)) / 2.
    pub fn cosh(&self) -> Self {
        // cosh(a+bi) = cosh(a)cos(b) + i*sinh(a)sin(b)
        let cosh_re = self.re.cosh();
        let sinh_re = self.re.sinh();
        let cos_im = self.im.cos();
        let sin_im = self.im.sin();
        Self::new(cosh_re * cos_im, sinh_re * sin_im)
    }

    /// Hyperbolic sine: sinh(z) = (e^z - e^(-z)) / 2.
    pub fn sinh(&self) -> Self {
        // sinh(a+bi) = sinh(a)cos(b) + i*cosh(a)sin(b)
        let cosh_re = self.re.cosh();
        let sinh_re = self.re.sinh();
        let cos_im = self.im.cos();
        let sin_im = self.im.sin();
        Self::new(sinh_re * cos_im, cosh_re * sin_im)
    }
}

// ============================================================================
// 2. TwoPortABCD -- ABCD (Transmission) Matrix
// ============================================================================

/// ABCD (transmission) matrix representation of a two-port network.
///
/// The ABCD matrix relates input (V1, I1) to output (V2, I2):
/// ```text
/// [V1]   [A  B] [V2]
/// [I1] = [C  D] [I2]
/// ```
///
/// For passive reciprocal networks: AD - BC = 1.
/// Cascade composition is matrix multiplication: M_total = M1 * M2.
#[derive(Debug, Clone)]
pub struct TwoPortABCD {
    pub a: Complex,
    pub b: Complex,
    pub c: Complex,
    pub d: Complex,
}

impl TwoPortABCD {
    /// Create a new ABCD matrix.
    pub fn new(a: Complex, b: Complex, c: Complex, d: Complex) -> Self {
        Self { a, b, c, d }
    }

    /// Identity two-port (no modification): A=1, B=0, C=0, D=1.
    pub fn identity() -> Self {
        Self {
            a: Complex::one(),
            b: Complex::zero(),
            c: Complex::zero(),
            d: Complex::one(),
        }
    }

    /// Compute the determinant AD - BC.
    /// For reciprocal networks, this equals 1.
    pub fn determinant(&self) -> Complex {
        self.a.mul(&self.d).sub(&self.b.mul(&self.c))
    }
}

// ============================================================================
// 3. TwoPortZ -- Z (Impedance) Parameters
// ============================================================================

/// Z (impedance) parameter representation of a two-port network.
///
/// The Z matrix relates port voltages to port currents:
/// ```text
/// [V1]   [Z11  Z12] [I1]
/// [V2] = [Z21  Z22] [I2]
/// ```
///
/// For reciprocal networks: Z12 = Z21.
#[derive(Debug, Clone)]
pub struct TwoPortZ {
    pub z11: Complex,
    pub z12: Complex,
    pub z21: Complex,
    pub z22: Complex,
}

impl TwoPortZ {
    /// Create new Z-parameters.
    pub fn new(z11: Complex, z12: Complex, z21: Complex, z22: Complex) -> Self {
        Self { z11, z12, z21, z22 }
    }

    /// Compute the determinant of the Z matrix.
    pub fn determinant(&self) -> Complex {
        self.z11.mul(&self.z22).sub(&self.z12.mul(&self.z21))
    }
}

// ============================================================================
// 4. TwoPortS -- S (Scattering) Parameters
// ============================================================================

/// S (scattering) parameter representation of a two-port network.
///
/// The S matrix relates incident waves (a) to reflected waves (b):
/// ```text
/// [b1]   [S11  S12] [a1]
/// [b2] = [S21  S22] [a2]
/// ```
///
/// - S11: input reflection coefficient
/// - S21: forward transmission coefficient
/// - S12: reverse transmission coefficient
/// - S22: output reflection coefficient
///
/// For passive networks: |S11|^2 + |S21|^2 <= 1 and |S22|^2 + |S12|^2 <= 1.
#[derive(Debug, Clone)]
pub struct TwoPortS {
    pub s11: Complex,
    pub s12: Complex,
    pub s21: Complex,
    pub s22: Complex,
}

impl TwoPortS {
    /// Create new S-parameters.
    pub fn new(s11: Complex, s12: Complex, s21: Complex, s22: Complex) -> Self {
        Self { s11, s12, s21, s22 }
    }
}

// ============================================================================
// 5. TwoPortVerdict -- Analysis Result
// ============================================================================

/// Complete verdict for two-port network analysis.
///
/// This is the output type for L055_3's audit:
/// - h1_obstruction: Reciprocity violation measure (0 for reciprocal networks)
/// - reciprocity_error: |AD - BC - 1| for ABCD or |Z12 - Z21| for Z
/// - passivity_margin: max(0, |S11|^2 + |S21|^2 - 1)
/// - insertion_loss_db: -20*log10(|S21|) in dB
/// - return_loss_db: -20*log10(|S11|) in dB
/// - is_reciprocal: true if network satisfies reciprocity condition
/// - is_passive: true if passivity condition is satisfied
#[derive(Debug, Clone)]
pub struct TwoPortVerdict {
    pub h1_obstruction: f64,
    pub reciprocity_error: f64,
    pub passivity_margin: f64,
    pub insertion_loss_db: f64,
    pub return_loss_db: f64,
    pub is_reciprocal: bool,
    pub is_passive: bool,
}

// ============================================================================
// 6. Standard Two-Port Elements
// ============================================================================

/// Series impedance element: A=1, B=Z, C=0, D=1.
///
/// A series element adds impedance Z in series with the signal path.
/// Current is the same at both ports; voltage drops by V = I*Z.
pub fn series_element(z: Complex) -> TwoPortABCD {
    TwoPortABCD {
        a: Complex::one(),
        b: z,
        c: Complex::zero(),
        d: Complex::one(),
    }
}

/// Shunt admittance element: A=1, B=0, C=Y, D=1.
///
/// A shunt element adds admittance Y in parallel with the signal path.
/// Voltage is the same at both ports; current splits with I_shunt = V*Y.
pub fn shunt_element(y: Complex) -> TwoPortABCD {
    TwoPortABCD {
        a: Complex::one(),
        b: Complex::zero(),
        c: y,
        d: Complex::one(),
    }
}

/// Ideal transformer with turns ratio n:1.
/// A=n, B=0, C=0, D=1/n.
///
/// V1 = n*V2, I1 = I2/n.
/// Power is conserved: V1*I1 = V2*I2.
pub fn ideal_transformer(n: f64) -> TwoPortABCD {
    TwoPortABCD {
        a: Complex::real(n),
        b: Complex::zero(),
        c: Complex::zero(),
        d: Complex::real(1.0 / n),
    }
}

/// Transmission line with characteristic impedance Z0 and propagation term gamma*l.
///
/// For a lossless line: gamma = j*beta, where beta = omega/v_p.
/// For a lossy line: gamma = alpha + j*beta.
///
/// ABCD parameters:
/// - A = cosh(gamma*l)
/// - B = Z0 * sinh(gamma*l)
/// - C = sinh(gamma*l) / Z0
/// - D = cosh(gamma*l)
///
/// Note: gamma_l is the product of propagation constant and length.
pub fn transmission_line(z0: f64, gamma_l: Complex) -> TwoPortABCD {
    let cosh_gl = gamma_l.cosh();
    let sinh_gl = gamma_l.sinh();
    TwoPortABCD {
        a: cosh_gl,
        b: sinh_gl.scale(z0),
        c: sinh_gl.scale(1.0 / z0),
        d: cosh_gl,
    }
}

// ============================================================================
// 7. Cascade Composition (Category Structure)
// ============================================================================

/// Cascade two two-port networks: result = a * b (matrix multiplication).
///
/// This is the morphism composition in the two-port category.
/// [A1 B1][A2 B2]   [A1*A2+B1*C2  A1*B2+B1*D2]
/// [C1 D1][C2 D2] = [C1*A2+D1*C2  C1*B2+D1*D2]
pub fn cascade(a: &TwoPortABCD, b: &TwoPortABCD) -> TwoPortABCD {
    TwoPortABCD {
        a: a.a.mul(&b.a).add(&a.b.mul(&b.c)),
        b: a.a.mul(&b.b).add(&a.b.mul(&b.d)),
        c: a.c.mul(&b.a).add(&a.d.mul(&b.c)),
        d: a.c.mul(&b.b).add(&a.d.mul(&b.d)),
    }
}

/// Cascade a chain of two-port networks.
///
/// cascade_chain([M1, M2, M3]) = M1 * M2 * M3
///
/// This is the fold of cascade over the list.
pub fn cascade_chain(ports: &[TwoPortABCD]) -> TwoPortABCD {
    let mut result = TwoPortABCD::identity();
    {
        let mut __iter = ports.into_iter();
        loop {
            match __iter.next() {
                Some(port) => {
                    result = cascade(&result, port);
                }
                None => break,
            }
        }
    }
    result
}

// ============================================================================
// 8. Parameter Conversions
// ============================================================================

/// Convert ABCD parameters to Z parameters.
///
/// Z11 = A/C, Z12 = (AD-BC)/C, Z21 = 1/C, Z22 = D/C
///
/// Requires C != 0 (network is not a pure series element).
pub fn abcd_to_z(abcd: &TwoPortABCD) -> TwoPortZ {
    let det = abcd.determinant();
    TwoPortZ {
        z11: abcd.a.div(&abcd.c),
        z12: det.div(&abcd.c),
        z21: Complex::one().div(&abcd.c),
        z22: abcd.d.div(&abcd.c),
    }
}

/// Convert Z parameters to ABCD parameters.
///
/// A = Z11/Z21, B = (Z11*Z22-Z12*Z21)/Z21, C = 1/Z21, D = Z22/Z21
///
/// Requires Z21 != 0.
pub fn z_to_abcd(z: &TwoPortZ) -> TwoPortABCD {
    let det = z.determinant();
    TwoPortABCD {
        a: z.z11.div(&z.z21),
        b: det.div(&z.z21),
        c: Complex::one().div(&z.z21),
        d: z.z22.div(&z.z21),
    }
}

/// Convert ABCD parameters to S parameters.
///
/// Reference impedance Z0 is required for the conversion.
///
/// S11 = (A + B/Z0 - C*Z0 - D) / (A + B/Z0 + C*Z0 + D)
/// S12 = 2*(AD - BC) / (A + B/Z0 + C*Z0 + D)
/// S21 = 2 / (A + B/Z0 + C*Z0 + D)
/// S22 = (-A + B/Z0 - C*Z0 + D) / (A + B/Z0 + C*Z0 + D)
pub fn abcd_to_s(abcd: &TwoPortABCD, z0: f64) -> TwoPortS {
    let z0c = Complex::real(z0);
    let z0_inv = Complex::real(1.0 / z0);
    let two = Complex::real(2.0);

    // B/Z0
    let b_over_z0 = abcd.b.mul(&z0_inv);
    // C*Z0
    let c_times_z0 = abcd.c.mul(&z0c);
    // AD - BC
    let det = abcd.determinant();

    // Denominator: A + B/Z0 + C*Z0 + D
    let denom = abcd.a.add(&b_over_z0).add(&c_times_z0).add(&abcd.d);

    // S11 = (A + B/Z0 - C*Z0 - D) / denom
    let s11_num = abcd.a.add(&b_over_z0).sub(&c_times_z0).sub(&abcd.d);
    let s11 = s11_num.div(&denom);

    // S12 = 2*(AD - BC) / denom
    let s12 = two.mul(&det).div(&denom);

    // S21 = 2 / denom
    let s21 = two.div(&denom);

    // S22 = (-A + B/Z0 - C*Z0 + D) / denom
    let s22_num = abcd
        .a
        .scale(-1.0)
        .add(&b_over_z0)
        .sub(&c_times_z0)
        .add(&abcd.d);
    let s22 = s22_num.div(&denom);

    TwoPortS { s11, s12, s21, s22 }
}

/// Convert S parameters to ABCD parameters.
///
/// Reference impedance Z0 is required for the conversion.
///
/// A = ((1+S11)*(1-S22) + S12*S21) / (2*S21)
/// B = Z0 * ((1+S11)*(1+S22) - S12*S21) / (2*S21)
/// C = ((1-S11)*(1-S22) - S12*S21) / (2*Z0*S21)
/// D = ((1-S11)*(1+S22) + S12*S21) / (2*S21)
pub fn s_to_abcd(s: &TwoPortS, z0: f64) -> TwoPortABCD {
    let one = Complex::one();
    let two = Complex::real(2.0);
    let z0c = Complex::real(z0);

    // (1+S11), (1-S11), (1+S22), (1-S22)
    let one_plus_s11 = one.add(&s.s11);
    let one_minus_s11 = one.sub(&s.s11);
    let one_plus_s22 = one.add(&s.s22);
    let one_minus_s22 = one.sub(&s.s22);

    // S12*S21
    let s12_s21 = s.s12.mul(&s.s21);

    // Common denominator: 2*S21
    let denom = two.mul(&s.s21);

    // A = ((1+S11)*(1-S22) + S12*S21) / (2*S21)
    let a_num = one_plus_s11.mul(&one_minus_s22).add(&s12_s21);
    let a = a_num.div(&denom);

    // B = Z0 * ((1+S11)*(1+S22) - S12*S21) / (2*S21)
    let b_num = one_plus_s11.mul(&one_plus_s22).sub(&s12_s21);
    let b = z0c.mul(&b_num).div(&denom);

    // C = ((1-S11)*(1-S22) - S12*S21) / (2*Z0*S21)
    let c_num = one_minus_s11.mul(&one_minus_s22).sub(&s12_s21);
    let c_denom = two.mul(&z0c).mul(&s.s21);
    let c = c_num.div(&c_denom);

    // D = ((1-S11)*(1+S22) + S12*S21) / (2*S21)
    let d_num = one_minus_s11.mul(&one_plus_s22).add(&s12_s21);
    let d = d_num.div(&denom);

    TwoPortABCD { a, b, c, d }
}

// ============================================================================
// 9. Reciprocity and Passivity Checks
// ============================================================================

/// Check reciprocity of ABCD parameters.
///
/// For reciprocal networks: AD - BC = 1.
/// Returns |AD - BC - 1|.
pub fn reciprocity_check_abcd(abcd: &TwoPortABCD) -> f64 {
    let det = abcd.determinant();
    let one = Complex::one();
    det.sub(&one).mag()
}

/// Check reciprocity of Z parameters.
///
/// For reciprocal networks: Z12 = Z21.
/// Returns |Z12 - Z21|.
pub fn reciprocity_check_z(z: &TwoPortZ) -> f64 {
    z.z12.sub(&z.z21).mag()
}

/// Check passivity of S parameters.
///
/// For passive networks: |S11|^2 + |S21|^2 <= 1 and |S22|^2 + |S12|^2 <= 1.
/// Returns max(0, max(|S11|^2 + |S21|^2 - 1, |S22|^2 + |S12|^2 - 1)).
pub fn passivity_check_s(s: &TwoPortS) -> f64 {
    let sum1 = s.s11.norm_sq() + s.s21.norm_sq();
    let sum2 = s.s22.norm_sq() + s.s12.norm_sq();
    let excess1 = (sum1 - 1.0).max(0.0);
    let excess2 = (sum2 - 1.0).max(0.0);
    excess1.max(excess2)
}

// ============================================================================
// 10. Loss Calculations
// ============================================================================

/// Compute insertion loss in dB.
///
/// Insertion loss = -20 * log10(|S21|)
///
/// Positive values indicate attenuation.
/// For a lossless matched network, insertion loss = 0.
pub fn insertion_loss(s: &TwoPortS) -> f64 {
    let s21_mag = s.s21.mag();
    if s21_mag < 1e-300 {
        return f64::INFINITY;
    }
    -20.0 * s21_mag.log10()
}

/// Compute return loss in dB.
///
/// Return loss = -20 * log10(|S11|)
///
/// Higher values indicate better matching.
/// For a perfectly matched network, return loss = infinity.
pub fn return_loss(s: &TwoPortS) -> f64 {
    let s11_mag = s.s11.mag();
    if s11_mag < 1e-300 {
        return f64::INFINITY;
    }
    -20.0 * s11_mag.log10()
}

// ============================================================================
// 11. Complete Evaluation
// ============================================================================

/// Evaluate a two-port network and produce a complete verdict.
///
/// This performs:
/// 1. Convert ABCD to S-parameters using reference impedance z0
/// 2. Check reciprocity (|AD - BC - 1|)
/// 3. Check passivity (|S11|^2 + |S21|^2 <= 1)
/// 4. Compute insertion loss and return loss
/// 5. Classify the network
pub fn evaluate_two_port(abcd: &TwoPortABCD, z0: f64) -> TwoPortVerdict {
    let s = abcd_to_s(abcd, z0);
    let reciprocity_error = reciprocity_check_abcd(abcd);
    let passivity_margin = passivity_check_s(&s);
    let il = insertion_loss(&s);
    let rl = return_loss(&s);

    // H1 obstruction is the reciprocity error
    // Non-reciprocal networks have non-trivial H1 (cohomological obstruction)
    let h1_obstruction = reciprocity_error;

    // Thresholds for classification
    let is_reciprocal = reciprocity_error < 1e-6;
    let is_passive = passivity_margin < 1e-10;

    TwoPortVerdict {
        h1_obstruction,
        reciprocity_error,
        passivity_margin,
        insertion_loss_db: il,
        return_loss_db: rl,
        is_reciprocal,
        is_passive,
    }
}

// ============================================================================
// 12. Additional Utility Functions
// ============================================================================

/// Create a Pi-network from three admittances.
///
/// ```text
///      +---[Y2]---+
///      |         |
/// o----+----o----+----o
///      |         |
///     [Y1]      [Y3]
///      |         |
///     GND       GND
/// ```
///
/// cascade of: shunt(Y1), series(1/Y2), shunt(Y3)
pub fn pi_network(y1: Complex, y2: Complex, y3: Complex) -> TwoPortABCD {
    let z2 = Complex::one().div(&y2);
    let sh1 = shunt_element(y1);
    let ser = series_element(z2);
    let sh3 = shunt_element(y3);
    cascade_chain(&[sh1, ser, sh3])
}

/// Create a T-network from three impedances.
///
/// ```text
/// o----[Z1]----+----[Z3]----o
///              |
///             [Z2]
///              |
///             GND
/// ```
///
/// cascade of: series(Z1), shunt(1/Z2), series(Z3)
pub fn t_network(z1: Complex, z2: Complex, z3: Complex) -> TwoPortABCD {
    let y2 = Complex::one().div(&z2);
    let ser1 = series_element(z1);
    let sh = shunt_element(y2);
    let ser3 = series_element(z3);
    cascade_chain(&[ser1, sh, ser3])
}

/// Create an L-section matching network.
///
/// Two-element matching network with series element followed by shunt.
pub fn l_section_series_shunt(z_series: Complex, y_shunt: Complex) -> TwoPortABCD {
    cascade(&series_element(z_series), &shunt_element(y_shunt))
}

/// Create an L-section matching network.
///
/// Two-element matching network with shunt element followed by series.
pub fn l_section_shunt_series(y_shunt: Complex, z_series: Complex) -> TwoPortABCD {
    cascade(&shunt_element(y_shunt), &series_element(z_series))
}

/// Gyrator two-port (non-reciprocal).
///
/// A gyrator is a non-reciprocal two-port with gyration resistance R.
/// It converts voltage to current and vice versa with sign change.
///
/// ABCD: A=0, B=-R, C=1/R, D=0
///
/// Note: AD - BC = 0 - (-R/R) = 1, so determinant is 1, but
/// this is NOT reciprocal because the network violates the reciprocity
/// theorem for four-terminal networks (requires active implementation).
pub fn gyrator(r: f64) -> TwoPortABCD {
    TwoPortABCD {
        a: Complex::zero(),
        b: Complex::real(-r),
        c: Complex::real(1.0 / r),
        d: Complex::zero(),
    }
}

/// Quarter-wave transformer at center frequency.
///
/// For a lambda/4 section with characteristic impedance Z_c:
/// At center frequency: gamma*l = j*pi/2, so
/// cosh(j*pi/2) = 0, sinh(j*pi/2) = j
///
/// A=0, B=j*Z_c, C=j/Z_c, D=0
pub fn quarter_wave_transformer(z_c: f64) -> TwoPortABCD {
    let j = Complex::i();
    TwoPortABCD {
        a: Complex::zero(),
        b: j.scale(z_c),
        c: j.scale(1.0 / z_c),
        d: Complex::zero(),
    }
}

/// Compute VSWR (Voltage Standing Wave Ratio) from reflection coefficient.
///
/// VSWR = (1 + |Gamma|) / (1 - |Gamma|)
///
/// Where Gamma = S11 for input VSWR.
pub fn vswr(gamma: &Complex) -> f64 {
    let rho = gamma.mag();
    if rho >= 1.0 {
        return f64::INFINITY;
    }
    (1.0 + rho) / (1.0 - rho)
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use std::f64::consts::PI;

    const TOL: f64 = 1e-10;
    const LOOSE_TOL: f64 = 1e-6;

    // ---- 1. Complex arithmetic tests ----

    #[test]
    fn test_complex_mag_phase() {
        let z = Complex::new(3.0, 4.0);
        assert!((z.mag() - 5.0).abs() < TOL, "|(3+4i)| = 5");
        let z2 = Complex::new(1.0, 1.0);
        assert!((z2.phase() - PI / 4.0).abs() < TOL, "arg(1+i) = pi/4");
    }

    #[test]
    fn test_complex_add_sub() {
        let a = Complex::new(1.0, 2.0);
        let b = Complex::new(3.0, 4.0);
        let sum = a.add(&b);
        assert!((sum.re - 4.0).abs() < TOL && (sum.im - 6.0).abs() < TOL);
        let diff = a.sub(&b);
        assert!((diff.re + 2.0).abs() < TOL && (diff.im + 2.0).abs() < TOL);
    }

    #[test]
    fn test_complex_mul() {
        let a = Complex::new(1.0, 2.0);
        let b = Complex::new(3.0, 4.0);
        let prod = a.mul(&b); // (1+2i)(3+4i) = 3 + 4i + 6i + 8i^2 = -5 + 10i
        assert!((prod.re - (-5.0)).abs() < TOL);
        assert!((prod.im - 10.0).abs() < TOL);
    }

    #[test]
    fn test_complex_div() {
        let a = Complex::new(1.0, 0.0);
        let b = Complex::new(0.0, 1.0);
        let quot = a.div(&b); // 1/i = -i
        assert!(quot.re.abs() < TOL);
        assert!((quot.im + 1.0).abs() < TOL);
    }

    #[test]
    fn test_complex_inv() {
        let z = Complex::new(3.0, 4.0);
        let zi = z.inv();
        let prod = z.mul(&zi);
        assert!((prod.re - 1.0).abs() < TOL);
        assert!(prod.im.abs() < TOL);
    }

    #[test]
    fn test_complex_cosh_sinh() {
        // cosh(0) = 1, sinh(0) = 0
        let zero = Complex::zero();
        let ch = zero.cosh();
        let sh = zero.sinh();
        assert!((ch.re - 1.0).abs() < TOL && ch.im.abs() < TOL);
        assert!(sh.re.abs() < TOL && sh.im.abs() < TOL);

        // cosh(i*pi/2) = cos(pi/2) = 0
        let i_pi_2 = Complex::new(0.0, PI / 2.0);
        let ch2 = i_pi_2.cosh();
        assert!(ch2.re.abs() < TOL, "cosh(i*pi/2) = cos(pi/2) = 0");
    }

    // ---- 2. Standard two-port element tests ----

    #[test]
    fn test_series_element() {
        let z = Complex::new(50.0, 0.0);
        let abcd = series_element(z);
        assert!((abcd.a.re - 1.0).abs() < TOL && abcd.a.im.abs() < TOL);
        assert!((abcd.b.re - 50.0).abs() < TOL && abcd.b.im.abs() < TOL);
        assert!(abcd.c.re.abs() < TOL && abcd.c.im.abs() < TOL);
        assert!((abcd.d.re - 1.0).abs() < TOL && abcd.d.im.abs() < TOL);
    }

    #[test]
    fn test_shunt_element() {
        let y = Complex::new(0.02, 0.0); // 1/50 ohms
        let abcd = shunt_element(y);
        assert!((abcd.a.re - 1.0).abs() < TOL);
        assert!(abcd.b.re.abs() < TOL);
        assert!((abcd.c.re - 0.02).abs() < TOL);
        assert!((abcd.d.re - 1.0).abs() < TOL);
    }

    #[test]
    fn test_ideal_transformer() {
        let n = 2.0;
        let abcd = ideal_transformer(n);
        assert!((abcd.a.re - 2.0).abs() < TOL);
        assert!(abcd.b.re.abs() < TOL);
        assert!(abcd.c.re.abs() < TOL);
        assert!((abcd.d.re - 0.5).abs() < TOL);
        // Reciprocal: AD - BC = 2 * 0.5 - 0 = 1
        let det = abcd.determinant();
        assert!((det.re - 1.0).abs() < TOL);
    }

    #[test]
    fn test_transmission_line_short() {
        // Very short line (gamma*l -> 0): should approach identity
        let z0 = 50.0;
        let gamma_l = Complex::new(0.001, 0.001);
        let abcd = transmission_line(z0, gamma_l);
        // A and D should be close to 1, B and C close to 0
        assert!((abcd.a.re - 1.0).abs() < 0.01);
        assert!((abcd.d.re - 1.0).abs() < 0.01);
    }

    // ---- 3. Cascade composition tests ----

    #[test]
    fn test_cascade_identity() {
        let id = TwoPortABCD::identity();
        let z = Complex::new(100.0, 0.0);
        let ser = series_element(z);
        let result = cascade(&id, &ser);
        assert!((result.a.re - 1.0).abs() < TOL);
        assert!((result.b.re - 100.0).abs() < TOL);
    }

    #[test]
    fn test_cascade_associativity() {
        let z1 = Complex::new(10.0, 0.0);
        let z2 = Complex::new(20.0, 0.0);
        let z3 = Complex::new(30.0, 0.0);
        let s1 = series_element(z1);
        let s2 = series_element(z2);
        let s3 = series_element(z3);

        // (s1 * s2) * s3
        let left = cascade(&cascade(&s1, &s2), &s3);
        // s1 * (s2 * s3)
        let right = cascade(&s1, &cascade(&s2, &s3));

        assert!((left.a.re - right.a.re).abs() < TOL);
        assert!((left.b.re - right.b.re).abs() < TOL);
        assert!((left.c.re - right.c.re).abs() < TOL);
        assert!((left.d.re - right.d.re).abs() < TOL);
    }

    #[test]
    fn test_cascade_chain() {
        let z = Complex::new(10.0, 0.0);
        let s1 = series_element(z);
        let s2 = series_element(z);
        let s3 = series_element(z);
        let result = cascade_chain(&[s1, s2, s3]);
        // Three series 10 ohm elements = 30 ohm series element
        assert!((result.a.re - 1.0).abs() < TOL);
        assert!((result.b.re - 30.0).abs() < TOL);
        assert!(result.c.re.abs() < TOL);
        assert!((result.d.re - 1.0).abs() < TOL);
    }

    // ---- 4. Parameter conversion tests ----

    #[test]
    fn test_abcd_to_z_roundtrip() {
        let y = Complex::new(0.01, 0.0);
        let abcd = shunt_element(y);
        let z = abcd_to_z(&abcd);
        let abcd2 = z_to_abcd(&z);
        assert!((abcd.a.re - abcd2.a.re).abs() < LOOSE_TOL);
        assert!((abcd.b.re - abcd2.b.re).abs() < LOOSE_TOL);
        assert!((abcd.c.re - abcd2.c.re).abs() < LOOSE_TOL);
        assert!((abcd.d.re - abcd2.d.re).abs() < LOOSE_TOL);
    }

    #[test]
    fn test_abcd_s_roundtrip() {
        let z = Complex::new(50.0, 0.0);
        let abcd = series_element(z);
        let z0 = 50.0;
        let s = abcd_to_s(&abcd, z0);
        let abcd2 = s_to_abcd(&s, z0);
        assert!((abcd.a.re - abcd2.a.re).abs() < LOOSE_TOL);
        assert!((abcd.b.re - abcd2.b.re).abs() < LOOSE_TOL);
        assert!((abcd.c.re - abcd2.c.re).abs() < LOOSE_TOL);
        assert!((abcd.d.re - abcd2.d.re).abs() < LOOSE_TOL);
    }

    // ---- 5. Reciprocity tests ----

    #[test]
    fn test_reciprocity_series() {
        let z = Complex::new(100.0, 50.0);
        let abcd = series_element(z);
        let err = reciprocity_check_abcd(&abcd);
        assert!(err < TOL, "Series element is reciprocal");
    }

    #[test]
    fn test_reciprocity_shunt() {
        let y = Complex::new(0.01, 0.005);
        let abcd = shunt_element(y);
        let err = reciprocity_check_abcd(&abcd);
        assert!(err < TOL, "Shunt element is reciprocal");
    }

    #[test]
    fn test_reciprocity_transformer() {
        let abcd = ideal_transformer(3.0);
        let err = reciprocity_check_abcd(&abcd);
        assert!(err < TOL, "Ideal transformer is reciprocal");
    }

    #[test]
    fn test_reciprocity_z_params() {
        // A reciprocal network has Z12 = Z21
        let z = TwoPortZ::new(
            Complex::new(100.0, 0.0),
            Complex::new(50.0, 10.0),
            Complex::new(50.0, 10.0), // Z21 = Z12
            Complex::new(100.0, 0.0),
        );
        let err = reciprocity_check_z(&z);
        assert!(err < TOL, "Reciprocal Z-params have Z12 = Z21");
    }

    // ---- 6. Passivity tests ----

    #[test]
    fn test_passivity_lossless_matched() {
        // Lossless matched network: S11 = 0, S21 = 1
        let s = TwoPortS::new(
            Complex::zero(),
            Complex::zero(),
            Complex::one(),
            Complex::zero(),
        );
        let margin = passivity_check_s(&s);
        assert!(margin < TOL, "Lossless matched is passive");
    }

    #[test]
    fn test_passivity_lossy() {
        // Lossy network: |S21| < 1
        let s = TwoPortS::new(
            Complex::new(0.1, 0.0),
            Complex::zero(),
            Complex::new(0.9, 0.0),
            Complex::new(0.1, 0.0),
        );
        let margin = passivity_check_s(&s);
        assert!(margin < TOL, "Lossy network is passive");
    }

    // ---- 7. Loss calculation tests ----

    #[test]
    fn test_insertion_loss_lossless() {
        let s = TwoPortS::new(
            Complex::zero(),
            Complex::zero(),
            Complex::one(),
            Complex::zero(),
        );
        let il = insertion_loss(&s);
        assert!(il.abs() < TOL, "Lossless: insertion loss = 0 dB");
    }

    #[test]
    fn test_insertion_loss_3db() {
        // |S21| = 1/sqrt(2) => IL = 3 dB
        let s21_mag = 1.0 / 2.0_f64.sqrt();
        let s = TwoPortS::new(
            Complex::zero(),
            Complex::zero(),
            Complex::new(s21_mag, 0.0),
            Complex::zero(),
        );
        let il = insertion_loss(&s);
        assert!((il - 3.0103).abs() < 0.01, "3 dB insertion loss");
    }

    #[test]
    fn test_return_loss() {
        // |S11| = 0.1 => RL = 20 dB
        let s = TwoPortS::new(
            Complex::new(0.1, 0.0),
            Complex::zero(),
            Complex::one(),
            Complex::zero(),
        );
        let rl = return_loss(&s);
        assert!(
            (rl - 20.0).abs() < 0.01,
            "Return loss = 20 dB for |S11| = 0.1"
        );
    }

    // ---- 8. Network topology tests ----

    #[test]
    fn test_t_network() {
        let z = Complex::new(10.0, 0.0);
        let t = t_network(z, z, z);
        // Verify it's a valid T: check determinant
        let det = t.determinant();
        assert!((det.re - 1.0).abs() < LOOSE_TOL, "T-network is reciprocal");
    }

    #[test]
    fn test_pi_network() {
        let y = Complex::new(0.1, 0.0);
        let pi = pi_network(y, y, y);
        let det = pi.determinant();
        assert!((det.re - 1.0).abs() < LOOSE_TOL, "Pi-network is reciprocal");
    }

    #[test]
    fn test_quarter_wave_transformer() {
        let z_c = 70.71; // sqrt(50 * 100)
        let qwt = quarter_wave_transformer(z_c);
        // A=0, D=0, so AD - BC = 0 - j*Zc * j/Zc = -j^2 = 1
        let det = qwt.determinant();
        assert!(
            (det.re - 1.0).abs() < LOOSE_TOL,
            "Quarter-wave transformer is reciprocal"
        );
        assert!(qwt.a.re.abs() < TOL && qwt.d.re.abs() < TOL);
    }

    // ---- 9. Gyrator (non-reciprocal) test ----

    #[test]
    fn test_gyrator_properties() {
        let r = 100.0;
        let g = gyrator(r);
        // A=0, B=-R, C=1/R, D=0
        assert!(g.a.re.abs() < TOL);
        assert!((g.b.re - (-100.0)).abs() < TOL);
        assert!((g.c.re - 0.01).abs() < TOL);
        assert!(g.d.re.abs() < TOL);
        // Determinant: AD - BC = 0 - (-100)(0.01) = 1
        let det = g.determinant();
        assert!((det.re - 1.0).abs() < TOL, "Gyrator det = 1");
    }

    // ---- 10. VSWR test ----

    #[test]
    fn test_vswr_perfect_match() {
        let gamma = Complex::zero();
        let v = vswr(&gamma);
        assert!((v - 1.0).abs() < TOL, "Perfect match: VSWR = 1");
    }

    #[test]
    fn test_vswr_typical() {
        let gamma = Complex::new(0.2, 0.0);
        let v = vswr(&gamma);
        // VSWR = (1 + 0.2) / (1 - 0.2) = 1.2 / 0.8 = 1.5
        assert!((v - 1.5).abs() < TOL, "VSWR = 1.5 for |Gamma| = 0.2");
    }

    // ---- 11. Transmission line tests ----

    #[test]
    fn test_transmission_line_quarter_wave() {
        // Quarter-wave line: gamma*l = j*pi/2
        let z0 = 50.0;
        let gamma_l = Complex::new(0.0, PI / 2.0);
        let abcd = transmission_line(z0, gamma_l);
        // cosh(j*pi/2) = cos(pi/2) = 0
        // sinh(j*pi/2) = j*sin(pi/2) = j
        assert!(abcd.a.re.abs() < LOOSE_TOL, "A = 0 for quarter-wave");
        assert!(abcd.d.re.abs() < LOOSE_TOL, "D = 0 for quarter-wave");
    }

    #[test]
    fn test_transmission_line_half_wave() {
        // Half-wave line: gamma*l = j*pi
        let z0 = 50.0;
        let gamma_l = Complex::new(0.0, PI);
        let abcd = transmission_line(z0, gamma_l);
        // cosh(j*pi) = cos(pi) = -1
        // sinh(j*pi) = j*sin(pi) = 0
        assert!(
            (abcd.a.re - (-1.0)).abs() < LOOSE_TOL,
            "A = -1 for half-wave"
        );
        assert!(
            (abcd.d.re - (-1.0)).abs() < LOOSE_TOL,
            "D = -1 for half-wave"
        );
        assert!(abcd.b.re.abs() < LOOSE_TOL && abcd.b.im.abs() < LOOSE_TOL);
    }

    // ---- 12. Evaluate two-port test ----

    #[test]
    fn test_evaluate_series_resistor() {
        let z = Complex::new(50.0, 0.0);
        let abcd = series_element(z);
        let verdict = evaluate_two_port(&abcd, 50.0);
        assert!(verdict.is_reciprocal, "Series resistor is reciprocal");
        assert!(verdict.is_passive, "Series resistor is passive");
        assert!(verdict.h1_obstruction < LOOSE_TOL);
    }

    #[test]
    fn test_evaluate_transformer() {
        let abcd = ideal_transformer(2.0);
        let verdict = evaluate_two_port(&abcd, 50.0);
        assert!(verdict.is_reciprocal, "Transformer is reciprocal");
    }

    // ---- 13. L-section tests ----

    #[test]
    fn test_l_section_composition() {
        let z = Complex::new(50.0, 25.0);
        let y = Complex::new(0.01, -0.005);
        let l1 = l_section_series_shunt(z, y);
        let l2 = l_section_shunt_series(y, z);
        // Both should be reciprocal
        assert!(reciprocity_check_abcd(&l1) < LOOSE_TOL);
        assert!(reciprocity_check_abcd(&l2) < LOOSE_TOL);
    }

    // ---- 14. Complex network cascade ----

    #[test]
    fn test_complex_cascade_network() {
        // Build: series 50 ohm + shunt 0.02 S + transformer 2:1
        let ports = vec![
            series_element(Complex::new(50.0, 0.0)),
            shunt_element(Complex::new(0.02, 0.0)),
            ideal_transformer(2.0),
        ];
        let total = cascade_chain(&ports);
        let det = total.determinant();
        // Product of reciprocal networks is reciprocal
        assert!(
            (det.re - 1.0).abs() < LOOSE_TOL,
            "Cascade of reciprocal networks is reciprocal: det = {:?}",
            det
        );
    }

    // ---- 15. Z-parameter reciprocity ----

    #[test]
    fn test_z_params_non_reciprocal() {
        // Non-reciprocal Z-params: Z12 != Z21
        let z = TwoPortZ::new(
            Complex::new(100.0, 0.0),
            Complex::new(50.0, 0.0),
            Complex::new(60.0, 0.0), // Z21 != Z12
            Complex::new(100.0, 0.0),
        );
        let err = reciprocity_check_z(&z);
        assert!((err - 10.0).abs() < TOL, "Non-reciprocal: |Z12 - Z21| = 10");
    }

    // ---- 16. Identity element test ----

    #[test]
    fn test_identity_is_identity() {
        let id = TwoPortABCD::identity();
        let z = Complex::new(75.0, -25.0);
        let ser = series_element(z);

        let left = cascade(&id, &ser);
        let right = cascade(&ser, &id);

        // I * M = M = M * I
        assert!((left.a.re - ser.a.re).abs() < TOL);
        assert!((left.b.re - ser.b.re).abs() < TOL);
        assert!((right.a.re - ser.a.re).abs() < TOL);
        assert!((right.b.re - ser.b.re).abs() < TOL);
    }

    // ---- 17. Passivity violation detection ----

    #[test]
    fn test_passivity_violation() {
        // Active network: |S21| > 1 (amplifier)
        let s = TwoPortS::new(
            Complex::new(0.1, 0.0),
            Complex::zero(),
            Complex::new(2.0, 0.0), // Gain > 1
            Complex::new(0.2, 0.0),
        );
        let margin = passivity_check_s(&s);
        // |S11|^2 + |S21|^2 = 0.01 + 4 = 4.01 > 1
        assert!(margin > 3.0, "Active amplifier violates passivity");
    }

    // ---- 18. S-parameter matched load ----

    #[test]
    fn test_s_params_matched() {
        // Perfectly matched through: S11=0, S22=0, S21=1, S12=1
        let s = TwoPortS::new(
            Complex::zero(),
            Complex::one(),
            Complex::one(),
            Complex::zero(),
        );
        let il = insertion_loss(&s);
        let rl = return_loss(&s);
        assert!(il.abs() < TOL, "No insertion loss");
        assert!(rl.is_infinite() || rl > 100.0, "Infinite return loss");
    }

    // ---- 19. Determinant preservation under cascade ----

    #[test]
    fn test_determinant_cascade() {
        let s1 = series_element(Complex::new(10.0, 5.0));
        let s2 = shunt_element(Complex::new(0.01, -0.002));
        let cascade_net = cascade(&s1, &s2);

        let det1 = s1.determinant();
        let det2 = s2.determinant();
        let det_cascade = cascade_net.determinant();
        let det_product = det1.mul(&det2);

        // det(M1 * M2) = det(M1) * det(M2)
        assert!((det_cascade.re - det_product.re).abs() < LOOSE_TOL);
        assert!((det_cascade.im - det_product.im).abs() < LOOSE_TOL);
    }

    // ---- 20. Full verdict passivity and reciprocity ----

    #[test]
    fn test_full_verdict_passive_reciprocal() {
        let t = t_network(
            Complex::new(30.0, 10.0),
            Complex::new(50.0, 0.0),
            Complex::new(30.0, -10.0),
        );
        let verdict = evaluate_two_port(&t, 50.0);
        assert!(verdict.is_reciprocal, "T-network is reciprocal");
        assert!(verdict.is_passive, "Passive T-network is passive");
        assert!(verdict.insertion_loss_db >= 0.0, "Insertion loss >= 0");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l055_3__two_port_networks.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__two_port_networks.rs bytes=26044 sha256=fced6714dc1c89cacbe32834fb996ba510b5d0b633bd4bc40397e64e93905105


#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Complex {
    pub re: f64,
    pub im: f64,
}

impl Complex {
    pub fn new(re: f64, im: f64) -> Self {
        Self { re, im }
    }

    pub fn real(x: f64) -> Self {
        Self { re: x, im: 0.0 }
    }

    pub fn zero() -> Self {
        Self { re: 0.0, im: 0.0 }
    }

    pub fn one() -> Self {
        Self { re: 1.0, im: 0.0 }
    }

    pub fn i() -> Self {
        Self { re: 0.0, im: 1.0 }
    }

    pub fn mag(&self) -> f64 {
        (self.re * self.re + self.im * self.im).sqrt()
    }

    pub fn phase(&self) -> f64 {
        self.im.atan2(self.re)
    }

    pub fn norm_sq(&self) -> f64 {
        self.re * self.re + self.im * self.im
    }

    pub fn conj(&self) -> Self {
        Self {
            re: self.re,
            im: -self.im,
        }
    }

    pub fn add(&self, other: &Self) -> Self {
        Self {
            re: self.re + other.re,
            im: self.im + other.im,
        }
    }

    pub fn sub(&self, other: &Self) -> Self {
        Self {
            re: self.re - other.re,
            im: self.im - other.im,
        }
    }

    pub fn mul(&self, other: &Self) -> Self {
        Self {
            re: self.re * other.re - self.im * other.im,
            im: self.re * other.im + self.im * other.re,
        }
    }

    pub fn div(&self, other: &Self) -> Self {
        let d = other.norm_sq();
        if d < 1e-300 {
            return Self::zero();
        }
        Self {
            re: (self.re * other.re + self.im * other.im) / d,
            im: (self.im * other.re - self.re * other.im) / d,
        }
    }

    pub fn scale(&self, s: f64) -> Self {
        Self {
            re: self.re * s,
            im: self.im * s,
        }
    }

    pub fn inv(&self) -> Self {
        Self::one().div(self)
    }

    pub fn cosh(&self) -> Self {
        let cosh_re = self.re.cosh();
        let sinh_re = self.re.sinh();
        let cos_im = self.im.cos();
        let sin_im = self.im.sin();
        Self::new(cosh_re * cos_im, sinh_re * sin_im)
    }

    pub fn sinh(&self) -> Self {
        let cosh_re = self.re.cosh();
        let sinh_re = self.re.sinh();
        let cos_im = self.im.cos();
        let sin_im = self.im.sin();
        Self::new(sinh_re * cos_im, cosh_re * sin_im)
    }
}

#[derive(Debug, Clone)]
pub struct TwoPortABCD {
    pub a: Complex,
    pub b: Complex,
    pub c: Complex,
    pub d: Complex,
}

impl TwoPortABCD {
    pub fn new(a: Complex, b: Complex, c: Complex, d: Complex) -> Self {
        Self { a, b, c, d }
    }

    pub fn identity() -> Self {
        Self {
            a: Complex::one(),
            b: Complex::zero(),
            c: Complex::zero(),
            d: Complex::one(),
        }
    }

    pub fn determinant(&self) -> Complex {
        self.a.mul(&self.d).sub(&self.b.mul(&self.c))
    }
}

#[derive(Debug, Clone)]
pub struct TwoPortZ {
    pub z11: Complex,
    pub z12: Complex,
    pub z21: Complex,
    pub z22: Complex,
}

impl TwoPortZ {
    pub fn new(z11: Complex, z12: Complex, z21: Complex, z22: Complex) -> Self {
        Self { z11, z12, z21, z22 }
    }

    pub fn determinant(&self) -> Complex {
        self.z11.mul(&self.z22).sub(&self.z12.mul(&self.z21))
    }
}

#[derive(Debug, Clone)]
pub struct TwoPortS {
    pub s11: Complex,
    pub s12: Complex,
    pub s21: Complex,
    pub s22: Complex,
}

impl TwoPortS {
    pub fn new(s11: Complex, s12: Complex, s21: Complex, s22: Complex) -> Self {
        Self { s11, s12, s21, s22 }
    }
}

#[derive(Debug, Clone)]
pub struct TwoPortVerdict {
    pub h1_obstruction: f64,
    pub reciprocity_error: f64,
    pub passivity_margin: f64,
    pub insertion_loss_db: f64,
    pub return_loss_db: f64,
    pub is_reciprocal: bool,
    pub is_passive: bool,
}

pub fn series_element(z: Complex) -> TwoPortABCD {
    TwoPortABCD {
        a: Complex::one(),
        b: z,
        c: Complex::zero(),
        d: Complex::one(),
    }
}

pub fn shunt_element(y: Complex) -> TwoPortABCD {
    TwoPortABCD {
        a: Complex::one(),
        b: Complex::zero(),
        c: y,
        d: Complex::one(),
    }
}

pub fn ideal_transformer(n: f64) -> TwoPortABCD {
    TwoPortABCD {
        a: Complex::real(n),
        b: Complex::zero(),
        c: Complex::zero(),
        d: Complex::real(1.0 / n),
    }
}

pub fn transmission_line(z0: f64, gamma_l: Complex) -> TwoPortABCD {
    let cosh_gl = gamma_l.cosh();
    let sinh_gl = gamma_l.sinh();
    TwoPortABCD {
        a: cosh_gl,
        b: sinh_gl.scale(z0),
        c: sinh_gl.scale(1.0 / z0),
        d: cosh_gl,
    }
}

pub fn cascade(a: &TwoPortABCD, b: &TwoPortABCD) -> TwoPortABCD {
    TwoPortABCD {
        a: a.a.mul(&b.a).add(&a.b.mul(&b.c)),
        b: a.a.mul(&b.b).add(&a.b.mul(&b.d)),
        c: a.c.mul(&b.a).add(&a.d.mul(&b.c)),
        d: a.c.mul(&b.b).add(&a.d.mul(&b.d)),
    }
}

pub fn cascade_chain(ports: &[TwoPortABCD]) -> TwoPortABCD {
    let mut result = TwoPortABCD::identity();
    {
        let mut __iter = ports.into_iter();
        loop {
            match __iter.next() {
                Some(port) => {
                    result = cascade(&result, port);
                }
                None => break,
            }
        }
    }
    result
}

pub fn abcd_to_z(abcd: &TwoPortABCD) -> TwoPortZ {
    let det = abcd.determinant();
    TwoPortZ {
        z11: abcd.a.div(&abcd.c),
        z12: det.div(&abcd.c),
        z21: Complex::one().div(&abcd.c),
        z22: abcd.d.div(&abcd.c),
    }
}

pub fn z_to_abcd(z: &TwoPortZ) -> TwoPortABCD {
    let det = z.determinant();
    TwoPortABCD {
        a: z.z11.div(&z.z21),
        b: det.div(&z.z21),
        c: Complex::one().div(&z.z21),
        d: z.z22.div(&z.z21),
    }
}

pub fn abcd_to_s(abcd: &TwoPortABCD, z0: f64) -> TwoPortS {
    let z0c = Complex::real(z0);
    let z0_inv = Complex::real(1.0 / z0);
    let two = Complex::real(2.0);

    let b_over_z0 = abcd.b.mul(&z0_inv);
    let c_times_z0 = abcd.c.mul(&z0c);
    let det = abcd.determinant();

    let denom = abcd.a.add(&b_over_z0).add(&c_times_z0).add(&abcd.d);

    let s11_num = abcd.a.add(&b_over_z0).sub(&c_times_z0).sub(&abcd.d);
    let s11 = s11_num.div(&denom);

    let s12 = two.mul(&det).div(&denom);

    let s21 = two.div(&denom);

    let s22_num = abcd
        .a
        .scale(-1.0)
        .add(&b_over_z0)
        .sub(&c_times_z0)
        .add(&abcd.d);
    let s22 = s22_num.div(&denom);

    TwoPortS { s11, s12, s21, s22 }
}

pub fn s_to_abcd(s: &TwoPortS, z0: f64) -> TwoPortABCD {
    let one = Complex::one();
    let two = Complex::real(2.0);
    let z0c = Complex::real(z0);

    let one_plus_s11 = one.add(&s.s11);
    let one_minus_s11 = one.sub(&s.s11);
    let one_plus_s22 = one.add(&s.s22);
    let one_minus_s22 = one.sub(&s.s22);

    let s12_s21 = s.s12.mul(&s.s21);

    let denom = two.mul(&s.s21);

    let a_num = one_plus_s11.mul(&one_minus_s22).add(&s12_s21);
    let a = a_num.div(&denom);

    let b_num = one_plus_s11.mul(&one_plus_s22).sub(&s12_s21);
    let b = z0c.mul(&b_num).div(&denom);

    let c_num = one_minus_s11.mul(&one_minus_s22).sub(&s12_s21);
    let c_denom = two.mul(&z0c).mul(&s.s21);
    let c = c_num.div(&c_denom);

    let d_num = one_minus_s11.mul(&one_plus_s22).add(&s12_s21);
    let d = d_num.div(&denom);

    TwoPortABCD { a, b, c, d }
}

pub fn reciprocity_check_abcd(abcd: &TwoPortABCD) -> f64 {
    let det = abcd.determinant();
    let one = Complex::one();
    det.sub(&one).mag()
}

pub fn reciprocity_check_z(z: &TwoPortZ) -> f64 {
    z.z12.sub(&z.z21).mag()
}

pub fn passivity_check_s(s: &TwoPortS) -> f64 {
    let sum1 = s.s11.norm_sq() + s.s21.norm_sq();
    let sum2 = s.s22.norm_sq() + s.s12.norm_sq();
    let excess1 = (sum1 - 1.0).max(0.0);
    let excess2 = (sum2 - 1.0).max(0.0);
    excess1.max(excess2)
}

pub fn insertion_loss(s: &TwoPortS) -> f64 {
    let s21_mag = s.s21.mag();
    if s21_mag < 1e-300 {
        return f64::INFINITY;
    }
    -20.0 * s21_mag.log10()
}

pub fn return_loss(s: &TwoPortS) -> f64 {
    let s11_mag = s.s11.mag();
    if s11_mag < 1e-300 {
        return f64::INFINITY;
    }
    -20.0 * s11_mag.log10()
}

pub fn evaluate_two_port(abcd: &TwoPortABCD, z0: f64) -> TwoPortVerdict {
    let s = abcd_to_s(abcd, z0);
    let reciprocity_error = reciprocity_check_abcd(abcd);
    let passivity_margin = passivity_check_s(&s);
    let il = insertion_loss(&s);
    let rl = return_loss(&s);

    let h1_obstruction = reciprocity_error;

    let is_reciprocal = reciprocity_error < 1e-6;
    let is_passive = passivity_margin < 1e-10;

    TwoPortVerdict {
        h1_obstruction,
        reciprocity_error,
        passivity_margin,
        insertion_loss_db: il,
        return_loss_db: rl,
        is_reciprocal,
        is_passive,
    }
}

pub fn pi_network(y1: Complex, y2: Complex, y3: Complex) -> TwoPortABCD {
    let z2 = Complex::one().div(&y2);
    let sh1 = shunt_element(y1);
    let ser = series_element(z2);
    let sh3 = shunt_element(y3);
    cascade_chain(&[sh1, ser, sh3])
}

pub fn t_network(z1: Complex, z2: Complex, z3: Complex) -> TwoPortABCD {
    let y2 = Complex::one().div(&z2);
    let ser1 = series_element(z1);
    let sh = shunt_element(y2);
    let ser3 = series_element(z3);
    cascade_chain(&[ser1, sh, ser3])
}

pub fn l_section_series_shunt(z_series: Complex, y_shunt: Complex) -> TwoPortABCD {
    cascade(&series_element(z_series), &shunt_element(y_shunt))
}

pub fn l_section_shunt_series(y_shunt: Complex, z_series: Complex) -> TwoPortABCD {
    cascade(&shunt_element(y_shunt), &series_element(z_series))
}

pub fn gyrator(r: f64) -> TwoPortABCD {
    TwoPortABCD {
        a: Complex::zero(),
        b: Complex::real(-r),
        c: Complex::real(1.0 / r),
        d: Complex::zero(),
    }
}

pub fn quarter_wave_transformer(z_c: f64) -> TwoPortABCD {
    let j = Complex::i();
    TwoPortABCD {
        a: Complex::zero(),
        b: j.scale(z_c),
        c: j.scale(1.0 / z_c),
        d: Complex::zero(),
    }
}

pub fn vswr(gamma: &Complex) -> f64 {
    let rho = gamma.mag();
    if rho >= 1.0 {
        return f64::INFINITY;
    }
    (1.0 + rho) / (1.0 - rho)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::f64::consts::PI;

    const TOL: f64 = 1e-10;
    const LOOSE_TOL: f64 = 1e-6;

    #[test]
    fn test_complex_mag_phase() {
        let z = Complex::new(3.0, 4.0);
        assert!((z.mag() - 5.0).abs() < TOL, "|(3+4i)| = 5");
        let z2 = Complex::new(1.0, 1.0);
        assert!((z2.phase() - PI / 4.0).abs() < TOL, "arg(1+i) = pi/4");
    }

    #[test]
    fn test_complex_add_sub() {
        let a = Complex::new(1.0, 2.0);
        let b = Complex::new(3.0, 4.0);
        let sum = a.add(&b);
        assert!((sum.re - 4.0).abs() < TOL && (sum.im - 6.0).abs() < TOL);
        let diff = a.sub(&b);
        assert!((diff.re + 2.0).abs() < TOL && (diff.im + 2.0).abs() < TOL);
    }

    #[test]
    fn test_complex_mul() {
        let a = Complex::new(1.0, 2.0);
        let b = Complex::new(3.0, 4.0);
        let prod = a.mul(&b); // (1+2i)(3+4i) = 3 + 4i + 6i + 8i^2 = -5 + 10i
        assert!((prod.re - (-5.0)).abs() < TOL);
        assert!((prod.im - 10.0).abs() < TOL);
    }

    #[test]
    fn test_complex_div() {
        let a = Complex::new(1.0, 0.0);
        let b = Complex::new(0.0, 1.0);
        let quot = a.div(&b); // 1/i = -i
        assert!(quot.re.abs() < TOL);
        assert!((quot.im + 1.0).abs() < TOL);
    }

    #[test]
    fn test_complex_inv() {
        let z = Complex::new(3.0, 4.0);
        let zi = z.inv();
        let prod = z.mul(&zi);
        assert!((prod.re - 1.0).abs() < TOL);
        assert!(prod.im.abs() < TOL);
    }

    #[test]
    fn test_complex_cosh_sinh() {
        let zero = Complex::zero();
        let ch = zero.cosh();
        let sh = zero.sinh();
        assert!((ch.re - 1.0).abs() < TOL && ch.im.abs() < TOL);
        assert!(sh.re.abs() < TOL && sh.im.abs() < TOL);

        let i_pi_2 = Complex::new(0.0, PI / 2.0);
        let ch2 = i_pi_2.cosh();
        assert!(ch2.re.abs() < TOL, "cosh(i*pi/2) = cos(pi/2) = 0");
    }

    #[test]
    fn test_series_element() {
        let z = Complex::new(50.0, 0.0);
        let abcd = series_element(z);
        assert!((abcd.a.re - 1.0).abs() < TOL && abcd.a.im.abs() < TOL);
        assert!((abcd.b.re - 50.0).abs() < TOL && abcd.b.im.abs() < TOL);
        assert!(abcd.c.re.abs() < TOL && abcd.c.im.abs() < TOL);
        assert!((abcd.d.re - 1.0).abs() < TOL && abcd.d.im.abs() < TOL);
    }

    #[test]
    fn test_shunt_element() {
        let y = Complex::new(0.02, 0.0); // 1/50 ohms
        let abcd = shunt_element(y);
        assert!((abcd.a.re - 1.0).abs() < TOL);
        assert!(abcd.b.re.abs() < TOL);
        assert!((abcd.c.re - 0.02).abs() < TOL);
        assert!((abcd.d.re - 1.0).abs() < TOL);
    }

    #[test]
    fn test_ideal_transformer() {
        let n = 2.0;
        let abcd = ideal_transformer(n);
        assert!((abcd.a.re - 2.0).abs() < TOL);
        assert!(abcd.b.re.abs() < TOL);
        assert!(abcd.c.re.abs() < TOL);
        assert!((abcd.d.re - 0.5).abs() < TOL);
        let det = abcd.determinant();
        assert!((det.re - 1.0).abs() < TOL);
    }

    #[test]
    fn test_transmission_line_short() {
        let z0 = 50.0;
        let gamma_l = Complex::new(0.001, 0.001);
        let abcd = transmission_line(z0, gamma_l);
        assert!((abcd.a.re - 1.0).abs() < 0.01);
        assert!((abcd.d.re - 1.0).abs() < 0.01);
    }

    #[test]
    fn test_cascade_identity() {
        let id = TwoPortABCD::identity();
        let z = Complex::new(100.0, 0.0);
        let ser = series_element(z);
        let result = cascade(&id, &ser);
        assert!((result.a.re - 1.0).abs() < TOL);
        assert!((result.b.re - 100.0).abs() < TOL);
    }

    #[test]
    fn test_cascade_associativity() {
        let z1 = Complex::new(10.0, 0.0);
        let z2 = Complex::new(20.0, 0.0);
        let z3 = Complex::new(30.0, 0.0);
        let s1 = series_element(z1);
        let s2 = series_element(z2);
        let s3 = series_element(z3);

        let left = cascade(&cascade(&s1, &s2), &s3);
        let right = cascade(&s1, &cascade(&s2, &s3));

        assert!((left.a.re - right.a.re).abs() < TOL);
        assert!((left.b.re - right.b.re).abs() < TOL);
        assert!((left.c.re - right.c.re).abs() < TOL);
        assert!((left.d.re - right.d.re).abs() < TOL);
    }

    #[test]
    fn test_cascade_chain() {
        let z = Complex::new(10.0, 0.0);
        let s1 = series_element(z);
        let s2 = series_element(z);
        let s3 = series_element(z);
        let result = cascade_chain(&[s1, s2, s3]);
        assert!((result.a.re - 1.0).abs() < TOL);
        assert!((result.b.re - 30.0).abs() < TOL);
        assert!(result.c.re.abs() < TOL);
        assert!((result.d.re - 1.0).abs() < TOL);
    }

    #[test]
    fn test_abcd_to_z_roundtrip() {
        let y = Complex::new(0.01, 0.0);
        let abcd = shunt_element(y);
        let z = abcd_to_z(&abcd);
        let abcd2 = z_to_abcd(&z);
        assert!((abcd.a.re - abcd2.a.re).abs() < LOOSE_TOL);
        assert!((abcd.b.re - abcd2.b.re).abs() < LOOSE_TOL);
        assert!((abcd.c.re - abcd2.c.re).abs() < LOOSE_TOL);
        assert!((abcd.d.re - abcd2.d.re).abs() < LOOSE_TOL);
    }

    #[test]
    fn test_abcd_s_roundtrip() {
        let z = Complex::new(50.0, 0.0);
        let abcd = series_element(z);
        let z0 = 50.0;
        let s = abcd_to_s(&abcd, z0);
        let abcd2 = s_to_abcd(&s, z0);
        assert!((abcd.a.re - abcd2.a.re).abs() < LOOSE_TOL);
        assert!((abcd.b.re - abcd2.b.re).abs() < LOOSE_TOL);
        assert!((abcd.c.re - abcd2.c.re).abs() < LOOSE_TOL);
        assert!((abcd.d.re - abcd2.d.re).abs() < LOOSE_TOL);
    }

    #[test]
    fn test_reciprocity_series() {
        let z = Complex::new(100.0, 50.0);
        let abcd = series_element(z);
        let err = reciprocity_check_abcd(&abcd);
        assert!(err < TOL, "Series element is reciprocal");
    }

    #[test]
    fn test_reciprocity_shunt() {
        let y = Complex::new(0.01, 0.005);
        let abcd = shunt_element(y);
        let err = reciprocity_check_abcd(&abcd);
        assert!(err < TOL, "Shunt element is reciprocal");
    }

    #[test]
    fn test_reciprocity_transformer() {
        let abcd = ideal_transformer(3.0);
        let err = reciprocity_check_abcd(&abcd);
        assert!(err < TOL, "Ideal transformer is reciprocal");
    }

    #[test]
    fn test_reciprocity_z_params() {
        let z = TwoPortZ::new(
            Complex::new(100.0, 0.0),
            Complex::new(50.0, 10.0),
            Complex::new(50.0, 10.0), // Z21 = Z12
            Complex::new(100.0, 0.0),
        );
        let err = reciprocity_check_z(&z);
        assert!(err < TOL, "Reciprocal Z-params have Z12 = Z21");
    }

    #[test]
    fn test_passivity_lossless_matched() {
        let s = TwoPortS::new(
            Complex::zero(),
            Complex::zero(),
            Complex::one(),
            Complex::zero(),
        );
        let margin = passivity_check_s(&s);
        assert!(margin < TOL, "Lossless matched is passive");
    }

    #[test]
    fn test_passivity_lossy() {
        let s = TwoPortS::new(
            Complex::new(0.1, 0.0),
            Complex::zero(),
            Complex::new(0.9, 0.0),
            Complex::new(0.1, 0.0),
        );
        let margin = passivity_check_s(&s);
        assert!(margin < TOL, "Lossy network is passive");
    }

    #[test]
    fn test_insertion_loss_lossless() {
        let s = TwoPortS::new(
            Complex::zero(),
            Complex::zero(),
            Complex::one(),
            Complex::zero(),
        );
        let il = insertion_loss(&s);
        assert!(il.abs() < TOL, "Lossless: insertion loss = 0 dB");
    }

    #[test]
    fn test_insertion_loss_3db() {
        let s21_mag = 1.0 / 2.0_f64.sqrt();
        let s = TwoPortS::new(
            Complex::zero(),
            Complex::zero(),
            Complex::new(s21_mag, 0.0),
            Complex::zero(),
        );
        let il = insertion_loss(&s);
        assert!((il - 3.0103).abs() < 0.01, "3 dB insertion loss");
    }

    #[test]
    fn test_return_loss() {
        let s = TwoPortS::new(
            Complex::new(0.1, 0.0),
            Complex::zero(),
            Complex::one(),
            Complex::zero(),
        );
        let rl = return_loss(&s);
        assert!(
            (rl - 20.0).abs() < 0.01,
            "Return loss = 20 dB for |S11| = 0.1"
        );
    }

    #[test]
    fn test_t_network() {
        let z = Complex::new(10.0, 0.0);
        let t = t_network(z, z, z);
        let det = t.determinant();
        assert!((det.re - 1.0).abs() < LOOSE_TOL, "T-network is reciprocal");
    }

    #[test]
    fn test_pi_network() {
        let y = Complex::new(0.1, 0.0);
        let pi = pi_network(y, y, y);
        let det = pi.determinant();
        assert!((det.re - 1.0).abs() < LOOSE_TOL, "Pi-network is reciprocal");
    }

    #[test]
    fn test_quarter_wave_transformer() {
        let z_c = 70.71; // sqrt(50 * 100)
        let qwt = quarter_wave_transformer(z_c);
        let det = qwt.determinant();
        assert!(
            (det.re - 1.0).abs() < LOOSE_TOL,
            "Quarter-wave transformer is reciprocal"
        );
        assert!(qwt.a.re.abs() < TOL && qwt.d.re.abs() < TOL);
    }

    #[test]
    fn test_gyrator_properties() {
        let r = 100.0;
        let g = gyrator(r);
        assert!(g.a.re.abs() < TOL);
        assert!((g.b.re - (-100.0)).abs() < TOL);
        assert!((g.c.re - 0.01).abs() < TOL);
        assert!(g.d.re.abs() < TOL);
        let det = g.determinant();
        assert!((det.re - 1.0).abs() < TOL, "Gyrator det = 1");
    }

    #[test]
    fn test_vswr_perfect_match() {
        let gamma = Complex::zero();
        let v = vswr(&gamma);
        assert!((v - 1.0).abs() < TOL, "Perfect match: VSWR = 1");
    }

    #[test]
    fn test_vswr_typical() {
        let gamma = Complex::new(0.2, 0.0);
        let v = vswr(&gamma);
        assert!((v - 1.5).abs() < TOL, "VSWR = 1.5 for |Gamma| = 0.2");
    }

    #[test]
    fn test_transmission_line_quarter_wave() {
        let z0 = 50.0;
        let gamma_l = Complex::new(0.0, PI / 2.0);
        let abcd = transmission_line(z0, gamma_l);
        assert!(abcd.a.re.abs() < LOOSE_TOL, "A = 0 for quarter-wave");
        assert!(abcd.d.re.abs() < LOOSE_TOL, "D = 0 for quarter-wave");
    }

    #[test]
    fn test_transmission_line_half_wave() {
        let z0 = 50.0;
        let gamma_l = Complex::new(0.0, PI);
        let abcd = transmission_line(z0, gamma_l);
        assert!(
            (abcd.a.re - (-1.0)).abs() < LOOSE_TOL,
            "A = -1 for half-wave"
        );
        assert!(
            (abcd.d.re - (-1.0)).abs() < LOOSE_TOL,
            "D = -1 for half-wave"
        );
        assert!(abcd.b.re.abs() < LOOSE_TOL && abcd.b.im.abs() < LOOSE_TOL);
    }

    #[test]
    fn test_evaluate_series_resistor() {
        let z = Complex::new(50.0, 0.0);
        let abcd = series_element(z);
        let verdict = evaluate_two_port(&abcd, 50.0);
        assert!(verdict.is_reciprocal, "Series resistor is reciprocal");
        assert!(verdict.is_passive, "Series resistor is passive");
        assert!(verdict.h1_obstruction < LOOSE_TOL);
    }

    #[test]
    fn test_evaluate_transformer() {
        let abcd = ideal_transformer(2.0);
        let verdict = evaluate_two_port(&abcd, 50.0);
        assert!(verdict.is_reciprocal, "Transformer is reciprocal");
    }

    #[test]
    fn test_l_section_composition() {
        let z = Complex::new(50.0, 25.0);
        let y = Complex::new(0.01, -0.005);
        let l1 = l_section_series_shunt(z, y);
        let l2 = l_section_shunt_series(y, z);
        assert!(reciprocity_check_abcd(&l1) < LOOSE_TOL);
        assert!(reciprocity_check_abcd(&l2) < LOOSE_TOL);
    }

    #[test]
    fn test_complex_cascade_network() {
        let ports = vec![
            series_element(Complex::new(50.0, 0.0)),
            shunt_element(Complex::new(0.02, 0.0)),
            ideal_transformer(2.0),
        ];
        let total = cascade_chain(&ports);
        let det = total.determinant();
        assert!(
            (det.re - 1.0).abs() < LOOSE_TOL,
            "Cascade of reciprocal networks is reciprocal: det = {:?}",
            det
        );
    }

    #[test]
    fn test_z_params_non_reciprocal() {
        let z = TwoPortZ::new(
            Complex::new(100.0, 0.0),
            Complex::new(50.0, 0.0),
            Complex::new(60.0, 0.0), // Z21 != Z12
            Complex::new(100.0, 0.0),
        );
        let err = reciprocity_check_z(&z);
        assert!((err - 10.0).abs() < TOL, "Non-reciprocal: |Z12 - Z21| = 10");
    }

    #[test]
    fn test_identity_is_identity() {
        let id = TwoPortABCD::identity();
        let z = Complex::new(75.0, -25.0);
        let ser = series_element(z);

        let left = cascade(&id, &ser);
        let right = cascade(&ser, &id);

        assert!((left.a.re - ser.a.re).abs() < TOL);
        assert!((left.b.re - ser.b.re).abs() < TOL);
        assert!((right.a.re - ser.a.re).abs() < TOL);
        assert!((right.b.re - ser.b.re).abs() < TOL);
    }

    #[test]
    fn test_passivity_violation() {
        let s = TwoPortS::new(
            Complex::new(0.1, 0.0),
            Complex::zero(),
            Complex::new(2.0, 0.0), // Gain > 1
            Complex::new(0.2, 0.0),
        );
        let margin = passivity_check_s(&s);
        assert!(margin > 3.0, "Active amplifier violates passivity");
    }

    #[test]
    fn test_s_params_matched() {
        let s = TwoPortS::new(
            Complex::zero(),
            Complex::one(),
            Complex::one(),
            Complex::zero(),
        );
        let il = insertion_loss(&s);
        let rl = return_loss(&s);
        assert!(il.abs() < TOL, "No insertion loss");
        assert!(rl.is_infinite() || rl > 100.0, "Infinite return loss");
    }

    #[test]
    fn test_determinant_cascade() {
        let s1 = series_element(Complex::new(10.0, 5.0));
        let s2 = shunt_element(Complex::new(0.01, -0.002));
        let cascade_net = cascade(&s1, &s2);

        let det1 = s1.determinant();
        let det2 = s2.determinant();
        let det_cascade = cascade_net.determinant();
        let det_product = det1.mul(&det2);

        assert!((det_cascade.re - det_product.re).abs() < LOOSE_TOL);
        assert!((det_cascade.im - det_product.im).abs() < LOOSE_TOL);
    }

    #[test]
    fn test_full_verdict_passive_reciprocal() {
        let t = t_network(
            Complex::new(30.0, 10.0),
            Complex::new(50.0, 0.0),
            Complex::new(30.0, -10.0),
        );
        let verdict = evaluate_two_port(&t, 50.0);
        assert!(verdict.is_reciprocal, "T-network is reciprocal");
        assert!(verdict.is_passive, "Passive T-network is passive");
        assert!(verdict.insertion_loss_db >= 0.0, "Insertion loss >= 0");
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__two_port_networks.rs
