
use num_complex::Complex64;
use serde::{Deserialize, Serialize};
use std::f64::consts::{FRAC_1_SQRT_2, PI};

pub const ZERO: Complex64 = Complex64::new(0.0, 0.0);

pub const ONE: Complex64 = Complex64::new(1.0, 0.0);

pub const I: Complex64 = Complex64::new(0.0, 1.0);

pub fn inv_sqrt2() -> Complex64 {
    Complex64::new(FRAC_1_SQRT_2, 0.0)
}

pub fn exp_i(theta: f64) -> Complex64 {
    Complex64::from_polar(1.0, theta)
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct QubitState {
    pub alpha: (f64, f64),
    pub beta: (f64, f64),
}

impl QubitState {
    pub fn zero() -> Self {
        Self {
            alpha: (1.0, 0.0),
            beta: (0.0, 0.0),
        }
    }

    pub fn one() -> Self {
        Self {
            alpha: (0.0, 0.0),
            beta: (1.0, 0.0),
        }
    }

    pub fn plus() -> Self {
        Self {
            alpha: (FRAC_1_SQRT_2, 0.0),
            beta: (FRAC_1_SQRT_2, 0.0),
        }
    }

    pub fn minus() -> Self {
        Self {
            alpha: (FRAC_1_SQRT_2, 0.0),
            beta: (-FRAC_1_SQRT_2, 0.0),
        }
    }

    pub fn from_amplitudes(alpha: Complex64, beta: Complex64) -> Self {
        let norm_sq = alpha.norm_sqr() + beta.norm_sqr();
        let factor = norm_sq.sqrt().recip();
        Self {
            alpha: (alpha.re * factor, alpha.im * factor),
            beta: (beta.re * factor, beta.im * factor),
        }
    }

    pub fn alpha_c64(&self) -> Complex64 {
        Complex64::new(self.alpha.0, self.alpha.1)
    }

    pub fn beta_c64(&self) -> Complex64 {
        Complex64::new(self.beta.0, self.beta.1)
    }

    pub fn as_vec(&self) -> [Complex64; 2] {
        [self.alpha_c64(), self.beta_c64()]
    }

    pub fn is_normalized(&self, tol: f64) -> bool {
        let norm_sq = self.alpha_c64().norm_sqr() + self.beta_c64().norm_sqr();
        (norm_sq - 1.0).abs() < tol
    }

    pub fn prob_zero(&self) -> f64 {
        self.alpha_c64().norm_sqr()
    }

    pub fn prob_one(&self) -> f64 {
        self.beta_c64().norm_sqr()
    }

    pub fn inner(&self, other: &QubitState) -> Complex64 {
        self.alpha_c64().conj() * other.alpha_c64() + self.beta_c64().conj() * other.beta_c64()
    }

    pub fn fidelity(&self, other: &QubitState) -> f64 {
        self.inner(other).norm_sqr()
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct QuantumRegister {
    pub n_qubits: usize,
    pub amplitudes: Vec<(f64, f64)>,
}

impl QuantumRegister {
    pub fn zero_state(n_qubits: usize) -> Self {
        let dim = 1 << n_qubits;
        let amplitudes = (0..dim)
            .map(|i| if i == 0 { (1.0, 0.0) } else { (0.0, 0.0) })
            .collect();
        Self {
            n_qubits,
            amplitudes,
        }
    }

    pub fn basis_state(n_qubits: usize, index: usize) -> Self {
        let dim = 1 << n_qubits;
        let amplitudes = (0..dim)
            .map(|i| if i == index { (1.0, 0.0) } else { (0.0, 0.0) })
            .collect();
        Self {
            n_qubits,
            amplitudes,
        }
    }

    pub fn dimension(&self) -> usize {
        1 << self.n_qubits
    }

    pub fn get(&self, i: usize) -> Complex64 {
        self.amplitudes
            .get(i)
            .map(|&(re, im)| Complex64::new(re, im))
            .unwrap_or(ZERO)
    }

    pub fn set(&mut self, i: usize, val: Complex64) {
        self.amplitudes
            .get_mut(i)
            .map(|amp| *amp = (val.re, val.im));
    }

    pub fn is_normalized(&self, tol: f64) -> bool {
        let norm_sq: f64 = self
            .amplitudes
            .iter()
            .map(|&(re, im)| re * re + im * im)
            .sum();
        (norm_sq - 1.0).abs() < tol
    }

    pub fn prob(&self, i: usize) -> f64 {
        let amp = self.get(i);
        amp.norm_sqr()
    }

    pub fn probabilities(&self) -> Vec<f64> {
        self.amplitudes
            .iter()
            .map(|&(re, im)| re * re + im * im)
            .collect()
    }

    pub fn measure(&self) -> (usize, QuantumRegister) {
        let probs = self.probabilities();
        let (outcome, _) =
            probs
                .iter()
                .enumerate()
                .fold((0, 0.0_f64), |(max_i, max_p), (i, &p)| {
                    if p > max_p {
                        (i, p)
                    } else {
                        (max_i, max_p)
                    }
                });
        (
            outcome,
            QuantumRegister::basis_state(self.n_qubits, outcome),
        )
    }

    pub fn inner(&self, other: &QuantumRegister) -> Complex64 {
        self.amplitudes
            .iter()
            .zip(other.amplitudes.iter())
            .map(|(&(a_re, a_im), &(b_re, b_im))| {
                let a = Complex64::new(a_re, a_im);
                let b = Complex64::new(b_re, b_im);
                a.conj() * b
            })
            .sum()
    }

    pub fn fidelity(&self, other: &QuantumRegister) -> f64 {
        self.inner(other).norm_sqr()
    }

    pub fn tensor(&self, other: &QuantumRegister) -> QuantumRegister {
        let n_qubits = self.n_qubits + other.n_qubits;
        let amplitudes = self
            .amplitudes
            .iter()
            .flat_map(|&(a_re, a_im)| {
                let a = Complex64::new(a_re, a_im);
                other.amplitudes.iter().map(move |&(b_re, b_im)| {
                    let b = Complex64::new(b_re, b_im);
                    let c = a * b;
                    (c.re, c.im)
                })
            })
            .collect();
        QuantumRegister {
            n_qubits,
            amplitudes,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct QuantumGate {
    pub dim: usize,
    pub matrix: Vec<(f64, f64)>,
}

impl QuantumGate {
    pub fn identity(dim: usize) -> Self {
        let matrix = (0..dim)
            .flat_map(|i| (0..dim).map(move |j| if i == j { (1.0, 0.0) } else { (0.0, 0.0) }))
            .collect();
        Self { dim, matrix }
    }

    pub fn get(&self, i: usize, j: usize) -> Complex64 {
        let idx = i * self.dim + j;
        self.matrix
            .get(idx)
            .map(|&(re, im)| Complex64::new(re, im))
            .unwrap_or(ZERO)
    }

    pub fn set(&mut self, i: usize, j: usize, val: Complex64) {
        let idx = i * self.dim + j;
        self.matrix.get_mut(idx).map(|e| *e = (val.re, val.im));
    }

    pub fn from_2x2(m: [[Complex64; 2]; 2]) -> Self {
        let matrix = vec![
            (m[0][0].re, m[0][0].im),
            (m[0][1].re, m[0][1].im),
            (m[1][0].re, m[1][0].im),
            (m[1][1].re, m[1][1].im),
        ];
        Self { dim: 2, matrix }
    }

    pub fn apply(&self, reg: &QuantumRegister) -> QuantumRegister {
        let amplitudes = (0..self.dim)
            .map(|i| {
                let val: Complex64 = (0..self.dim).map(|j| self.get(i, j) * reg.get(j)).sum();
                (val.re, val.im)
            })
            .collect();
        QuantumRegister {
            n_qubits: reg.n_qubits,
            amplitudes,
        }
    }

    pub fn compose(&self, other: &QuantumGate) -> QuantumGate {
        let matrix = (0..self.dim)
            .flat_map(|i| {
                (0..self.dim).map(move |j| {
                    let val: Complex64 = (0..self.dim)
                        .map(|k| self.get(i, k) * other.get(k, j))
                        .sum();
                    (val.re, val.im)
                })
            })
            .collect();
        QuantumGate {
            dim: self.dim,
            matrix,
        }
    }

    pub fn dagger(&self) -> QuantumGate {
        let matrix = (0..self.dim)
            .flat_map(|i| {
                (0..self.dim).map(move |j| {
                    let c = self.get(j, i).conj();
                    (c.re, c.im)
                })
            })
            .collect();
        QuantumGate {
            dim: self.dim,
            matrix,
        }
    }

    pub fn is_unitary(&self, tol: f64) -> bool {
        let product = self.dagger().compose(self);
        let id = QuantumGate::identity(self.dim);
        product.frobenius_distance(&id) < tol
    }

    pub fn frobenius_distance(&self, other: &QuantumGate) -> f64 {
        self.matrix
            .iter()
            .zip(other.matrix.iter())
            .map(|(&(a_re, a_im), &(b_re, b_im))| {
                let diff = Complex64::new(a_re - b_re, a_im - b_im);
                diff.norm_sqr()
            })
            .sum::<f64>()
            .sqrt()
    }

    pub fn tensor(&self, other: &QuantumGate) -> QuantumGate {
        let dim = self.dim * other.dim;
        let matrix = (0..self.dim)
            .flat_map(|i1| {
                (0..other.dim).flat_map(move |i2| {
                    (0..self.dim).flat_map(move |j1| {
                        let a = self.get(i1, j1);
                        (0..other.dim).map(move |j2| {
                            let b = other.get(i2, j2);
                            let c = a * b;
                            (c.re, c.im)
                        })
                    })
                })
            })
            .collect();
        QuantumGate { dim, matrix }
    }

    pub fn trace(&self) -> Complex64 {
        (0..self.dim).map(|i| self.get(i, i)).sum()
    }
}

pub fn hadamard() -> QuantumGate {
    let h = inv_sqrt2();
    QuantumGate::from_2x2([[h, h], [h, -h]])
}

pub fn pauli_x() -> QuantumGate {
    QuantumGate::from_2x2([[ZERO, ONE], [ONE, ZERO]])
}

pub fn pauli_y() -> QuantumGate {
    QuantumGate::from_2x2([[ZERO, -I], [I, ZERO]])
}

pub fn pauli_z() -> QuantumGate {
    QuantumGate::from_2x2([[ONE, ZERO], [ZERO, -ONE]])
}

pub fn s_gate() -> QuantumGate {
    QuantumGate::from_2x2([[ONE, ZERO], [ZERO, I]])
}

pub fn t_gate() -> QuantumGate {
    let phase = exp_i(PI / 4.0);
    QuantumGate::from_2x2([[ONE, ZERO], [ZERO, phase]])
}

pub fn rx(theta: f64) -> QuantumGate {
    let c = Complex64::new((theta / 2.0).cos(), 0.0);
    let s = Complex64::new(0.0, -(theta / 2.0).sin());
    QuantumGate::from_2x2([[c, s], [s, c]])
}

pub fn ry(theta: f64) -> QuantumGate {
    let c = Complex64::new((theta / 2.0).cos(), 0.0);
    let s = Complex64::new((theta / 2.0).sin(), 0.0);
    QuantumGate::from_2x2([[c, -s], [s, c]])
}

pub fn rz(theta: f64) -> QuantumGate {
    let exp_neg = exp_i(-theta / 2.0);
    let exp_pos = exp_i(theta / 2.0);
    QuantumGate::from_2x2([[exp_neg, ZERO], [ZERO, exp_pos]])
}

pub fn phase_gate(phi: f64) -> QuantumGate {
    let phase = exp_i(phi);
    QuantumGate::from_2x2([[ONE, ZERO], [ZERO, phase]])
}

pub fn cnot() -> QuantumGate {
    let mut gate = QuantumGate::identity(4);
    gate.set(2, 2, ZERO);
    gate.set(2, 3, ONE);
    gate.set(3, 2, ONE);
    gate.set(3, 3, ZERO);
    gate
}

pub fn cz() -> QuantumGate {
    let mut gate = QuantumGate::identity(4);
    gate.set(3, 3, -ONE);
    gate
}

pub fn swap() -> QuantumGate {
    let mut gate = QuantumGate::identity(4);
    gate.set(1, 1, ZERO);
    gate.set(1, 2, ONE);
    gate.set(2, 1, ONE);
    gate.set(2, 2, ZERO);
    gate
}

pub fn iswap() -> QuantumGate {
    let mut gate = QuantumGate::identity(4);
    gate.set(1, 1, ZERO);
    gate.set(1, 2, I);
    gate.set(2, 1, I);
    gate.set(2, 2, ZERO);
    gate
}

pub fn sqrt_swap() -> QuantumGate {
    let mut gate = QuantumGate::identity(4);
    let half = Complex64::new(0.5, 0.0);
    let half_i = Complex64::new(0.0, 0.5);
    gate.set(1, 1, half + half_i);
    gate.set(1, 2, half - half_i);
    gate.set(2, 1, half - half_i);
    gate.set(2, 2, half + half_i);
    gate
}

pub fn toffoli() -> QuantumGate {
    let mut gate = QuantumGate::identity(8);
    gate.set(6, 6, ZERO);
    gate.set(6, 7, ONE);
    gate.set(7, 6, ONE);
    gate.set(7, 7, ZERO);
    gate
}

pub fn fredkin() -> QuantumGate {
    let mut gate = QuantumGate::identity(8);
    gate.set(5, 5, ZERO);
    gate.set(5, 6, ONE);
    gate.set(6, 5, ONE);
    gate.set(6, 6, ZERO);
    gate
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum GateSetType {
    Clifford_T,
    Rotation_CNOT,
    CliffordOnly,
    Custom,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct UniversalityVerdict {
    pub gate_set_type: GateSetType,
    pub is_universal: bool,
    pub generates_clifford: bool,
    pub has_non_clifford: bool,
    pub diagnostic: String,
}

pub fn check_universality(gates: &[&QuantumGate]) -> UniversalityVerdict {
    let h = hadamard();
    let t = t_gate();
    let cn = cnot();
    let s = s_gate();

    let has_hadamard = gates
        .iter()
        .any(|g| g.dim == 2 && g.frobenius_distance(&h) < 1e-8);
    let has_t = gates
        .iter()
        .any(|g| g.dim == 2 && g.frobenius_distance(&t) < 1e-8);
    let has_cnot = gates
        .iter()
        .any(|g| g.dim == 4 && g.frobenius_distance(&cn) < 1e-8);
    let has_s = gates
        .iter()
        .any(|g| g.dim == 2 && g.frobenius_distance(&s) < 1e-8);

    let generates_clifford = has_hadamard && (has_s || has_t) && has_cnot;
    let has_non_clifford = has_t; // T gate is non-Clifford.

    let is_universal = generates_clifford && has_non_clifford;

    let gate_set_type = match (has_hadamard, has_t, has_cnot, has_s) {
        (true, true, true, _) => GateSetType::Clifford_T,
        (true, false, true, true) => GateSetType::CliffordOnly,
        _ => GateSetType::Custom,
    };

    let diagnostic = match is_universal {
        true => format!(
            "UNIVERSAL: Gate set generates SU(2^n) via Solovay-Kitaev. \
             H={}, T={}, CNOT={}.",
            has_hadamard, has_t, has_cnot
        ),
        false => format!(
            "NOT UNIVERSAL: Missing components. H={}, T={}, CNOT={}. \
             Clifford={}, Non-Clifford={}.",
            has_hadamard, has_t, has_cnot, generates_clifford, has_non_clifford
        ),
    };

    UniversalityVerdict {
        gate_set_type,
        is_universal,
        generates_clifford,
        has_non_clifford,
        diagnostic,
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MeasurementResult {
    pub outcome: usize,
    pub probability: f64,
    pub post_state: QuantumRegister,
}

pub fn measure_qubit(reg: &QuantumRegister, target: usize) -> (f64, f64) {
    let dim = reg.dimension();
    let mask = 1 << (reg.n_qubits - 1 - target);

    let (prob0, prob1) = (0..dim).fold((0.0, 0.0), |(p0, p1), i| {
        let amp_sq = reg.get(i).norm_sqr();
        match (i & mask) == 0 {
            true => (p0 + amp_sq, p1),
            false => (p0, p1 + amp_sq),
        }
    });

    (prob0, prob1)
}

pub fn projector_zero(n_qubits: usize, target: usize) -> QuantumGate {
    let dim = 1 << n_qubits;
    let mask = 1 << (n_qubits - 1 - target);
    let matrix = (0..dim)
        .flat_map(|i| {
            (0..dim).map(move |j| match i == j && (i & mask) == 0 {
                true => (1.0, 0.0),
                false => (0.0, 0.0),
            })
        })
        .collect();
    QuantumGate { dim, matrix }
}

pub fn projector_one(n_qubits: usize, target: usize) -> QuantumGate {
    let dim = 1 << n_qubits;
    let mask = 1 << (n_qubits - 1 - target);
    let matrix = (0..dim)
        .flat_map(|i| {
            (0..dim).map(move |j| match i == j && (i & mask) != 0 {
                true => (1.0, 0.0),
                false => (0.0, 0.0),
            })
        })
        .collect();
    QuantumGate { dim, matrix }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EntanglementWitness {
    pub concurrence: f64,
    pub is_entangled: bool,
    pub schmidt_coeffs: Vec<f64>,
    pub entanglement_entropy: f64,
}

pub fn concurrence_pure_2qubit(reg: &QuantumRegister) -> f64 {
    (reg.n_qubits != 2).then_some(0.0).unwrap_or_else(|| {
        let a00 = reg.get(0);
        let a01 = reg.get(1);
        let a10 = reg.get(2);
        let a11 = reg.get(3);
        2.0 * (a00 * a11 - a01 * a10).norm()
    })
}

pub fn schmidt_decomposition(reg: &QuantumRegister, n_a: usize) -> Vec<f64> {
    let n_b = reg.n_qubits - n_a;
    let dim_a = 1 << n_a;
    let dim_b = 1 << n_b;

    let c_dag_c: Vec<Complex64> = (0..dim_b)
        .flat_map(|j1| {
            (0..dim_b).map(move |j2| {
                (0..dim_a)
                    .map(|i| {
                        let c1 = reg.get(i * dim_b + j1);
                        let c2 = reg.get(i * dim_b + j2);
                        c1.conj() * c2
                    })
                    .sum::<Complex64>()
            })
        })
        .collect();

    match dim_b {
        1 => vec![c_dag_c.first().map(|c| c.re.sqrt()).unwrap_or(0.0)],
        2 => {
            let a = c_dag_c[0].re;
            let b = c_dag_c[1];
            let c = c_dag_c[2];
            let d = c_dag_c[3].re;
            let trace = a + d;
            let det = a * d - (b * c).re;
            let disc = (trace * trace - 4.0 * det).max(0.0).sqrt();
            let l1 = ((trace + disc) / 2.0).max(0.0).sqrt();
            let l2 = ((trace - disc) / 2.0).max(0.0).sqrt();
            vec![l1, l2].into_iter().filter(|&x| x > 1e-12).collect()
        }
        _ => {
            (0..dim_b)
                .map(|i| c_dag_c[i * dim_b + i].re.max(0.0).sqrt())
                .filter(|&x| x > 1e-12)
                .collect()
        }
    }
}

pub fn entanglement_witness_2qubit(reg: &QuantumRegister) -> EntanglementWitness {
    let concurrence = concurrence_pure_2qubit(reg);
    let schmidt_coeffs = schmidt_decomposition(reg, 1);

    let entanglement_entropy = schmidt_coeffs
        .iter()
        .map(|&s| {
            let p = s * s;
            match p > 1e-12 {
                true => -p * p.ln(),
                false => 0.0,
            }
        })
        .sum();

    EntanglementWitness {
        concurrence,
        is_entangled: concurrence > 1e-10,
        schmidt_coeffs,
        entanglement_entropy,
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NoCloningVerdict {
    pub cloning_fidelity: f64,
    pub perfect_cloning: bool,
    pub diagnostic: String,
}

pub fn test_cloning(u: &QuantumGate, input: &QubitState) -> NoCloningVerdict {
    let psi_reg = QuantumRegister {
        n_qubits: 1,
        amplitudes: vec![input.alpha, input.beta],
    };
    let zero_reg = QuantumRegister::zero_state(1);
    let input_reg = psi_reg.tensor(&zero_reg);

    let output = u.apply(&input_reg);

    let target = psi_reg.tensor(&psi_reg);

    let cloning_fidelity = output.fidelity(&target);
    let perfect_cloning = cloning_fidelity > 1.0 - 1e-10;

    let diagnostic = match perfect_cloning {
        true => "WARNING: Apparent perfect cloning detected — verify unitarity.".into(),
        false => format!(
            "NO-CLONING CONFIRMED: Cloning fidelity = {:.6} < 1. \
             The no-cloning theorem holds as expected.",
            cloning_fidelity
        ),
    };

    NoCloningVerdict {
        cloning_fidelity,
        perfect_cloning,
        diagnostic,
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct QuantumCircuit {
    pub n_qubits: usize,
    pub gates: Vec<CircuitGate>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CircuitGate {
    pub gate: QuantumGate,
    pub targets: Vec<usize>,
}

impl QuantumCircuit {
    pub fn new(n_qubits: usize) -> Self {
        Self {
            n_qubits,
            gates: Vec::new(),
        }
    }

    pub fn add_single(&mut self, gate: QuantumGate, target: usize) {
        self.gates.push(CircuitGate {
            gate,
            targets: vec![target],
        });
    }

    pub fn add_two(&mut self, gate: QuantumGate, control: usize, target: usize) {
        self.gates.push(CircuitGate {
            gate,
            targets: vec![control, target],
        });
    }

    pub fn depth(&self) -> usize {
        self.gates.len()
    }

    pub fn gate_count(&self) -> usize {
        self.gates.len()
    }

    pub fn to_unitary(&self) -> QuantumGate {
        let dim = 1 << self.n_qubits;
        self.gates
            .iter()
            .fold(QuantumGate::identity(dim), |acc, cg| {
                let full_gate = self.embed_gate(&cg.gate, &cg.targets);
                full_gate.compose(&acc)
            })
    }

    pub fn execute(&self, initial: &QuantumRegister) -> QuantumRegister {
        self.gates.iter().fold(initial.clone(), |state, cg| {
            let full_gate = self.embed_gate(&cg.gate, &cg.targets);
            full_gate.apply(&state)
        })
    }

    fn embed_gate(&self, gate: &QuantumGate, targets: &[usize]) -> QuantumGate {
        let dim = 1 << self.n_qubits;

        match targets.len() {
            1 => {
                let t = targets[0];
                let matrix = (0..dim)
                    .flat_map(|i| {
                        (0..dim).map(move |j| {
                            let t_bit_i = (i >> (self.n_qubits - 1 - t)) & 1;
                            let t_bit_j = (j >> (self.n_qubits - 1 - t)) & 1;
                            let other_bits_match = (i ^ j) & !(1 << (self.n_qubits - 1 - t)) == 0;
                            match other_bits_match {
                                true => {
                                    let c = gate.get(t_bit_i, t_bit_j);
                                    (c.re, c.im)
                                }
                                false => (0.0, 0.0),
                            }
                        })
                    })
                    .collect();
                QuantumGate { dim, matrix }
            }
            2 => {
                let c = targets[0];
                let t = targets[1];
                let matrix = (0..dim)
                    .flat_map(|i| {
                        (0..dim).map(move |j| {
                            let c_bit_i = (i >> (self.n_qubits - 1 - c)) & 1;
                            let t_bit_i = (i >> (self.n_qubits - 1 - t)) & 1;
                            let c_bit_j = (j >> (self.n_qubits - 1 - c)) & 1;
                            let t_bit_j = (j >> (self.n_qubits - 1 - t)) & 1;
                            let gate_i = c_bit_i * 2 + t_bit_i;
                            let gate_j = c_bit_j * 2 + t_bit_j;
                            let mask =
                                (1 << (self.n_qubits - 1 - c)) | (1 << (self.n_qubits - 1 - t));
                            let other_bits_match = (i ^ j) & !mask == 0;
                            match other_bits_match {
                                true => {
                                    let elem = gate.get(gate_i, gate_j);
                                    (elem.re, elem.im)
                                }
                                false => (0.0, 0.0),
                            }
                        })
                    })
                    .collect();
                QuantumGate { dim, matrix }
            }
            _ => QuantumGate::identity(dim),
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct QuantumChannel {
    pub dim: usize,
    pub kraus_ops: Vec<QuantumGate>,
}

impl QuantumChannel {
    pub fn is_trace_preserving(&self, tol: f64) -> bool {
        let sum = self
            .kraus_ops
            .iter()
            .fold(QuantumGate::identity(self.dim), |acc, e| {
                let e_dag_e = e.dagger().compose(e);
                let matrix = acc
                    .matrix
                    .iter()
                    .zip(e_dag_e.matrix.iter())
                    .map(|(&(a_re, a_im), &(b_re, b_im))| (a_re + b_re - 1.0, a_im + b_im)) // subtract identity contribution later
                    .collect();
                QuantumGate {
                    dim: self.dim,
                    matrix,
                }
            });

        let n = self.kraus_ops.len();
        let correction = (n - 1) as f64;
        let sum_corrected_norm: f64 = sum
            .matrix
            .iter()
            .enumerate()
            .map(|(idx, &(re, im))| {
                let i = idx / self.dim;
                let j = idx % self.dim;
                let diag_correction = (i == j).then_some(correction).unwrap_or(0.0);
                let re_c = re + diag_correction;
                re_c * re_c + im * im
            })
            .sum::<f64>()
            .sqrt();

        sum_corrected_norm < tol
    }
}

pub fn depolarizing_channel(p: f64) -> QuantumChannel {
    let sqrt_1_p = (1.0 - p).sqrt();
    let sqrt_p_3 = (p / 3.0).sqrt();

    let e0 = {
        let mut g = QuantumGate::identity(2);
        g.matrix.iter_mut().for_each(|(re, _)| *re *= sqrt_1_p);
        g
    };

    let e1 = {
        let mut g = pauli_x();
        g.matrix.iter_mut().for_each(|(re, im)| {
            *re *= sqrt_p_3;
            *im *= sqrt_p_3;
        });
        g
    };

    let e2 = {
        let mut g = pauli_y();
        g.matrix.iter_mut().for_each(|(re, im)| {
            *re *= sqrt_p_3;
            *im *= sqrt_p_3;
        });
        g
    };

    let e3 = {
        let mut g = pauli_z();
        g.matrix.iter_mut().for_each(|(re, im)| {
            *re *= sqrt_p_3;
            *im *= sqrt_p_3;
        });
        g
    };

    QuantumChannel {
        dim: 2,
        kraus_ops: vec![e0, e1, e2, e3],
    }
}

pub fn bit_flip_channel(p: f64) -> QuantumChannel {
    let sqrt_1_p = (1.0 - p).sqrt();
    let sqrt_p = p.sqrt();

    let e0 = {
        let mut g = QuantumGate::identity(2);
        g.matrix.iter_mut().for_each(|(re, _)| *re *= sqrt_1_p);
        g
    };

    let e1 = {
        let mut g = pauli_x();
        g.matrix.iter_mut().for_each(|(re, im)| {
            *re *= sqrt_p;
            *im *= sqrt_p;
        });
        g
    };

    QuantumChannel {
        dim: 2,
        kraus_ops: vec![e0, e1],
    }
}

pub fn phase_flip_channel(p: f64) -> QuantumChannel {
    let sqrt_1_p = (1.0 - p).sqrt();
    let sqrt_p = p.sqrt();

    let e0 = {
        let mut g = QuantumGate::identity(2);
        g.matrix.iter_mut().for_each(|(re, _)| *re *= sqrt_1_p);
        g
    };

    let e1 = {
        let mut g = pauli_z();
        g.matrix.iter_mut().for_each(|(re, im)| {
            *re *= sqrt_p;
            *im *= sqrt_p;
        });
        g
    };

    QuantumChannel {
        dim: 2,
        kraus_ops: vec![e0, e1],
    }
}

pub fn amplitude_damping_channel(gamma: f64) -> QuantumChannel {
    let sqrt_1_g = (1.0 - gamma).sqrt();
    let sqrt_g = gamma.sqrt();

    let e0 = QuantumGate::from_2x2([[ONE, ZERO], [ZERO, Complex64::new(sqrt_1_g, 0.0)]]);

    let e1 = QuantumGate::from_2x2([[ZERO, Complex64::new(sqrt_g, 0.0)], [ZERO, ZERO]]);

    QuantumChannel {
        dim: 2,
        kraus_ops: vec![e0, e1],
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BQPInstance {
    pub size: usize,
    pub n_qubits: usize,
    pub circuit_depth: usize,
    pub yes_probability: f64,
    pub no_probability: f64,
    pub satisfies_bqp_promise: bool,
}

pub fn check_bqp_promise(yes_prob: f64, no_prob: f64) -> bool {
    yes_prob >= 2.0 / 3.0 && no_prob <= 1.0 / 3.0
}

pub fn simulate_bqp_acceptance(circuit: &QuantumCircuit, accept_states: &[usize]) -> f64 {
    let initial = QuantumRegister::zero_state(circuit.n_qubits);
    let final_state = circuit.execute(&initial);
    accept_states.iter().map(|&i| final_state.prob(i)).sum()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_qubit_zero_state() {
        let q = QubitState::zero();
        assert!(q.is_normalized(1e-10));
        assert!((q.prob_zero() - 1.0).abs() < 1e-10);
        assert!(q.prob_one().abs() < 1e-10);
    }

    #[test]
    fn test_qubit_one_state() {
        let q = QubitState::one();
        assert!(q.is_normalized(1e-10));
        assert!(q.prob_zero().abs() < 1e-10);
        assert!((q.prob_one() - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_qubit_plus_state() {
        let q = QubitState::plus();
        assert!(q.is_normalized(1e-10));
        assert!((q.prob_zero() - 0.5).abs() < 1e-10);
        assert!((q.prob_one() - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_qubit_fidelity_same_state() {
        let q = QubitState::plus();
        assert!((q.fidelity(&q) - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_qubit_fidelity_orthogonal() {
        let q0 = QubitState::zero();
        let q1 = QubitState::one();
        assert!(q0.fidelity(&q1).abs() < 1e-10);
    }

    #[test]
    fn test_hadamard_squared_is_identity() {
        let h = hadamard();
        let h2 = h.compose(&h);
        let id = QuantumGate::identity(2);
        assert!(h2.frobenius_distance(&id) < 1e-10, "H^2 must equal I");
    }

    #[test]
    fn test_hadamard_is_unitary() {
        let h = hadamard();
        assert!(h.is_unitary(1e-10), "Hadamard must be unitary");
    }

    #[test]
    fn test_pauli_x_squared_is_identity() {
        let x = pauli_x();
        let x2 = x.compose(&x);
        let id = QuantumGate::identity(2);
        assert!(x2.frobenius_distance(&id) < 1e-10, "X^2 must equal I");
    }

    #[test]
    fn test_pauli_y_squared_is_identity() {
        let y = pauli_y();
        let y2 = y.compose(&y);
        let id = QuantumGate::identity(2);
        assert!(y2.frobenius_distance(&id) < 1e-10, "Y^2 must equal I");
    }

    #[test]
    fn test_pauli_z_squared_is_identity() {
        let z = pauli_z();
        let z2 = z.compose(&z);
        let id = QuantumGate::identity(2);
        assert!(z2.frobenius_distance(&id) < 1e-10, "Z^2 must equal I");
    }

    #[test]
    fn test_s_gate_squared_is_z() {
        let s = s_gate();
        let s2 = s.compose(&s);
        let z = pauli_z();
        assert!(s2.frobenius_distance(&z) < 1e-10, "S^2 must equal Z");
    }

    #[test]
    fn test_t_gate_is_unitary() {
        let t = t_gate();
        assert!(t.is_unitary(1e-10), "T gate must be unitary");
    }

    #[test]
    fn test_cnot_is_unitary() {
        let cn = cnot();
        assert!(cn.is_unitary(1e-10), "CNOT must be unitary");
    }

    #[test]
    fn test_cnot_entangles() {
        let mut circuit = QuantumCircuit::new(2);
        circuit.add_single(hadamard(), 0);
        circuit.add_two(cnot(), 0, 1);

        let initial = QuantumRegister::zero_state(2);
        let final_state = circuit.execute(&initial);

        let witness = entanglement_witness_2qubit(&final_state);
        assert!(witness.is_entangled, "Bell state must be entangled");
        assert!(
            (witness.concurrence - 1.0).abs() < 1e-8,
            "Bell state has maximal concurrence"
        );
    }

    #[test]
    fn test_toffoli_is_unitary() {
        let tof = toffoli();
        assert!(tof.is_unitary(1e-10), "Toffoli must be unitary");
    }

    #[test]
    fn test_swap_is_unitary() {
        let sw = swap();
        assert!(sw.is_unitary(1e-10), "SWAP must be unitary");
    }

    #[test]
    fn test_swap_squared_is_identity() {
        let sw = swap();
        let sw2 = sw.compose(&sw);
        let id = QuantumGate::identity(4);
        assert!(sw2.frobenius_distance(&id) < 1e-10, "SWAP^2 must equal I");
    }

    #[test]
    fn test_born_rule_zero_state() {
        let reg = QuantumRegister::zero_state(1);
        let (p0, p1) = measure_qubit(&reg, 0);
        assert!((p0 - 1.0).abs() < 1e-10);
        assert!(p1.abs() < 1e-10);
    }

    #[test]
    fn test_born_rule_hadamard_state() {
        let mut reg = QuantumRegister::zero_state(1);
        let h = hadamard();
        reg = QuantumGate::identity(2).apply(&reg);
        let h_full =
            QuantumGate::from_2x2([[inv_sqrt2(), inv_sqrt2()], [inv_sqrt2(), -inv_sqrt2()]]);
        reg = h_full.apply(&reg);

        let (p0, p1) = measure_qubit(&reg, 0);
        assert!((p0 - 0.5).abs() < 1e-10);
        assert!((p1 - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_probabilities_sum_to_one() {
        let reg = QuantumRegister::basis_state(3, 5);
        let probs = reg.probabilities();
        let sum: f64 = probs.iter().sum();
        assert!((sum - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_separable_state_has_zero_concurrence() {
        let reg = QuantumRegister::zero_state(2);
        let conc = concurrence_pure_2qubit(&reg);
        assert!(conc.abs() < 1e-10, "Separable state must have C=0");
    }

    #[test]
    fn test_bell_state_has_maximal_concurrence() {
        let mut reg = QuantumRegister::zero_state(2);
        reg.set(0, inv_sqrt2());
        reg.set(3, inv_sqrt2());
        let conc = concurrence_pure_2qubit(&reg);
        assert!(
            (conc - 1.0).abs() < 1e-8,
            "Bell state must have C=1, got {}",
            conc
        );
    }

    #[test]
    fn test_schmidt_decomposition_separable() {
        let reg = QuantumRegister::zero_state(2);
        let coeffs = schmidt_decomposition(&reg, 1);
        assert_eq!(coeffs.len(), 1);
        assert!((coeffs[0] - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_schmidt_decomposition_bell_state() {
        let mut reg = QuantumRegister::zero_state(2);
        reg.set(0, inv_sqrt2());
        reg.set(3, inv_sqrt2());
        let coeffs = schmidt_decomposition(&reg, 1);
        assert_eq!(coeffs.len(), 2);
        coeffs.iter().for_each(|&c| {
            assert!((c - FRAC_1_SQRT_2).abs() < 1e-8);
        });
    }

    #[test]
    fn test_clifford_t_is_universal() {
        let h = hadamard();
        let t = t_gate();
        let cn = cnot();
        let verdict = check_universality(&[&h, &t, &cn]);
        assert!(verdict.is_universal, "H, T, CNOT must be universal");
        assert_eq!(verdict.gate_set_type, GateSetType::Clifford_T);
    }

    #[test]
    fn test_clifford_only_not_universal() {
        let h = hadamard();
        let s = s_gate();
        let cn = cnot();
        let verdict = check_universality(&[&h, &s, &cn]);
        assert!(!verdict.is_universal, "H, S, CNOT is not universal");
        assert!(verdict.generates_clifford);
        assert!(!verdict.has_non_clifford);
    }

    #[test]
    fn test_no_cloning_theorem() {
        let cn = cnot();
        let plus = QubitState::plus();
        let verdict = test_cloning(&cn, &plus);
        assert!(
            !verdict.perfect_cloning,
            "No-cloning theorem must hold: perfect cloning should be impossible"
        );
        assert!(
            verdict.cloning_fidelity < 1.0 - 1e-8,
            "Cloning fidelity must be < 1"
        );
    }

    #[test]
    fn test_cnot_clones_computational_basis() {
        let cn = cnot();
        let zero = QubitState::zero();
        let verdict = test_cloning(&cn, &zero);
        assert!(
            verdict.cloning_fidelity > 0.99,
            "CNOT clones |0> state (edge case)"
        );
    }

    #[test]
    fn test_circuit_identity_preserves_state() {
        let circuit = QuantumCircuit::new(2);
        let initial = QuantumRegister::basis_state(2, 2);
        let final_state = circuit.execute(&initial);
        assert!((final_state.fidelity(&initial) - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_circuit_hadamard_creates_superposition() {
        let mut circuit = QuantumCircuit::new(1);
        circuit.add_single(hadamard(), 0);

        let initial = QuantumRegister::zero_state(1);
        let final_state = circuit.execute(&initial);

        let (p0, p1) = measure_qubit(&final_state, 0);
        assert!((p0 - 0.5).abs() < 1e-10);
        assert!((p1 - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_circuit_to_unitary() {
        let mut circuit = QuantumCircuit::new(1);
        circuit.add_single(hadamard(), 0);
        circuit.add_single(pauli_z(), 0);
        circuit.add_single(hadamard(), 0);

        let u = circuit.to_unitary();
        let x = pauli_x();
        assert!(u.frobenius_distance(&x) < 1e-8, "H Z H must equal X");
    }

    #[test]
    fn test_depolarizing_channel_valid() {
        let channel = depolarizing_channel(0.1);
        assert_eq!(channel.kraus_ops.len(), 4);
        channel.kraus_ops.iter().for_each(|e| {
            assert_eq!(e.dim, 2);
        });
    }

    #[test]
    fn test_bit_flip_channel_valid() {
        let channel = bit_flip_channel(0.2);
        assert_eq!(channel.kraus_ops.len(), 2);
    }

    #[test]
    fn test_phase_flip_channel_valid() {
        let channel = phase_flip_channel(0.3);
        assert_eq!(channel.kraus_ops.len(), 2);
    }

    #[test]
    fn test_amplitude_damping_channel_valid() {
        let channel = amplitude_damping_channel(0.1);
        assert_eq!(channel.kraus_ops.len(), 2);
    }

    #[test]
    fn test_rx_is_unitary() {
        let rx_pi = rx(PI);
        assert!(rx_pi.is_unitary(1e-10), "Rx(pi) must be unitary");
    }

    #[test]
    fn test_ry_is_unitary() {
        let ry_pi = ry(PI);
        assert!(ry_pi.is_unitary(1e-10), "Ry(pi) must be unitary");
    }

    #[test]
    fn test_rz_is_unitary() {
        let rz_pi = rz(PI);
        assert!(rz_pi.is_unitary(1e-10), "Rz(pi) must be unitary");
    }

    #[test]
    fn test_rx_pi_is_iX() {
        let rx_pi = rx(PI);
        let x = pauli_x();
        let trace = rx_pi.dagger().compose(&x).trace();
        let fidelity = (trace.norm() / 2.0).powi(2);
        assert!(fidelity > 0.99, "Rx(pi) ~ -iX");
    }

    #[test]
    fn test_bqp_promise_gap() {
        assert!(check_bqp_promise(0.67, 0.33));
        assert!(check_bqp_promise(1.0, 0.0));
        assert!(!check_bqp_promise(0.5, 0.5));
    }

    #[test]
    fn test_register_tensor_product() {
        let reg0 = QuantumRegister::zero_state(1);
        let reg1 = QuantumRegister::basis_state(1, 1);
        let tensor = reg0.tensor(&reg1);
        assert_eq!(tensor.n_qubits, 2);
        assert!((tensor.get(1).norm_sqr() - 1.0).abs() < 1e-10);
    }

    #[test]
    fn test_gate_tensor_product() {
        let h = hadamard();
        let x = pauli_x();
        let hx = h.tensor(&x);
        assert_eq!(hx.dim, 4);
        assert!(hx.is_unitary(1e-10), "H tensor X must be unitary");
    }

    #[test]
    fn test_quantum_register_inner_product() {
        let reg1 = QuantumRegister::zero_state(2);
        let reg2 = QuantumRegister::basis_state(2, 0);
        let inner = reg1.inner(&reg2);
        assert!((inner.re - 1.0).abs() < 1e-10);
        assert!(inner.im.abs() < 1e-10);
    }

    #[test]
    fn test_gate_trace() {
        let id = QuantumGate::identity(4);
        let tr = id.trace();
        assert!((tr.re - 4.0).abs() < 1e-10);
        assert!(tr.im.abs() < 1e-10);
    }

    #[test]
    fn test_iswap_is_unitary() {
        let isw = iswap();
        assert!(isw.is_unitary(1e-10), "iSWAP must be unitary");
    }

    #[test]
    fn test_sqrt_swap_is_unitary() {
        let ssw = sqrt_swap();
        assert!(ssw.is_unitary(1e-10), "sqrt(SWAP) must be unitary");
    }

    #[test]
    fn test_sqrt_swap_squared_is_swap() {
        let ssw = sqrt_swap();
        let ssw2 = ssw.compose(&ssw);
        let sw = swap();
        assert!(
            ssw2.frobenius_distance(&sw) < 1e-8,
            "sqrt(SWAP)^2 must equal SWAP"
        );
    }

    #[test]
    fn test_fredkin_is_unitary() {
        let fred = fredkin();
        assert!(fred.is_unitary(1e-10), "Fredkin must be unitary");
    }

    #[test]
    fn test_cz_is_unitary() {
        let cz_gate = cz();
        assert!(cz_gate.is_unitary(1e-10), "CZ must be unitary");
    }

    #[test]
    fn test_phase_gate_is_unitary() {
        let p = phase_gate(PI / 3.0);
        assert!(p.is_unitary(1e-10), "Phase gate must be unitary");
    }

    #[test]
    fn test_projectors_sum_to_identity() {
        let p0 = projector_zero(2, 0);
        let p1 = projector_one(2, 0);
        let sum = {
            let matrix = p0
                .matrix
                .iter()
                .zip(p1.matrix.iter())
                .map(|(&(a_re, a_im), &(b_re, b_im))| (a_re + b_re, a_im + b_im))
                .collect();
            QuantumGate { dim: 4, matrix }
        };
        let id = QuantumGate::identity(4);
        assert!(sum.frobenius_distance(&id) < 1e-10, "P_0 + P_1 = I");
    }
}
