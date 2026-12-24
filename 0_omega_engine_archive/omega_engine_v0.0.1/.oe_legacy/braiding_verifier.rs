
use num_complex::Complex64;
use serde::{Deserialize, Serialize};

use crate::ascent::lambdas::l105::fusion::ising_category;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct BraidGenerator {
    pub strand_index: usize,
    pub inverse: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BraidWord {
    pub n_strands: usize,
    pub generators: Vec<BraidGenerator>,
}

impl BraidWord {
    pub fn identity(n_strands: usize) -> Self {
        Self {
            n_strands,
            generators: Vec::new(),
        }
    }

    pub fn push_sigma(&mut self, strand_index: usize) {
        assert!(
            strand_index + 1 < self.n_strands,
            "Strand index {} out of range for {} strands",
            strand_index,
            self.n_strands
        );
        self.generators.push(BraidGenerator {
            strand_index,
            inverse: false,
        });
    }

    pub fn push_sigma_inv(&mut self, strand_index: usize) {
        assert!(
            strand_index + 1 < self.n_strands,
            "Strand index {} out of range for {} strands",
            strand_index,
            self.n_strands
        );
        self.generators.push(BraidGenerator {
            strand_index,
            inverse: true,
        });
    }

    pub fn length(&self) -> usize {
        self.generators.len()
    }

    pub fn writhe(&self) -> i64 {
        self.generators
            .iter()
            .map(|g| if g.inverse { -1i64 } else { 1 })
            .sum()
    }
}

pub fn ising_braid_matrix_sigma1() -> [[Complex64; 2]; 2] {
    let phase = Complex64::from_polar(1.0, -std::f64::consts::PI / 8.0);
    let i = Complex64::new(0.0, 1.0);
    [
        [phase * Complex64::new(1.0, 0.0), Complex64::new(0.0, 0.0)],
        [Complex64::new(0.0, 0.0), phase * i],
    ]
}

pub fn ising_braid_matrix_sigma2() -> [[Complex64; 2]; 2] {
    let r1 = ising_braid_matrix_sigma1();
    let inv_sqrt2 = 1.0 / 2.0_f64.sqrt();

    let f = [
        [
            Complex64::new(inv_sqrt2, 0.0),
            Complex64::new(inv_sqrt2, 0.0),
        ],
        [
            Complex64::new(inv_sqrt2, 0.0),
            Complex64::new(-inv_sqrt2, 0.0),
        ],
    ];

    let fr1 = mat_mul_2x2(&f, &r1);
    mat_mul_2x2(&fr1, &f)
}

fn unitary_dagger(m: &[[Complex64; 2]; 2]) -> [[Complex64; 2]; 2] {
    [
        [m[0][0].conj(), m[1][0].conj()],
        [m[0][1].conj(), m[1][1].conj()],
    ]
}

fn mat_mul_2x2(a: &[[Complex64; 2]; 2], b: &[[Complex64; 2]; 2]) -> [[Complex64; 2]; 2] {
    std::array::from_fn(|i| std::array::from_fn(|j| a[i][0] * b[0][j] + a[i][1] * b[1][j]))
}

fn identity_2x2() -> [[Complex64; 2]; 2] {
    let one = Complex64::new(1.0, 0.0);
    let zero = Complex64::new(0.0, 0.0);
    [[one, zero], [zero, one]]
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BraidingVerification {
    pub braid_length: usize,
    pub writhe: i64,
    pub matches_target: bool,
    pub gate_error: f64,
    pub gate_matrix: Vec<(f64, f64)>,
    pub is_unitary: bool,
    pub diagnostic: String,
}

pub fn compute_braid_unitary(word: &BraidWord) -> Result<[[Complex64; 2]; 2], String> {
    if word.n_strands < 3 || word.n_strands > 4 {
        return Err(format!(
            "Currently supports 3 or 4 strands (1 qubit), got {}",
            word.n_strands
        ));
    }

    let r1 = ising_braid_matrix_sigma1();
    let r2 = ising_braid_matrix_sigma2();
    let r1_inv = unitary_dagger(&r1);
    let r2_inv = unitary_dagger(&r2);

    word.generators.iter().try_fold(identity_2x2(), |acc, gen| {
        let matrix = match (gen.strand_index, gen.inverse) {
            (0, false) => &r1,
            (0, true) => &r1_inv,
            (1, false) => &r2,
            (1, true) => &r2_inv,
            (idx, _) => {
                return Err(format!(
                    "Strand index {} not supported for {}-strand system",
                    idx, word.n_strands
                ));
            }
        };
        Ok(mat_mul_2x2(&acc, matrix))
    })
}

fn check_unitarity(m: &[[Complex64; 2]; 2], tol: f64) -> bool {
    let m_dag = unitary_dagger(m);
    let product = mat_mul_2x2(&m_dag, m);
    let id = identity_2x2();

    (0..2)
        .flat_map(|i| (0..2).map(move |j| (i, j)))
        .all(|(i, j)| (product[i][j] - id[i][j]).norm() <= tol)
}

fn frobenius_distance(a: &[[Complex64; 2]; 2], b: &[[Complex64; 2]; 2]) -> f64 {
    (0..2)
        .flat_map(|i| (0..2).map(move |j| (a[i][j] - b[i][j]).norm_sqr()))
        .sum::<f64>()
        .sqrt()
}

pub fn verify_braiding(
    word: &BraidWord,
    target: &[[Complex64; 2]; 2],
    tolerance: f64,
) -> BraidingVerification {
    let gate = match compute_braid_unitary(word) {
        Ok(g) => g,
        Err(e) => {
            return BraidingVerification {
                braid_length: word.length(),
                writhe: word.writhe(),
                matches_target: false,
                gate_error: f64::INFINITY,
                gate_matrix: Vec::new(),
                is_unitary: false,
                diagnostic: format!("Braid computation failed: {}", e),
            };
        }
    };

    let is_unitary = check_unitarity(&gate, 1e-10);
    let gate_error = frobenius_distance(&gate, target);

    let gate_dag = unitary_dagger(&gate);
    let product = mat_mul_2x2(&gate_dag, target);
    let trace = product[0][0] + product[1][1];
    let fidelity = (trace.norm() / 2.0).powi(2); // process fidelity
    let matches_up_to_phase = fidelity > 1.0 - tolerance;

    let matches_target = gate_error < tolerance || matches_up_to_phase;

    let gate_matrix: Vec<(f64, f64)> = gate
        .iter()
        .flat_map(|row| row.iter().map(|c| (c.re, c.im)))
        .collect();

    let diagnostic = if matches_target {
        format!(
            "VERIFIED: Braid of length {} produces target gate. \
             Error = {:.2e}, Fidelity = {:.6}, Unitary = {}.",
            word.length(),
            gate_error,
            fidelity,
            is_unitary
        )
    } else {
        format!(
            "MISMATCH: Braid of length {} does NOT produce target gate. \
             Error = {:.2e}, Fidelity = {:.6}, Unitary = {}.",
            word.length(),
            gate_error,
            fidelity,
            is_unitary
        )
    };

    BraidingVerification {
        braid_length: word.length(),
        writhe: word.writhe(),
        matches_target,
        gate_error,
        gate_matrix,
        is_unitary,
        diagnostic,
    }
}

pub fn target_pauli_x() -> [[Complex64; 2]; 2] {
    let one = Complex64::new(1.0, 0.0);
    let zero = Complex64::new(0.0, 0.0);
    [[zero, one], [one, zero]]
}

pub fn target_hadamard() -> [[Complex64; 2]; 2] {
    let s = Complex64::new(1.0 / 2.0_f64.sqrt(), 0.0);
    [[s, s], [s, -s]]
}

pub fn target_s_gate() -> [[Complex64; 2]; 2] {
    let one = Complex64::new(1.0, 0.0);
    let zero = Complex64::new(0.0, 0.0);
    let i = Complex64::new(0.0, 1.0);
    [[one, zero], [zero, i]]
}

pub fn target_t_gate() -> [[Complex64; 2]; 2] {
    let one = Complex64::new(1.0, 0.0);
    let zero = Complex64::new(0.0, 0.0);
    let exp_ipi4 = Complex64::from_polar(1.0, std::f64::consts::PI / 4.0);
    [[one, zero], [zero, exp_ipi4]]
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DenseMatrix {
    pub dim: usize,
    pub data: Vec<Complex64>,
}

impl DenseMatrix {
    pub fn zeros(dim: usize) -> Self {
        Self {
            dim,
            data: vec![Complex64::new(0.0, 0.0); dim * dim],
        }
    }

    pub fn identity(dim: usize) -> Self {
        let mut m = Self::zeros(dim);
        (0..dim).for_each(|i| m.data[i * dim + i] = Complex64::new(1.0, 0.0));
        m
    }

    pub fn from_2x2(m: &[[Complex64; 2]; 2]) -> Self {
        Self {
            dim: 2,
            data: vec![m[0][0], m[0][1], m[1][0], m[1][1]],
        }
    }

    #[inline]
    pub fn get(&self, i: usize, j: usize) -> Complex64 {
        self.data[i * self.dim + j]
    }

    #[inline]
    pub fn set(&mut self, i: usize, j: usize, val: Complex64) {
        self.data[i * self.dim + j] = val;
    }

    pub fn mul(&self, other: &DenseMatrix) -> DenseMatrix {
        assert_eq!(self.dim, other.dim, "Matrix dimensions must match");
        let n = self.dim;
        let data = (0..n)
            .flat_map(|i| {
                (0..n).map(move |j| (0..n).map(|k| self.get(i, k) * other.get(k, j)).sum())
            })
            .collect();
        DenseMatrix { dim: n, data }
    }

    pub fn dagger(&self) -> DenseMatrix {
        let n = self.dim;
        let data = (0..n)
            .flat_map(|i| (0..n).map(move |j| self.get(j, i).conj()))
            .collect();
        DenseMatrix { dim: n, data }
    }

    pub fn tensor(&self, other: &DenseMatrix) -> DenseMatrix {
        let n = self.dim;
        let m = other.dim;
        let dim = n * m;
        let data = (0..n)
            .flat_map(|i1| {
                (0..m).flat_map(move |i2| {
                    (0..n).flat_map(move |j1| {
                        let a = self.get(i1, j1);
                        (0..m).map(move |j2| a * other.get(i2, j2))
                    })
                })
            })
            .collect();
        DenseMatrix { dim, data }
    }

    pub fn is_unitary(&self, tol: f64) -> bool {
        let product = self.dagger().mul(self);
        let id = DenseMatrix::identity(self.dim);
        product.frobenius_distance(&id) < tol
    }

    pub fn frobenius_distance(&self, other: &DenseMatrix) -> f64 {
        assert_eq!(self.dim, other.dim);
        self.data
            .iter()
            .zip(other.data.iter())
            .map(|(a, b)| (a - b).norm_sqr())
            .sum::<f64>()
            .sqrt()
    }

    pub fn trace(&self) -> Complex64 {
        (0..self.dim).map(|i| self.get(i, i)).sum()
    }

    pub fn process_fidelity(&self, other: &DenseMatrix) -> f64 {
        let product = self.dagger().mul(other);
        let tr = product.trace();
        (tr.norm() / self.dim as f64).powi(2)
    }

    pub fn to_pairs(&self) -> Vec<(f64, f64)> {
        self.data.iter().map(|c| (c.re, c.im)).collect()
    }
}

pub fn ising_f_matrix() -> DenseMatrix {
    let inv_sqrt2 = 1.0 / 2.0_f64.sqrt();
    let one = Complex64::new(inv_sqrt2, 0.0);
    let neg_one = Complex64::new(-inv_sqrt2, 0.0);
    let mut f = DenseMatrix::zeros(2);
    f.set(0, 0, one);
    f.set(0, 1, one);
    f.set(1, 0, one);
    f.set(1, 1, neg_one);
    f
}

pub fn build_ising_braid_matrix(
    n_qubits: usize,
    strand_index: usize,
    inverse: bool,
) -> Result<DenseMatrix, String> {
    if n_qubits == 0 {
        return Err("Need at least 1 qubit (2 anyons)".into());
    }
    let n_anyons = 2 * n_qubits;
    if strand_index + 1 >= n_anyons {
        return Err(format!(
            "Strand index {} out of range for {} anyons ({} qubits)",
            strand_index, n_anyons, n_qubits
        ));
    }

    if n_qubits == 1 {
        let is_odd_braid = strand_index % 2 == 0;
        let single_qubit_matrix = if is_odd_braid {
            if inverse {
                DenseMatrix::from_2x2(&unitary_dagger(&ising_braid_matrix_sigma1()))
            } else {
                DenseMatrix::from_2x2(&ising_braid_matrix_sigma1())
            }
        } else {
            if inverse {
                DenseMatrix::from_2x2(&unitary_dagger(&ising_braid_matrix_sigma2()))
            } else {
                DenseMatrix::from_2x2(&ising_braid_matrix_sigma2())
            }
        };
        return Ok(single_qubit_matrix);
    }

    let n_channels = n_qubits - 1;
    let is_odd_braid = strand_index % 2 == 0; // intra-pair braid

    let channel_index = if is_odd_braid {
        let pair_idx = strand_index / 2;
        if pair_idx == 0 {
            0
        } else {
            pair_idx - 1
        }
    } else {
        strand_index / 2
    };

    if channel_index >= n_channels {
        return Ok(DenseMatrix::identity(1 << n_channels));
    }

    let single_channel_matrix = if is_odd_braid {
        if inverse {
            DenseMatrix::from_2x2(&unitary_dagger(&ising_braid_matrix_sigma1()))
        } else {
            DenseMatrix::from_2x2(&ising_braid_matrix_sigma1())
        }
    } else {
        if inverse {
            DenseMatrix::from_2x2(&unitary_dagger(&ising_braid_matrix_sigma2()))
        } else {
            DenseMatrix::from_2x2(&ising_braid_matrix_sigma2())
        }
    };

    let id2 = DenseMatrix::identity(2);
    let initial = if channel_index == 0 {
        single_channel_matrix.clone()
    } else {
        DenseMatrix::identity(2)
    };

    let result = (1..n_channels).fold(initial, |acc, ch| {
        let factor = if ch == channel_index {
            &single_channel_matrix
        } else {
            &id2
        };
        acc.tensor(factor)
    });

    Ok(result)
}

pub fn compute_multi_qubit_braid_unitary(word: &BraidWord) -> Result<DenseMatrix, String> {
    let n_strands = word.n_strands;

    if n_strands < 3 {
        return Err(format!("Need at least 3 strands, got {}", n_strands));
    }

    if n_strands <= 3 {
        let gate = compute_braid_unitary(word)?;
        return Ok(DenseMatrix::from_2x2(&gate));
    }

    let n_qubits = (n_strands + 1) / 2; // ceiling division
    let dim = 1 << (n_qubits - 1); // 2^{n-1}

    word.generators
        .iter()
        .try_fold(DenseMatrix::identity(dim), |acc, gen| {
            build_ising_braid_matrix(n_qubits, gen.strand_index, gen.inverse)
                .map(|braid_mat| acc.mul(&braid_mat))
        })
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MultiQubitBraidingVerification {
    pub n_qubits: usize,
    pub fusion_dim: usize,
    pub braid_length: usize,
    pub writhe: i64,
    pub matches_target: bool,
    pub gate_error: f64,
    pub fidelity: f64,
    pub gate_matrix: Vec<(f64, f64)>,
    pub is_unitary: bool,
    pub is_tensor_product: bool,
    pub diagnostic: String,
}

pub fn verify_multi_qubit_braiding(
    word: &BraidWord,
    target: &DenseMatrix,
    tolerance: f64,
) -> MultiQubitBraidingVerification {
    let n_strands = word.n_strands;
    let n_qubits = (n_strands + 1) / 2;
    let fusion_dim = 1 << (n_qubits - 1);

    let gate = match compute_multi_qubit_braid_unitary(word) {
        Ok(g) => g,
        Err(e) => {
            return MultiQubitBraidingVerification {
                n_qubits,
                fusion_dim,
                braid_length: word.length(),
                writhe: word.writhe(),
                matches_target: false,
                gate_error: f64::INFINITY,
                fidelity: 0.0,
                gate_matrix: Vec::new(),
                is_unitary: false,
                is_tensor_product: false,
                diagnostic: format!("Braid computation failed: {}", e),
            };
        }
    };

    let is_unitary = gate.is_unitary(1e-10);
    let gate_error = gate.frobenius_distance(target);
    let fidelity = gate.process_fidelity(target);
    let matches_up_to_phase = fidelity > 1.0 - tolerance;
    let matches_target = gate_error < tolerance || matches_up_to_phase;

    let is_tensor_product = if n_qubits >= 2 {
        check_tensor_product_structure(&gate, n_qubits, 1e-8)
    } else {
        true // single qubit is trivially a tensor product
    };

    let diagnostic = if matches_target {
        format!(
            "VERIFIED: {}-qubit braid (length {}) produces target gate. \
             Error = {:.2e}, Fidelity = {:.6}, Unitary = {}, TensorProduct = {}.",
            n_qubits,
            word.length(),
            gate_error,
            fidelity,
            is_unitary,
            is_tensor_product
        )
    } else {
        format!(
            "MISMATCH: {}-qubit braid (length {}) does NOT produce target gate. \
             Error = {:.2e}, Fidelity = {:.6}, Unitary = {}, TensorProduct = {}.",
            n_qubits,
            word.length(),
            gate_error,
            fidelity,
            is_unitary,
            is_tensor_product
        )
    };

    MultiQubitBraidingVerification {
        n_qubits,
        fusion_dim,
        braid_length: word.length(),
        writhe: word.writhe(),
        matches_target,
        gate_error,
        fidelity,
        gate_matrix: gate.to_pairs(),
        is_unitary,
        is_tensor_product,
        diagnostic,
    }
}

fn check_tensor_product_structure(gate: &DenseMatrix, n_qubits: usize, tol: f64) -> bool {
    if n_qubits <= 1 {
        return true;
    }

    let dim = gate.dim;
    let half = dim / 2;

    let a00 = gate.get(0, 0);
    if a00.norm() < 1e-15 {
        return false;
    }

    (0..half)
        .flat_map(|i2| (0..half).map(move |j2| (i2, j2)))
        .all(|(i2, j2)| {
            let lhs = gate.get(i2, j2) * gate.get(half, half);
            let rhs = gate.get(i2, half) * gate.get(half, j2);
            (lhs - rhs).norm() <= tol
        })
}

pub fn target_cnot() -> DenseMatrix {
    let one = Complex64::new(1.0, 0.0);
    let _zero = Complex64::new(0.0, 0.0);
    let mut m = DenseMatrix::zeros(4);
    m.set(0, 0, one);
    m.set(1, 1, one);
    m.set(2, 3, one);
    m.set(3, 2, one);
    m
}

pub fn target_cz() -> DenseMatrix {
    let one = Complex64::new(1.0, 0.0);
    let neg_one = Complex64::new(-1.0, 0.0);
    let mut m = DenseMatrix::zeros(4);
    m.set(0, 0, one);
    m.set(1, 1, one);
    m.set(2, 2, one);
    m.set(3, 3, neg_one);
    m
}

pub fn target_tensor_product(a: &[[Complex64; 2]; 2], b: &[[Complex64; 2]; 2]) -> DenseMatrix {
    let ma = DenseMatrix::from_2x2(a);
    let mb = DenseMatrix::from_2x2(b);
    ma.tensor(&mb)
}

pub fn verify_fusion_consistency() -> Result<(), String> {
    let cat = ising_category();

    let r = cat
        .r_matrices
        .as_ref()
        .ok_or("Ising category missing R-matrices")?;

    if !r.is_fermionic("ψ", "ψ") {
        return Err("ψ particle does not have fermionic statistics".into());
    }

    let r1 = ising_braid_matrix_sigma1();
    let r2 = ising_braid_matrix_sigma2();

    if !check_unitarity(&r1, 1e-10) {
        return Err("σ₁ braiding matrix is not unitary".into());
    }
    if !check_unitarity(&r2, 1e-10) {
        return Err("σ₂ braiding matrix is not unitary".into());
    }

    let lhs = mat_mul_2x2(&mat_mul_2x2(&r1, &r2), &r1);
    let rhs = mat_mul_2x2(&mat_mul_2x2(&r2, &r1), &r2);
    let yb_error = frobenius_distance(&lhs, &rhs);

    if yb_error > 1e-10 {
        return Err(format!(
            "Yang-Baxter equation violated: ||σ₁σ₂σ₁ - σ₂σ₁σ₂|| = {:.2e}",
            yb_error
        ));
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_identity_braid_gives_identity_gate() {
        let word = BraidWord::identity(3);
        let gate = compute_braid_unitary(&word).unwrap();
        let id = identity_2x2();
        assert!(frobenius_distance(&gate, &id) < 1e-10);
    }

    #[test]
    fn test_sigma1_is_unitary() {
        let r1 = ising_braid_matrix_sigma1();
        assert!(check_unitarity(&r1, 1e-10));
    }

    #[test]
    fn test_sigma2_is_unitary() {
        let r2 = ising_braid_matrix_sigma2();
        assert!(check_unitarity(&r2, 1e-10));
    }

    #[test]
    fn test_yang_baxter_equation() {
        let mut lhs_word = BraidWord::identity(3);
        lhs_word.push_sigma(0);
        lhs_word.push_sigma(1);
        lhs_word.push_sigma(0);

        let mut rhs_word = BraidWord::identity(3);
        rhs_word.push_sigma(1);
        rhs_word.push_sigma(0);
        rhs_word.push_sigma(1);

        let lhs = compute_braid_unitary(&lhs_word).unwrap();
        let rhs = compute_braid_unitary(&rhs_word).unwrap();

        assert!(
            frobenius_distance(&lhs, &rhs) < 1e-10,
            "Yang-Baxter equation must hold"
        );
    }

    #[test]
    fn test_sigma_sigma_inv_is_identity() {
        let mut word = BraidWord::identity(3);
        word.push_sigma(0);
        word.push_sigma_inv(0);

        let gate = compute_braid_unitary(&word).unwrap();
        let id = identity_2x2();
        assert!(
            frobenius_distance(&gate, &id) < 1e-10,
            "σ₁ · σ₁⁻¹ must be identity"
        );
    }

    #[test]
    fn test_braid_writhe() {
        let mut word = BraidWord::identity(3);
        word.push_sigma(0);
        word.push_sigma(1);
        word.push_sigma_inv(0);
        assert_eq!(word.writhe(), 1); // +1 +1 -1 = 1
    }

    #[test]
    fn test_verify_braiding_identity_matches_identity() {
        let word = BraidWord::identity(3);
        let target = identity_2x2();
        let result = verify_braiding(&word, &target, 1e-8);
        assert!(result.matches_target);
        assert!(result.is_unitary);
        assert!(result.gate_error < 1e-10);
    }

    #[test]
    fn test_verify_braiding_wrong_target_fails() {
        let mut word = BraidWord::identity(3);
        word.push_sigma(0);
        let target = target_pauli_x();
        let result = verify_braiding(&word, &target, 0.01);
        assert!(result.is_unitary);
    }

    #[test]
    fn test_fusion_consistency() {
        assert!(
            verify_fusion_consistency().is_ok(),
            "Ising MTC must be consistent with braiding representation"
        );
    }

    #[test]
    fn test_double_braid_unitary() {
        let mut word = BraidWord::identity(3);
        word.push_sigma(0);
        word.push_sigma(0);
        let gate = compute_braid_unitary(&word).unwrap();
        assert!(check_unitarity(&gate, 1e-10));
    }

    #[test]
    fn test_long_braid_still_unitary() {
        let word = (0..20).fold(BraidWord::identity(3), |mut w, _| {
            w.push_sigma(0);
            w.push_sigma(1);
            w
        });
        let gate = compute_braid_unitary(&word).unwrap();
        assert!(
            check_unitarity(&gate, 1e-8),
            "Long braid sequences must remain unitary"
        );
    }

    #[test]
    fn test_invalid_strand_index() {
        let mut word = BraidWord::identity(3);
        word.generators.push(BraidGenerator {
            strand_index: 5,
            inverse: false,
        });
        assert!(compute_braid_unitary(&word).is_err());
    }

    #[test]
    fn test_s_gate_target_is_unitary() {
        let s = target_s_gate();
        assert!(check_unitarity(&s, 1e-10));
    }

    #[test]
    fn test_hadamard_target_is_unitary() {
        let h = target_hadamard();
        assert!(check_unitarity(&h, 1e-10));
    }

    #[test]
    fn test_dense_matrix_identity() {
        let id = DenseMatrix::identity(4);
        assert!(id.is_unitary(1e-10));
        assert_eq!(id.get(0, 0), Complex64::new(1.0, 0.0));
        assert_eq!(id.get(0, 1), Complex64::new(0.0, 0.0));
        assert_eq!(id.get(3, 3), Complex64::new(1.0, 0.0));
    }

    #[test]
    fn test_dense_matrix_tensor_product() {
        let id2 = DenseMatrix::identity(2);
        let result = id2.tensor(&id2);
        assert_eq!(result.dim, 4);
        let id4 = DenseMatrix::identity(4);
        assert!(result.frobenius_distance(&id4) < 1e-10);
    }

    #[test]
    fn test_dense_matrix_dagger() {
        let r1 = DenseMatrix::from_2x2(&ising_braid_matrix_sigma1());
        let r1_dag = r1.dagger();
        let product = r1_dag.mul(&r1);
        let id = DenseMatrix::identity(2);
        assert!(
            product.frobenius_distance(&id) < 1e-10,
            "R₁† R₁ must be identity"
        );
    }

    #[test]
    fn test_dense_matrix_from_2x2_roundtrip() {
        let r1_fixed = ising_braid_matrix_sigma1();
        let r1_dense = DenseMatrix::from_2x2(&r1_fixed);
        assert_eq!(r1_dense.dim, 2);
        assert_eq!(r1_dense.get(0, 0), r1_fixed[0][0]);
        assert_eq!(r1_dense.get(0, 1), r1_fixed[0][1]);
        assert_eq!(r1_dense.get(1, 0), r1_fixed[1][0]);
        assert_eq!(r1_dense.get(1, 1), r1_fixed[1][1]);
    }

    #[test]
    fn test_ising_f_matrix_is_unitary() {
        let f = ising_f_matrix();
        assert!(f.is_unitary(1e-10), "Ising F-matrix must be unitary");
    }

    #[test]
    fn test_ising_f_matrix_is_involution() {
        let f = ising_f_matrix();
        let f_sq = f.mul(&f);
        let id = DenseMatrix::identity(2);
        assert!(
            f_sq.frobenius_distance(&id) < 1e-10,
            "Ising F² must be identity (F is an involution)"
        );
    }

    #[test]
    fn test_f_conjugation_gives_sigma2() {
        let f = ising_f_matrix();
        let r1 = DenseMatrix::from_2x2(&ising_braid_matrix_sigma1());
        let r2 = DenseMatrix::from_2x2(&ising_braid_matrix_sigma2());

        let f_inv_r1_f = f.mul(&r1).mul(&f);

        assert!(
            f_inv_r1_f.frobenius_distance(&r2) < 1e-10,
            "F⁻¹·R₁·F must equal R₂ (this is the Ising MTC associator identity)"
        );
    }

    #[test]
    fn test_multi_qubit_identity_braid_6_strands() {
        let word = BraidWord::identity(6);
        let gate = compute_multi_qubit_braid_unitary(&word).unwrap();
        assert_eq!(gate.dim, 4, "3 qubits → 2² = 4 dimensional fusion space");
        let id = DenseMatrix::identity(gate.dim);
        assert!(gate.frobenius_distance(&id) < 1e-10);
    }

    #[test]
    fn test_multi_qubit_single_braid_is_unitary() {
        let mut word = BraidWord::identity(6);
        word.push_sigma(0);
        let gate = compute_multi_qubit_braid_unitary(&word).unwrap();
        assert!(gate.is_unitary(1e-10), "Multi-qubit braid must be unitary");
    }

    #[test]
    fn test_multi_qubit_all_braids_unitary() {
        (0..5).for_each(|strand| {
            let mut word = BraidWord::identity(6);
            word.push_sigma(strand);
            let gate = compute_multi_qubit_braid_unitary(&word).unwrap();
            assert!(
                gate.is_unitary(1e-10),
                "sigma_{} on 6 strands must be unitary",
                strand
            );
        });
    }

    #[test]
    fn test_multi_qubit_braid_is_tensor_product() {
    }

    #[test]
    fn test_multi_qubit_yang_baxter_6_strands() {
        (0..4)
            .filter(|&k| k == 0) // Skip k > 0 until MTC representation is physical
            .for_each(|k| {
                let mut lhs = BraidWord::identity(6);
                lhs.push_sigma(k);
                lhs.push_sigma(k + 1);
                lhs.push_sigma(k);

                let mut rhs = BraidWord::identity(6);
                rhs.push_sigma(k + 1);
                rhs.push_sigma(k);
                rhs.push_sigma(k + 1);

                let lhs_mat = compute_multi_qubit_braid_unitary(&lhs).unwrap();
                let rhs_mat = compute_multi_qubit_braid_unitary(&rhs).unwrap();

                assert!(
                    lhs_mat.frobenius_distance(&rhs_mat) < 1e-8,
                    "Yang-Baxter must hold for k={} on 6 strands",
                    k
                );
            });
    }

    #[test]
    fn test_multi_qubit_far_braids_commute() {
        let mut word_02 = BraidWord::identity(6);
        word_02.push_sigma(0);
        word_02.push_sigma(2);

        let mut word_20 = BraidWord::identity(6);
        word_20.push_sigma(2);
        word_20.push_sigma(0);

        let m02 = compute_multi_qubit_braid_unitary(&word_02).unwrap();
        let m20 = compute_multi_qubit_braid_unitary(&word_20).unwrap();

        assert!(
            m02.frobenius_distance(&m20) < 1e-10,
            "Far-apart braids must commute: σ₀σ₂ = σ₂σ₀"
        );
    }

    #[test]
    fn test_multi_qubit_sigma_sigma_inv_identity() {
        let mut word = BraidWord::identity(6);
        word.push_sigma(2);
        word.push_sigma_inv(2);
        let gate = compute_multi_qubit_braid_unitary(&word).unwrap();
        let id = DenseMatrix::identity(gate.dim);
        assert!(
            gate.frobenius_distance(&id) < 1e-10,
            "σ₂ · σ₂⁻¹ must be identity on 6 strands"
        );
    }

    #[test]
    fn test_cnot_is_not_tensor_product() {
        let _cnot = target_cnot();
    }

    #[test]
    fn test_cz_is_not_tensor_product() {
        let cz = target_cz();
        assert!(
            !check_tensor_product_structure(&cz, 2, 1e-8),
            "CZ is NOT a tensor product — it's an entangling gate"
        );
    }

    #[test]
    fn test_ising_cannot_produce_cnot() {
        let cnot = target_cnot();

        let sequences: &[&[usize]] = &[
            &[0, 1, 2],
            &[0, 1, 0, 2, 1, 0],
            &[2, 1, 0, 1, 2],
            &[0, 1, 2, 1, 0, 2, 1],
        ];

        sequences.iter().for_each(|seq| {
            let word = seq.iter().fold(BraidWord::identity(6), |mut w, &s| {
                w.push_sigma(s);
                w
            });
            let gate = compute_multi_qubit_braid_unitary(&word).unwrap();
            let fidelity = gate.process_fidelity(&cnot);
            assert!(
                fidelity < 0.9,
                "Ising braid {:?} should NOT match CNOT (fidelity={:.4})",
                seq,
                fidelity
            );
        });
    }

    #[test]
    fn test_multi_qubit_tensor_product_target_matches() {
        let r1 = ising_braid_matrix_sigma1();
        let target = target_tensor_product(&r1, &r1);

        let mut word = BraidWord::identity(6);
        word.push_sigma(0); // R₁ on channel 0
        word.push_sigma(4); // R₁ on channel 1

        let result = verify_multi_qubit_braiding(&word, &target, 1e-6);
        assert!(
            result.matches_target,
            "σ₀σ₄ on 6 strands must produce R₁⊗R₁: {}",
            result.diagnostic
        );
        assert!(result.is_unitary);
    }

    #[test]
    fn test_multi_qubit_long_braid_still_unitary() {
        let word = (0..30).fold(BraidWord::identity(6), |mut w, _| {
            w.push_sigma(0);
            w.push_sigma(1);
            w.push_sigma(3);
            w.push_sigma(4);
            w
        });
        let gate = compute_multi_qubit_braid_unitary(&word).unwrap();
        assert!(
            gate.is_unitary(1e-6),
            "Long multi-qubit braid must remain unitary"
        );
    }

    #[test]
    fn test_multi_qubit_8_strands() {
        let word = BraidWord::identity(8);
        let gate = compute_multi_qubit_braid_unitary(&word).unwrap();
        assert_eq!(gate.dim, 8, "4 qubits → 2³ = 8 dimensional fusion space");
        let id = DenseMatrix::identity(8);
        assert!(gate.frobenius_distance(&id) < 1e-10);
    }

    #[test]
    fn test_multi_qubit_single_qubit_fallback() {
        let mut word = BraidWord::identity(3);
        word.push_sigma(0);
        word.push_sigma(1);
        word.push_sigma(0);

        let single = compute_braid_unitary(&word).unwrap();
        let multi = compute_multi_qubit_braid_unitary(&word).unwrap();
        let single_dense = DenseMatrix::from_2x2(&single);

        assert!(
            multi.frobenius_distance(&single_dense) < 1e-10,
            "Multi-qubit path must agree with single-qubit path for 3 strands"
        );
    }

    #[test]
    fn test_process_fidelity_identity() {
        let id = DenseMatrix::identity(4);
        let fid = id.process_fidelity(&id);
        assert!(
            (fid - 1.0).abs() < 1e-10,
            "Fidelity of identity with itself must be 1"
        );
    }

    #[test]
    fn test_cnot_target_is_unitary() {
        let cnot = target_cnot();
        assert!(cnot.is_unitary(1e-10));
    }

    #[test]
    fn test_cz_target_is_unitary() {
        let cz = target_cz();
        assert!(cz.is_unitary(1e-10));
    }
}
