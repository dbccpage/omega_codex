
use serde::{Deserialize, Serialize};

pub use crate::ascent::lambdas::l097::linear::Parity;

pub fn matrix_determinant(m: &[Vec<f64>]) -> f64 {
    let n = m.len();
    if n == 0 {
        return 1.0;
    }
    if n == 1 {
        return m[0][0];
    }
    if n == 2 {
        return m[0][0] * m[1][1] - m[0][1] * m[1][0];
    }

    let mut a: Vec<Vec<f64>> = m.to_vec();
    let mut sign = 1.0;

    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(k) => {
                    let mut max_val = a[k][k].abs();
                    let mut max_row = k;
                    {
                        let mut __iter = ((k + 1)..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(i) => {
                                    if a[i][k].abs() > max_val {
                                        max_val = a[i][k].abs();
                                        max_row = i;
                                    }
                                }
                                None => break,
                            }
                        }
                    }

                    if max_val < 1e-14 {
                        return 0.0; // Singular matrix
                    }

                    if max_row != k {
                        a.swap(k, max_row);
                        sign = -sign;
                    }

                    {
                        let mut __iter = ((k + 1)..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(i) => {
                                    let factor = a[i][k] / a[k][k];
                                    {
                                        let mut __iter = (k..n).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some(j) => {
                                                    a[i][j] -= factor * a[k][j];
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

    let mut det = sign;
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    det *= a[i][i];
                }
                None => break,
            }
        }
    }
    det
}

pub fn matrix_inverse(m: &[Vec<f64>]) -> Option<Vec<Vec<f64>>> {
    let n = m.len();
    if n == 0 {
        return Some(vec![]);
    }

    let mut aug: Vec<Vec<f64>> = m
        .iter()
        .enumerate()
        .map(|(i, row)| {
            let mut new_row = row.clone();
            {
                let mut __iter = (0..n).into_iter();
                loop {
                    match __iter.next() {
                        Some(j) => {
                            new_row.push(if i == j { 1.0 } else { 0.0 });
                        }
                        None => break,
                    }
                }
            }
            new_row
        })
        .collect();

    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(k) => {
                    let mut max_val = aug[k][k].abs();
                    let mut max_row = k;
                    {
                        let mut __iter = ((k + 1)..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(i) => {
                                    if aug[i][k].abs() > max_val {
                                        max_val = aug[i][k].abs();
                                        max_row = i;
                                    }
                                }
                                None => break,
                            }
                        }
                    }

                    if max_val < 1e-14 {
                        return None; // Singular
                    }

                    if max_row != k {
                        aug.swap(k, max_row);
                    }

                    let pivot = aug[k][k];
                    {
                        let mut __iter = (0..(2 * n)).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    aug[k][j] /= pivot;
                                }
                                None => break,
                            }
                        }
                    }

                    {
                        let mut __iter = (0..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(i) => {
                                    if i != k {
                                        let factor = aug[i][k];
                                        {
                                            let mut __iter = (0..(2 * n)).into_iter();
                                            loop {
                                                match __iter.next() {
                                                    Some(j) => {
                                                        aug[i][j] -= factor * aug[k][j];
                                                    }
                                                    None => break,
                                                }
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

    let inv: Vec<Vec<f64>> = aug.iter().map(|row| row[n..].to_vec()).collect();
    Some(inv)
}

pub fn matrix_multiply(a: &[Vec<f64>], b: &[Vec<f64>]) -> Vec<Vec<f64>> {
    if a.is_empty() || b.is_empty() {
        return vec![];
    }
    let m = a.len();
    let n = a[0].len();
    let p = b[0].len();

    let mut result = vec![vec![0.0; p]; m];
    {
        let mut __iter = (0..m).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..p).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                let mut __iter = (0..n).into_iter();
                                loop {
                                    match __iter.next() {
                                        Some(k) => {
                                            result[i][j] += a[i][k] * b[k][j];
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
    result
}

pub fn matrix_subtract(a: &[Vec<f64>], b: &[Vec<f64>]) -> Vec<Vec<f64>> {
    a.iter()
        .zip(b.iter())
        .map(|(row_a, row_b)| row_a.iter().zip(row_b.iter()).map(|(x, y)| x - y).collect())
        .collect()
}

fn matrix_add(a: &[Vec<f64>], b: &[Vec<f64>]) -> Vec<Vec<f64>> {
    a.iter()
        .zip(b.iter())
        .map(|(row_a, row_b)| row_a.iter().zip(row_b.iter()).map(|(x, y)| x + y).collect())
        .collect()
}

fn matrix_scale(s: f64, m: &[Vec<f64>]) -> Vec<Vec<f64>> {
    m.iter()
        .map(|row| row.iter().map(|x| s * x).collect())
        .collect()
}

fn matrix_trace(m: &[Vec<f64>]) -> f64 {
    let mut t = 0.0;
    {
        let mut __iter = (m.iter().enumerate()).into_iter();
        loop {
            match __iter.next() {
                Some((i, row)) => {
                    if i < row.len() {
                        t += row[i];
                    }
                }
                None => break,
            }
        }
    }
    t
}

#[allow(dead_code)]
fn identity_matrix(n: usize) -> Vec<Vec<f64>> {
    let mut m = vec![vec![0.0; n]; n];
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    m[i][i] = 1.0;
                }
                None => break,
            }
        }
    }
    m
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SuperMatrix {
    pub data: Vec<Vec<f64>>,
    pub even_dim: usize,
    pub odd_dim: usize,
}

impl SuperMatrix {
    pub fn new(even_dim: usize, odd_dim: usize) -> Self {
        let total = even_dim + odd_dim;
        Self {
            data: vec![vec![0.0; total]; total],
            even_dim,
            odd_dim,
        }
    }

    pub fn identity(even_dim: usize, odd_dim: usize) -> Self {
        let total = even_dim + odd_dim;
        let mut data = vec![vec![0.0; total]; total];
        {
            let mut __iter = (0..total).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        data[i][i] = 1.0;
                    }
                    None => break,
                }
            }
        }
        Self {
            data,
            even_dim,
            odd_dim,
        }
    }

    pub fn from_blocks(a: &[Vec<f64>], b: &[Vec<f64>], c: &[Vec<f64>], d: &[Vec<f64>]) -> Self {
        let even_dim = a.len();
        let odd_dim = d.len();
        let total = even_dim + odd_dim;

        let mut data = vec![vec![0.0; total]; total];

        {
            let mut __iter = (0..even_dim).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..even_dim).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    data[i][j] = a[i][j];
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }

        {
            let mut __iter = (0..even_dim).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..odd_dim).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    data[i][even_dim + j] = b[i][j];
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }

        {
            let mut __iter = (0..odd_dim).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..even_dim).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    data[even_dim + i][j] = c[i][j];
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }

        {
            let mut __iter = (0..odd_dim).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..odd_dim).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    data[even_dim + i][even_dim + j] = d[i][j];
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }

        Self {
            data,
            even_dim,
            odd_dim,
        }
    }

    pub fn blocks(&self) -> (Vec<Vec<f64>>, Vec<Vec<f64>>, Vec<Vec<f64>>, Vec<Vec<f64>>) {
        let ed = self.even_dim;
        let od = self.odd_dim;

        let a: Vec<Vec<f64>> = (0..ed)
            .map(|i| (0..ed).map(|j| self.data[i][j]).collect())
            .collect();

        let b: Vec<Vec<f64>> = (0..ed)
            .map(|i| (0..od).map(|j| self.data[i][ed + j]).collect())
            .collect();

        let c: Vec<Vec<f64>> = (0..od)
            .map(|i| (0..ed).map(|j| self.data[ed + i][j]).collect())
            .collect();

        let d: Vec<Vec<f64>> = (0..od)
            .map(|i| (0..od).map(|j| self.data[ed + i][ed + j]).collect())
            .collect();

        (a, b, c, d)
    }

    pub fn total_dim(&self) -> usize {
        self.even_dim + self.odd_dim
    }

    pub fn supertrace(&self) -> f64 {
        let (a, _, _, d) = self.blocks();
        matrix_trace(&a) - matrix_trace(&d)
    }

    pub fn berezinian(&self) -> Option<f64> {
        let (a, b, c, d) = self.blocks();

        if self.odd_dim == 0 {
            return Some(matrix_determinant(&a));
        }

        if self.even_dim == 0 {
            let det_d = matrix_determinant(&d);
            if det_d.abs() < 1e-14 {
                return None;
            }
            return Some(1.0 / det_d);
        }

        let det_d = matrix_determinant(&d);
        if det_d.abs() < 1e-14 {
            return None; // D is singular
        }

        let d_inv = matrix_inverse(&d)?;

        let b_dinv = matrix_multiply(&b, &d_inv);
        let b_dinv_c = matrix_multiply(&b_dinv, &c);

        let schur = matrix_subtract(&a, &b_dinv_c);

        let det_schur = matrix_determinant(&schur);

        Some(det_schur / det_d)
    }

    pub fn super_multiply(&self, other: &SuperMatrix) -> SuperMatrix {
        assert_eq!(self.even_dim, other.even_dim);
        assert_eq!(self.odd_dim, other.odd_dim);

        let data = matrix_multiply(&self.data, &other.data);
        SuperMatrix {
            data,
            even_dim: self.even_dim,
            odd_dim: self.odd_dim,
        }
    }

    pub fn super_commutator(&self, other: &SuperMatrix) -> SuperMatrix {
        let mn = self.super_multiply(other);
        let nm = other.super_multiply(self);

        let sign = match (self.parity(), other.parity()) {
            (Some(Parity::Odd), Some(Parity::Odd)) => -1.0,
            _ => 1.0,
        };

        let data: Vec<Vec<f64>> = mn
            .data
            .iter()
            .zip(nm.data.iter())
            .map(|(row_mn, row_nm)| {
                row_mn
                    .iter()
                    .zip(row_nm.iter())
                    .map(|(x, y)| x - sign * y)
                    .collect()
            })
            .collect();

        SuperMatrix {
            data,
            even_dim: self.even_dim,
            odd_dim: self.odd_dim,
        }
    }

    pub fn transpose(&self) -> SuperMatrix {
        let (a, b, c, d) = self.blocks();

        let a_t = transpose_block(&a);
        let b_t = transpose_block(&b);
        let c_t = transpose_block(&c);
        let d_t = transpose_block(&d);

        let neg_c_t = matrix_scale(-1.0, &c_t);

        SuperMatrix::from_blocks(&a_t, &neg_c_t, &b_t, &d_t)
    }

    pub fn is_even(&self) -> bool {
        let (_, b, c, _) = self.blocks();
        is_zero_block(&b) && is_zero_block(&c)
    }

    pub fn is_odd(&self) -> bool {
        let (a, _, _, d) = self.blocks();
        is_zero_block(&a) && is_zero_block(&d)
    }

    pub fn parity(&self) -> Option<Parity> {
        if self.is_even() {
            Some(Parity::Even)
        } else if self.is_odd() {
            Some(Parity::Odd)
        } else {
            None
        }
    }

    pub fn add(&self, other: &SuperMatrix) -> SuperMatrix {
        assert_eq!(self.even_dim, other.even_dim);
        assert_eq!(self.odd_dim, other.odd_dim);

        let data = matrix_add(&self.data, &other.data);
        SuperMatrix {
            data,
            even_dim: self.even_dim,
            odd_dim: self.odd_dim,
        }
    }

    pub fn scale(&self, s: f64) -> SuperMatrix {
        let data = matrix_scale(s, &self.data);
        SuperMatrix {
            data,
            even_dim: self.even_dim,
            odd_dim: self.odd_dim,
        }
    }
}

fn transpose_block(m: &[Vec<f64>]) -> Vec<Vec<f64>> {
    if m.is_empty() {
        return vec![];
    }
    let rows = m.len();
    let cols = m[0].len();
    let mut t = vec![vec![0.0; rows]; cols];
    {
        let mut __iter = (0..rows).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = (0..cols).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                t[j][i] = m[i][j];
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    t
}

fn is_zero_block(m: &[Vec<f64>]) -> bool {
    const TOL: f64 = 1e-12;
    {
        let mut __iter = (m).into_iter();
        loop {
            match __iter.next() {
                Some(row) => {
                    let mut __iter = (row).into_iter();
                    loop {
                        match __iter.next() {
                            Some(&val) => {
                                if val.abs() > TOL {
                                    return false;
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
    true
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SuperLieAlgebra {
    pub even_dim: usize,
    pub odd_dim: usize,
    pub structure_constants: Vec<Vec<Vec<f64>>>,
    pub name: String,
}

impl SuperLieAlgebra {
    pub fn total_dim(&self) -> usize {
        self.even_dim + self.odd_dim
    }

    pub fn bracket(&self, x: &[f64], y: &[f64]) -> Vec<f64> {
        let n = self.total_dim();
        let mut result = vec![0.0; n];

        {
            let mut __iter = (0..n).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut __iter = (0..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    let mut __iter = (0..n).into_iter();
                                    loop {
                                        match __iter.next() {
                                            Some(k) => {
                                                result[k] +=
                                                    self.structure_constants[i][j][k] * x[i] * y[j];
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
        result
    }

    pub fn ad_matrix(&self, x: &[f64]) -> Vec<Vec<f64>> {
        let n = self.total_dim();
        let mut ad = vec![vec![0.0; n]; n];

        {
            let mut __iter = (0..n).into_iter();
            loop {
                match __iter.next() {
                    Some(j) => {
                        let mut __iter = (0..n).into_iter();
                        loop {
                            match __iter.next() {
                                Some(k) => {
                                    let mut __iter = (0..n).into_iter();
                                    loop {
                                        match __iter.next() {
                                            Some(i) => {
                                                ad[k][j] +=
                                                    self.structure_constants[i][j][k] * x[i];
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
        ad
    }

    fn super_trace_matrix(&self, m: &[Vec<f64>]) -> f64 {
        let mut trace_even = 0.0;
        let mut trace_odd = 0.0;

        {
            let mut __iter = (0..self.even_dim).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        trace_even += m[i][i];
                    }
                    None => break,
                }
            }
        }
        {
            let mut __iter = (0..self.odd_dim).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        trace_odd += m[self.even_dim + i][self.even_dim + i];
                    }
                    None => break,
                }
            }
        }

        trace_even - trace_odd
    }

    pub fn super_killing_form(&self, x: &[f64], y: &[f64]) -> f64 {
        let ad_x = self.ad_matrix(x);
        let ad_y = self.ad_matrix(y);
        let ad_xy = matrix_multiply(&ad_x, &ad_y);
        self.super_trace_matrix(&ad_xy)
    }

    pub fn super_killing_matrix(&self) -> Vec<Vec<f64>> {
        let n = self.total_dim();
        let mut b = vec![vec![0.0; n]; n];

        {
            let mut __iter = (0..n).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let mut ei = vec![0.0; n];
                        ei[i] = 1.0;

                        {
                            let mut __iter = (0..n).into_iter();
                            loop {
                                match __iter.next() {
                                    Some(j) => {
                                        let mut ej = vec![0.0; n];
                                        ej[j] = 1.0;

                                        b[i][j] = self.super_killing_form(&ei, &ej);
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
        b
    }

    pub fn is_semisimple(&self) -> bool {
        let b = self.super_killing_matrix();
        let det = matrix_determinant(&b);
        det.abs() > 1e-10
    }

    pub fn osp_1_2() -> Self {
        let even_dim = 3; // H, E, F (indices 0, 1, 2)
        let odd_dim = 2; // Q+, Q- (indices 3, 4)
        let n = even_dim + odd_dim;

        let mut c = vec![vec![vec![0.0; n]; n]; n];

        c[0][1][1] = 2.0;
        c[1][0][1] = -2.0;

        c[0][2][2] = -2.0;
        c[2][0][2] = 2.0;

        c[1][2][0] = 1.0;
        c[2][1][0] = -1.0;

        c[0][3][3] = 1.0;
        c[3][0][3] = -1.0;

        c[0][4][4] = -1.0;
        c[4][0][4] = 1.0;

        c[1][4][3] = 1.0;
        c[4][1][3] = -1.0;

        c[2][3][4] = 1.0;
        c[3][2][4] = -1.0;

        c[3][4][0] = 0.5;
        c[4][3][0] = 0.5;

        c[3][3][1] = 1.0;

        c[4][4][2] = -1.0;

        Self {
            even_dim,
            odd_dim,
            structure_constants: c,
            name: "osp(1|2)".to_string(),
        }
    }

    pub fn gl_1_1() -> Self {
        let even_dim = 2; // E, F (indices 0, 1)
        let odd_dim = 2; // psi, psi_bar (indices 2, 3)
        let n = even_dim + odd_dim;

        let mut c = vec![vec![vec![0.0; n]; n]; n];

        c[0][2][2] = 1.0;
        c[2][0][2] = -1.0;

        c[0][3][3] = -1.0;
        c[3][0][3] = 1.0;

        c[2][3][0] = 1.0;
        c[2][3][1] = 1.0;
        c[3][2][0] = 1.0;
        c[3][2][1] = 1.0;

        Self {
            even_dim,
            odd_dim,
            structure_constants: c,
            name: "gl(1|1)".to_string(),
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SuperVielbein {
    pub bosonic_dim: usize,
    pub fermionic_dim: usize,
    pub frame: SuperMatrix,
}

impl SuperVielbein {
    pub fn super_metric(&self) -> SuperMatrix {
        let e_t = self.frame.transpose();

        let total = self.frame.total_dim();
        let mut eta_data = vec![vec![0.0; total]; total];
        {
            let mut __iter = (0..self.bosonic_dim).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        eta_data[i][i] = 1.0;
                    }
                    None => break,
                }
            }
        }
        {
            let mut __iter = (0..self.fermionic_dim).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        eta_data[self.bosonic_dim + i][self.bosonic_dim + i] = -1.0;
                    }
                    None => break,
                }
            }
        }
        let eta = SuperMatrix {
            data: eta_data,
            even_dim: self.bosonic_dim,
            odd_dim: self.fermionic_dim,
        };

        let eta_e = eta.super_multiply(&self.frame);
        e_t.super_multiply(&eta_e)
    }

    pub fn super_torsion_scalar(&self) -> f64 {
        let id = SuperMatrix::identity(self.bosonic_dim, self.fermionic_dim);
        let diff = matrix_subtract(&self.frame.data, &id.data);

        let mut norm_sq = 0.0;
        {
            let mut __iter = (&diff).into_iter();
            loop {
                match __iter.next() {
                    Some(row) => {
                        let mut __iter = (row).into_iter();
                        loop {
                            match __iter.next() {
                                Some(&val) => {
                                    norm_sq += val * val;
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        norm_sq
    }

    pub fn inverse(&self) -> Option<SuperVielbein> {
        let inv_data = matrix_inverse(&self.frame.data)?;
        Some(SuperVielbein {
            bosonic_dim: self.bosonic_dim,
            fermionic_dim: self.fermionic_dim,
            frame: SuperMatrix {
                data: inv_data,
                even_dim: self.bosonic_dim,
                odd_dim: self.fermionic_dim,
            },
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum MajoranaMethod {
    ReflectionPositivity,
    KramersPositivity,
    None,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MajoranaPositivityResult {
    pub is_sign_free: bool,
    pub method: MajoranaMethod,
    pub evidence: String,
}

pub fn check_majorana_positivity(hamiltonian: &SuperMatrix) -> MajoranaPositivityResult {
    let (a, _b, _c, d) = hamiltonian.blocks();

    let bosonic_stoquastic = check_stoquastic_block(&a);
    let fermionic_stoquastic = check_stoquastic_block(&d);

    if bosonic_stoquastic && fermionic_stoquastic {

        let has_kramers = check_kramers_structure(hamiltonian);

        if has_kramers {
            return MajoranaPositivityResult {
                is_sign_free: true,
                method: MajoranaMethod::KramersPositivity,
                evidence: "Hamiltonian has Kramers structure with T^2 = -1".to_string(),
            };
        }

        return MajoranaPositivityResult {
            is_sign_free: true,
            method: MajoranaMethod::ReflectionPositivity,
            evidence: "Off-diagonal matrix elements are non-positive in both sectors".to_string(),
        };
    }

    let frustration_measure = compute_frustration(&a, &d);

    MajoranaPositivityResult {
        is_sign_free: false,
        method: MajoranaMethod::None,
        evidence: format!(
            "Positive off-diagonal elements detected. Frustration measure: {:.4}",
            frustration_measure
        ),
    }
}

fn check_stoquastic_block(m: &[Vec<f64>]) -> bool {
    const TOL: f64 = 1e-12;
    {
        let mut __iter = (m.iter().enumerate()).into_iter();
        loop {
            match __iter.next() {
                Some((i, row)) => {
                    let mut __iter = (row.iter().enumerate()).into_iter();
                    loop {
                        match __iter.next() {
                            Some((j, &val)) => {
                                if i != j && val > TOL {
                                    return false;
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
    true
}

fn check_kramers_structure(h: &SuperMatrix) -> bool {
    if !h.odd_dim.is_multiple_of(2) {
        return false;
    }

    let (a, b, c, d) = h.blocks();

    if h.odd_dim >= 2 {
        {
            let mut __iter = (0..(h.odd_dim / 2)).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        let i1 = 2 * i;
                        let i2 = 2 * i + 1;
                        if (d[i1][i1] - d[i2][i2]).abs() > 1e-10 {
                            return false;
                        }
                    }
                    None => break,
                }
            }
        }
    }

    let c_t = transpose_block(&c);
    {
        let mut __iter = (0..a.len()).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    {
                        let mut __iter = (0..c_t.first().map_or(0, |r| r.len())).into_iter();
                        loop {
                            match __iter.next() {
                                Some(j) => {
                                    if i < b.len()
                                        && j < b.first().map_or(0, |r| r.len())
                                        && (b[i][j] + c_t[i][j]).abs() > 1e-10
                                    {
                                        return false;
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

    true
}

fn compute_frustration(a: &[Vec<f64>], d: &[Vec<f64>]) -> f64 {
    let mut positive_offdiag = 0.0;
    let mut total_offdiag = 0.0;

    {
        let mut __iter = (a.iter().enumerate()).into_iter();
        loop {
            match __iter.next() {
                Some((i, row)) => {
                    let mut __iter = (row.iter().enumerate()).into_iter();
                    loop {
                        match __iter.next() {
                            Some((j, &val)) => {
                                if i != j {
                                    total_offdiag += val.abs();
                                    if val > 0.0 {
                                        positive_offdiag += val;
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

    {
        let mut __iter = (d.iter().enumerate()).into_iter();
        loop {
            match __iter.next() {
                Some((i, row)) => {
                    let mut __iter = (row.iter().enumerate()).into_iter();
                    loop {
                        match __iter.next() {
                            Some((j, &val)) => {
                                if i != j {
                                    total_offdiag += val.abs();
                                    if val > 0.0 {
                                        positive_offdiag += val;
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

    if total_offdiag < 1e-14 {
        0.0
    } else {
        positive_offdiag / total_offdiag
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const TOL: f64 = 1e-10;

    fn approx_eq(a: f64, b: f64) -> bool {
        (a - b).abs() < TOL
    }

    fn matrices_approx_eq(a: &[Vec<f64>], b: &[Vec<f64>]) -> bool {
        if a.len() != b.len() {
            return false;
        }
        {
            let mut __iter = (a.iter().zip(b.iter())).into_iter();
            loop {
                match __iter.next() {
                    Some((row_a, row_b)) => {
                        if row_a.len() != row_b.len() {
                            return false;
                        }
                        {
                            let mut __iter = (row_a.iter().zip(row_b.iter())).into_iter();
                            loop {
                                match __iter.next() {
                                    Some((&va, &vb)) => {
                                        if !approx_eq(va, vb) {
                                            return false;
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
        true
    }

    #[test]
    fn test_identity_times_identity() {
        let id = SuperMatrix::identity(2, 2);
        let result = id.super_multiply(&id);
        assert!(matrices_approx_eq(&result.data, &id.data));
    }

    #[test]
    fn test_blocks_roundtrip() {
        let a = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        let b = vec![vec![5.0, 6.0], vec![7.0, 8.0]];
        let c = vec![vec![9.0, 10.0], vec![11.0, 12.0]];
        let d = vec![vec![13.0, 14.0], vec![15.0, 16.0]];

        let sm = SuperMatrix::from_blocks(&a, &b, &c, &d);
        let (a2, b2, c2, d2) = sm.blocks();

        assert!(matrices_approx_eq(&a, &a2));
        assert!(matrices_approx_eq(&b, &b2));
        assert!(matrices_approx_eq(&c, &c2));
        assert!(matrices_approx_eq(&d, &d2));
    }

    #[test]
    fn test_supertrace_identity() {
        let id = SuperMatrix::identity(3, 2);
        assert!(approx_eq(id.supertrace(), 3.0 - 2.0));

        let id2 = SuperMatrix::identity(5, 3);
        assert!(approx_eq(id2.supertrace(), 5.0 - 3.0));
    }

    #[test]
    fn test_supertrace_linearity() {
        let a_block = vec![vec![1.0, 0.0], vec![0.0, 2.0]];
        let b_block = vec![vec![0.0], vec![0.0]];
        let c_block = vec![vec![0.0, 0.0]];
        let d_block = vec![vec![3.0]];

        let m = SuperMatrix::from_blocks(&a_block, &b_block, &c_block, &d_block);

        let a2 = vec![vec![4.0, 0.0], vec![0.0, 5.0]];
        let d2 = vec![vec![6.0]];
        let n = SuperMatrix::from_blocks(&a2, &b_block, &c_block, &d2);

        let alpha = 2.0;
        let beta = 3.0;

        let am = m.scale(alpha);
        let bn = n.scale(beta);
        let sum = am.add(&bn);

        let str_sum = sum.supertrace();
        let expected = alpha * m.supertrace() + beta * n.supertrace();

        assert!(approx_eq(str_sum, expected));
    }

    #[test]
    fn test_berezinian_identity() {
        let id = SuperMatrix::identity(2, 2);
        assert!(approx_eq(id.berezinian().unwrap(), 1.0));

        let id2 = SuperMatrix::identity(3, 1);
        assert!(approx_eq(id2.berezinian().unwrap(), 1.0));
    }

    #[test]
    fn test_berezinian_block_diagonal() {
        let a = vec![vec![2.0, 0.0], vec![0.0, 3.0]];
        let b = vec![vec![0.0], vec![0.0]];
        let c = vec![vec![0.0, 0.0]];
        let d = vec![vec![5.0]];

        let sm = SuperMatrix::from_blocks(&a, &b, &c, &d);
        let ber = sm.berezinian().unwrap();

        assert!(approx_eq(ber, 6.0 / 5.0));
    }

    #[test]
    fn test_berezinian_multiplicativity() {
        let a1 = vec![vec![2.0, 1.0], vec![0.0, 3.0]];
        let d1 = vec![vec![2.0]];
        let b1 = vec![vec![0.0], vec![0.0]];
        let c1 = vec![vec![0.0, 0.0]];
        let m = SuperMatrix::from_blocks(&a1, &b1, &c1, &d1);

        let a2 = vec![vec![1.0, 1.0], vec![0.0, 2.0]];
        let d2 = vec![vec![3.0]];
        let n = SuperMatrix::from_blocks(&a2, &b1, &c1, &d2);

        let mn = m.super_multiply(&n);

        let ber_m = m.berezinian().unwrap();
        let ber_n = n.berezinian().unwrap();
        let ber_mn = mn.berezinian().unwrap();

        assert!(approx_eq(ber_mn, ber_m * ber_n));
    }

    #[test]
    fn test_berezinian_singular_d() {
        let a = vec![vec![1.0, 0.0], vec![0.0, 1.0]];
        let b = vec![vec![0.0, 0.0], vec![0.0, 0.0]];
        let c = vec![vec![0.0, 0.0], vec![0.0, 0.0]];
        let d = vec![vec![0.0, 0.0], vec![0.0, 0.0]]; // Singular

        let sm = SuperMatrix::from_blocks(&a, &b, &c, &d);
        assert!(sm.berezinian().is_none());
    }

    #[test]
    fn test_super_commutator_even() {
        let a1 = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        let a2 = vec![vec![5.0, 6.0], vec![7.0, 8.0]];
        let zero = vec![vec![0.0]];
        let d_zero = vec![vec![0.0]];

        let m = SuperMatrix::from_blocks(&a1, &zero, &transpose_block(&zero), &d_zero);
        let n = SuperMatrix::from_blocks(&a2, &zero, &transpose_block(&zero), &d_zero);

        let comm = m.super_commutator(&n);

        let mn = m.super_multiply(&n);
        let nm = n.super_multiply(&m);
        let expected = matrix_subtract(&mn.data, &nm.data);

        assert!(matrices_approx_eq(&comm.data, &expected));
    }

    #[test]
    fn test_super_commutator_odd_anticomm() {
        let zero22 = vec![vec![0.0, 0.0], vec![0.0, 0.0]];
        let b1 = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        let c1 = vec![vec![5.0, 6.0], vec![7.0, 8.0]];

        let m = SuperMatrix::from_blocks(&zero22, &b1, &c1, &zero22);

        let b2 = vec![vec![2.0, 1.0], vec![4.0, 3.0]];
        let c2 = vec![vec![6.0, 5.0], vec![8.0, 7.0]];

        let n = SuperMatrix::from_blocks(&zero22, &b2, &c2, &zero22);

        assert!(m.is_odd());
        assert!(n.is_odd());

        let comm_mn = m.super_commutator(&n);
        let comm_nm = n.super_commutator(&m);

        assert!(matrices_approx_eq(&comm_mn.data, &comm_nm.data));
    }

    #[test]
    fn test_super_commutator_formula() {
        let a1 = vec![vec![1.0, 0.0], vec![0.0, 2.0]];
        let zero_b = vec![vec![0.0, 0.0], vec![0.0, 0.0]];
        let zero_c = vec![vec![0.0, 0.0], vec![0.0, 0.0]];
        let d1 = vec![vec![3.0, 0.0], vec![0.0, 4.0]];

        let even = SuperMatrix::from_blocks(&a1, &zero_b, &zero_c, &d1);
        assert!(even.is_even());

        let zero22 = vec![vec![0.0, 0.0], vec![0.0, 0.0]];
        let b2 = vec![vec![1.0, 1.0], vec![1.0, 1.0]];
        let c2 = vec![vec![1.0, 1.0], vec![1.0, 1.0]];

        let odd = SuperMatrix::from_blocks(&zero22, &b2, &c2, &zero22);
        assert!(odd.is_odd());

        let comm = even.super_commutator(&odd);

        let eo = even.super_multiply(&odd);
        let oe = odd.super_multiply(&even);
        let expected = matrix_subtract(&eo.data, &oe.data);

        assert!(matrices_approx_eq(&comm.data, &expected));
    }

    #[test]
    fn test_super_transpose_involution() {
        let a = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        let b = vec![vec![5.0, 6.0], vec![7.0, 8.0]];
        let c = vec![vec![9.0, 10.0], vec![11.0, 12.0]];
        let d = vec![vec![13.0, 14.0], vec![15.0, 16.0]];

        let m = SuperMatrix::from_blocks(&a, &b, &c, &d);
        let m_t = m.transpose();
        let m_tt = m_t.transpose();

        assert!(matrices_approx_eq(&m.data, &m_tt.data));
    }

    #[test]
    fn test_parity_detection() {
        let a = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        let zero_b = vec![vec![0.0], vec![0.0]];
        let zero_c = vec![vec![0.0, 0.0]];
        let d = vec![vec![5.0]];

        let even = SuperMatrix::from_blocks(&a, &zero_b, &zero_c, &d);
        assert_eq!(even.parity(), Some(Parity::Even));

        let zero22 = vec![vec![0.0, 0.0], vec![0.0, 0.0]];
        let b = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        let c = vec![vec![5.0, 6.0], vec![7.0, 8.0]];

        let odd = SuperMatrix::from_blocks(&zero22, &b, &c, &zero22);
        assert_eq!(odd.parity(), Some(Parity::Odd));

        let mixed = SuperMatrix::from_blocks(&a, &b, &c, &d);
        assert_eq!(mixed.parity(), None);
    }

    #[test]
    fn test_osp_bracket() {
        let osp = SuperLieAlgebra::osp_1_2();

        let h = vec![1.0, 0.0, 0.0, 0.0, 0.0];
        let e = vec![0.0, 1.0, 0.0, 0.0, 0.0];
        let result = osp.bracket(&h, &e);

        assert!(approx_eq(result[1], 2.0)); // E coefficient
        {
            let mut __iter = (result.iter().enumerate()).into_iter();
            loop {
                match __iter.next() {
                    Some((i, &r)) => {
                        if i != 1 {
                            assert!(approx_eq(r, 0.0));
                        }
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_gl_bracket() {
        let gl = SuperLieAlgebra::gl_1_1();

        let e_vec = vec![1.0, 0.0, 0.0, 0.0];
        let psi = vec![0.0, 0.0, 1.0, 0.0];
        let result = gl.bracket(&e_vec, &psi);

        assert!(approx_eq(result[2], 1.0)); // psi coefficient
    }

    #[test]
    fn test_killing_symmetry() {
        let osp = SuperLieAlgebra::osp_1_2();

        let x = vec![1.0, 2.0, -1.0, 0.5, 0.3];
        let y = vec![0.5, -1.0, 2.0, 0.1, -0.2];

        let bxy = osp.super_killing_form(&x, &y);
        let byx = osp.super_killing_form(&y, &x);

        assert!(approx_eq(bxy, byx));
    }

    #[test]
    fn test_killing_uses_supertrace() {
        let osp = SuperLieAlgebra::osp_1_2();

        let x = vec![1.0, 0.0, 0.0, 0.0, 0.0]; // H
        let y = vec![1.0, 0.0, 0.0, 0.0, 0.0]; // H

        let ad_x = osp.ad_matrix(&x);
        let ad_y = osp.ad_matrix(&y);
        let ad_xy = matrix_multiply(&ad_x, &ad_y);

        let ordinary_trace = matrix_trace(&ad_xy);
        let super_trace = osp.super_trace_matrix(&ad_xy);

        let killing = osp.super_killing_form(&x, &y);
        assert!(approx_eq(killing, super_trace));
    }

    #[test]
    fn test_osp_semisimple() {
        let osp = SuperLieAlgebra::osp_1_2();
        assert!(osp.is_semisimple());
    }

    #[test]
    fn test_gl_not_semisimple() {
        let gl = SuperLieAlgebra::gl_1_1();
        assert!(!gl.is_semisimple());
    }

    #[test]
    fn test_super_metric() {
        let frame = SuperMatrix::identity(2, 1);
        let vielbein = SuperVielbein {
            bosonic_dim: 2,
            fermionic_dim: 1,
            frame,
        };

        let g = vielbein.super_metric();

        assert!(approx_eq(g.data[0][0], 1.0));
        assert!(approx_eq(g.data[1][1], 1.0));
        assert!(approx_eq(g.data[2][2], -1.0));
    }

    #[test]
    fn test_determinant() {
        let m2 = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        assert!(approx_eq(matrix_determinant(&m2), -2.0));

        let m3 = vec![
            vec![1.0, 2.0, 3.0],
            vec![4.0, 5.0, 6.0],
            vec![7.0, 8.0, 10.0],
        ];
        assert!(approx_eq(matrix_determinant(&m3), -3.0));
    }

    #[test]
    fn test_matrix_inverse() {
        let m = vec![vec![4.0, 7.0], vec![2.0, 6.0]];
        let inv = matrix_inverse(&m).unwrap();
        let product = matrix_multiply(&m, &inv);

        let id = identity_matrix(2);
        assert!(matrices_approx_eq(&product, &id));
    }

    #[test]
    fn test_majorana_positive() {
        let a = vec![vec![2.0, -1.0], vec![-1.0, 3.0]];
        let b = vec![vec![0.0], vec![0.0]];
        let c = vec![vec![0.0, 0.0]];
        let d = vec![vec![1.0]];

        let h = SuperMatrix::from_blocks(&a, &b, &c, &d);
        let result = check_majorana_positivity(&h);

        assert!(result.is_sign_free);
    }

    #[test]
    fn test_majorana_frustrated() {
        let a = vec![vec![2.0, 1.0], vec![1.0, 3.0]]; // +1 off-diagonal
        let b = vec![vec![0.0], vec![0.0]];
        let c = vec![vec![0.0, 0.0]];
        let d = vec![vec![1.0]];

        let h = SuperMatrix::from_blocks(&a, &b, &c, &d);
        let result = check_majorana_positivity(&h);

        assert!(!result.is_sign_free);
        assert!(result.evidence.contains("Positive off-diagonal"));
    }

    #[test]
    fn test_berezinian_sign() {
        let a = vec![vec![-2.0, 0.0], vec![0.0, 1.0]];
        let b = vec![vec![0.0], vec![0.0]];
        let c = vec![vec![0.0, 0.0]];
        let d = vec![vec![1.0]];

        let sm = SuperMatrix::from_blocks(&a, &b, &c, &d);
        let ber = sm.berezinian().unwrap();

        assert!(ber < 0.0);
        assert!(approx_eq(ber, -2.0));
    }

    #[test]
    fn test_supertrace_cyclic() {
        let a1 = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        let d1 = vec![vec![5.0]];
        let b1 = vec![vec![0.5], vec![0.6]];
        let c1 = vec![vec![0.7, 0.8]];

        let m = SuperMatrix::from_blocks(&a1, &b1, &c1, &d1);

        let a2 = vec![vec![2.0, 1.0], vec![1.0, 3.0]];
        let d2 = vec![vec![4.0]];
        let b2 = vec![vec![0.1], vec![0.2]];
        let c2 = vec![vec![0.3, 0.4]];

        let n = SuperMatrix::from_blocks(&a2, &b2, &c2, &d2);

        let mn = m.super_multiply(&n);
        let nm = n.super_multiply(&m);

        assert!(approx_eq(mn.supertrace(), nm.supertrace()));
    }

    #[test]
    fn test_berezinian_equals_det_for_even() {
        let a = vec![
            vec![1.0, 2.0, 0.0],
            vec![3.0, 4.0, 1.0],
            vec![0.0, 1.0, 2.0],
        ];

        let sm = SuperMatrix {
            data: a.clone(),
            even_dim: 3,
            odd_dim: 0,
        };

        let det = matrix_determinant(&a);
        let ber = sm.berezinian().unwrap();

        assert!(approx_eq(det, ber));
    }

    #[test]
    fn test_parity_flip() {
        assert_eq!(Parity::Even.flip(), Parity::Odd);
        assert_eq!(Parity::Odd.flip(), Parity::Even);
    }

    #[test]
    fn test_koszul_sign() {
        assert_eq!(Parity::Even.koszul_sign(Parity::Even), 1);
        assert_eq!(Parity::Even.koszul_sign(Parity::Odd), 1);
        assert_eq!(Parity::Odd.koszul_sign(Parity::Even), 1);
        assert_eq!(Parity::Odd.koszul_sign(Parity::Odd), -1);
    }

    #[test]
    fn test_total_dim() {
        let sm = SuperMatrix::new(3, 2);
        assert_eq!(sm.total_dim(), 5);
    }

    #[test]
    fn test_vielbein_inverse() {
        let a = vec![vec![2.0, 0.0], vec![0.0, 3.0]];
        let b = vec![vec![0.0], vec![0.0]];
        let c = vec![vec![0.0, 0.0]];
        let d = vec![vec![4.0]];

        let frame = SuperMatrix::from_blocks(&a, &b, &c, &d);
        let vielbein = SuperVielbein {
            bosonic_dim: 2,
            fermionic_dim: 1,
            frame,
        };

        let inv = vielbein.inverse().unwrap();
        let product = vielbein.frame.super_multiply(&inv.frame);
        let id = SuperMatrix::identity(2, 1);

        assert!(matrices_approx_eq(&product.data, &id.data));
    }
}
