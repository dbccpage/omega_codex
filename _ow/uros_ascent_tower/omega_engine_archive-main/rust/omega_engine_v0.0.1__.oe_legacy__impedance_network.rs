
use std::f64::consts::PI;

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Complex {
    pub re: f64,
    pub im: f64,
}

impl Complex {
    pub fn new(re: f64, im: f64) -> Self {
        Self { re, im }
    }

    pub fn from_polar(mag: f64, phase: f64) -> Self {
        Self {
            re: mag * phase.cos(),
            im: mag * phase.sin(),
        }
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

    pub fn mag_sq(&self) -> f64 {
        self.re * self.re + self.im * self.im
    }

    pub fn phase(&self) -> f64 {
        self.im.atan2(self.re)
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
        let denom = other.mag_sq();
        if denom < 1e-300 {
            return Self::zero();
        }
        Self {
            re: (self.re * other.re + self.im * other.im) / denom,
            im: (self.im * other.re - self.re * other.im) / denom,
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

    pub fn neg(&self) -> Self {
        Self {
            re: -self.re,
            im: -self.im,
        }
    }
}

pub fn resistor(r: f64) -> Complex {
    Complex::real(r)
}

pub fn inductor(l: f64, omega: f64) -> Complex {
    Complex::new(0.0, omega * l)
}

pub fn capacitor(c: f64, omega: f64) -> Complex {
    if omega * c < 1e-300 {
        return Complex::real(f64::INFINITY);
    }
    Complex::new(0.0, -1.0 / (omega * c))
}

pub fn series(z1: Complex, z2: Complex) -> Complex {
    z1.add(&z2)
}

pub fn parallel(z1: Complex, z2: Complex) -> Complex {
    let numer = z1.mul(&z2);
    let denom = z1.add(&z2);
    numer.div(&denom)
}

#[derive(Debug, Clone)]
pub struct CircuitBranch {
    pub from_node: usize,
    pub to_node: usize,
    pub impedance: Complex,
}

#[derive(Debug, Clone)]
pub struct CircuitNetwork {
    pub n_nodes: usize,
    pub branches: Vec<CircuitBranch>,
}

impl CircuitNetwork {
    pub fn new(n_nodes: usize) -> Self {
        Self {
            n_nodes,
            branches: Vec::new(),
        }
    }

    pub fn add_branch(&mut self, from_node: usize, to_node: usize, impedance: Complex) {
        assert!(from_node < self.n_nodes && to_node < self.n_nodes);
        self.branches.push(CircuitBranch {
            from_node,
            to_node,
            impedance,
        });
    }

    pub fn n_branches(&self) -> usize {
        self.branches.len()
    }
}

pub fn incidence_matrix(net: &CircuitNetwork) -> Vec<Vec<f64>> {
    let n = net.n_nodes;
    let m = net.n_branches();
    let mut a = vec![vec![0.0; m]; n];

    {
        let mut __iter = (0..m).into_iter();
        loop {
            match __iter.next() {
                Some(e) => {
                    let branch = &net.branches[e];
                    a[branch.from_node][e] = -1.0;
                    a[branch.to_node][e] = 1.0;
                }
                None => break,
            }
        }
    }
    a
}

fn mat_vec_mul_real_complex(a: &[Vec<f64>], v: &[Complex]) -> Vec<Complex> {
    let n = a.len();
    let m = v.len();
    let mut result = vec![Complex::zero(); n];

    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut sum = Complex::zero();
                    {
                        let mut __iter2 = (0..m).into_iter();
                        loop {
                            match __iter2.next() {
                                Some(j) => {
                                    sum = sum.add(&v[j].scale(a[i][j]));
                                }
                                None => break,
                            }
                        }
                    }
                    result[i] = sum;
                }
                None => break,
            }
        }
    }
    result
}

fn mat_transpose_vec_mul_real_complex(a: &[Vec<f64>], v: &[Complex]) -> Vec<Complex> {
    let n = a.len();
    let m = if n > 0 { a[0].len() } else { 0 };
    let mut result = vec![Complex::zero(); m];

    {
        let mut __iter = (0..m).into_iter();
        loop {
            match __iter.next() {
                Some(j) => {
                    let mut sum = Complex::zero();
                    {
                        let mut __iter2 = (0..n).into_iter();
                        loop {
                            match __iter2.next() {
                                Some(i) => {
                                    sum = sum.add(&v[i].scale(a[i][j]));
                                }
                                None => break,
                            }
                        }
                    }
                    result[j] = sum;
                }
                None => break,
            }
        }
    }
    result
}

pub fn kvl_residual(net: &CircuitNetwork, node_voltages: &[Complex]) -> f64 {
    let a = incidence_matrix(net);
    let expected_branch_v = mat_transpose_vec_mul_real_complex(&a, node_voltages);

    let mut residual = 0.0;
    {
        let mut __iter = (0..net.branches.len()).into_iter();
        loop {
            match __iter.next() {
                Some(e) => {
                    let branch = &net.branches[e];
                    let actual_v =
                        node_voltages[branch.to_node].sub(&node_voltages[branch.from_node]);
                    let diff = actual_v.sub(&expected_branch_v[e]);
                    residual += diff.mag();
                }
                None => break,
            }
        }
    }
    residual
}

pub fn kcl_residual(net: &CircuitNetwork, branch_currents: &[Complex]) -> f64 {
    let a = incidence_matrix(net);
    let node_currents = mat_vec_mul_real_complex(&a, branch_currents);

    let mut residual = 0.0;
    {
        let mut __iter = (&node_currents).into_iter();
        loop {
            match __iter.next() {
                Some(i_node) => {
                    residual += i_node.mag();
                }
                None => break,
            }
        }
    }
    residual
}

#[derive(Debug, Clone)]
pub struct NetworkVerdict {
    pub h1_obstruction: f64,
    pub node_voltages: Vec<Complex>,
    pub branch_currents: Vec<Complex>,
    pub power_dissipated: f64,
    pub is_consistent: bool,
}

pub fn evaluate_network(
    net: &CircuitNetwork,
    branch_currents: &[Complex],
    node_voltages: &[Complex],
) -> NetworkVerdict {
    let kvl = kvl_residual(net, node_voltages);
    let kcl = kcl_residual(net, branch_currents);
    let h1 = kvl + kcl;

    let mut power = 0.0;
    {
        let mut __iter = (0..net.branches.len()).into_iter();
        loop {
            match __iter.next() {
                Some(e) => {
                    let branch = &net.branches[e];
                    let v_drop =
                        node_voltages[branch.from_node].sub(&node_voltages[branch.to_node]);
                    let i_conj = branch_currents[e].conj();
                    let s = v_drop.mul(&i_conj);
                    power += s.re; // Real power
                }
                None => break,
            }
        }
    }

    NetworkVerdict {
        h1_obstruction: h1,
        node_voltages: node_voltages.to_vec(),
        branch_currents: branch_currents.to_vec(),
        power_dissipated: power,
        is_consistent: h1 < 1e-6,
    }
}

pub fn solve_dc_simple(
    net: &CircuitNetwork,
    source_node: usize,
    sink_node: usize,
    voltage: f64,
) -> NetworkVerdict {
    let n = net.n_nodes;
    let m = net.n_branches();

    if n == 0 || m == 0 {
        return NetworkVerdict {
            h1_obstruction: 0.0,
            node_voltages: vec![],
            branch_currents: vec![],
            power_dissipated: 0.0,
            is_consistent: true,
        };
    }

    let mut y_matrix = vec![vec![Complex::zero(); n]; n];

    {
        let mut __iter = (&net.branches).into_iter();
        loop {
            match __iter.next() {
                Some(branch) => {
                    let y = branch.impedance.inv(); // Admittance = 1/Z
                    let i = branch.from_node;
                    let j = branch.to_node;

                    y_matrix[i][i] = y_matrix[i][i].add(&y);
                    y_matrix[j][j] = y_matrix[j][j].add(&y);

                    y_matrix[i][j] = y_matrix[i][j].sub(&y);
                    y_matrix[j][i] = y_matrix[j][i].sub(&y);
                }
                None => break,
            }
        }
    }

    let mut node_voltages = vec![Complex::zero(); n];
    node_voltages[sink_node] = Complex::zero();
    node_voltages[source_node] = Complex::real(voltage);

    if n > 2 {
        let mut reduced_indices: Vec<usize> = Vec::new();
        {
            let mut __iter = (0..n).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        if i != source_node && i != sink_node {
                            reduced_indices.push(i);
                        }
                    }
                    None => break,
                }
            }
        }

        if !reduced_indices.is_empty() {
            let nr = reduced_indices.len();
            let mut a_reduced = vec![vec![Complex::zero(); nr]; nr];
            let mut b_reduced = vec![Complex::zero(); nr];

            {
                let mut __iter = (0..nr).into_iter();
                loop {
                    match __iter.next() {
                        Some(ri) => {
                            let i = reduced_indices[ri];
                            b_reduced[ri] = b_reduced[ri]
                                .sub(&y_matrix[i][source_node].mul(&Complex::real(voltage)));

                            {
                                let mut __iter2 = (0..nr).into_iter();
                                loop {
                                    match __iter2.next() {
                                        Some(rj) => {
                                            let j = reduced_indices[rj];
                                            a_reduced[ri][rj] = y_matrix[i][j];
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

            let v_reduced = gaussian_solve(&a_reduced, &b_reduced);

            {
                let mut __iter = (0..nr).into_iter();
                loop {
                    match __iter.next() {
                        Some(ri) => {
                            node_voltages[reduced_indices[ri]] = v_reduced[ri];
                        }
                        None => break,
                    }
                }
            }
        }
    }

    let mut branch_currents = vec![Complex::zero(); m];
    {
        let mut __iter = (0..m).into_iter();
        loop {
            match __iter.next() {
                Some(e) => {
                    let branch = &net.branches[e];
                    let v_drop =
                        node_voltages[branch.from_node].sub(&node_voltages[branch.to_node]);
                    branch_currents[e] = v_drop.div(&branch.impedance);
                }
                None => break,
            }
        }
    }

    evaluate_network(net, &branch_currents, &node_voltages)
}

fn gaussian_solve(a: &[Vec<Complex>], b: &[Complex]) -> Vec<Complex> {
    let n = a.len();
    if n == 0 {
        return vec![];
    }

    let mut aug: Vec<Vec<Complex>> = Vec::with_capacity(n);
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut row = a[i].clone();
                    row.push(b[i]);
                    aug.push(row);
                }
                None => break,
            }
        }
    }

    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(col) => {
                    let mut max_row = col;
                    let mut max_val = aug[col][col].mag();
                    {
                        let mut __iter2 = ((col + 1)..n).into_iter();
                        loop {
                            match __iter2.next() {
                                Some(row) => {
                                    let val = aug[row][col].mag();
                                    if val > max_val {
                                        max_val = val;
                                        max_row = row;
                                    }
                                }
                                None => break,
                            }
                        }
                    }

                    if max_row != col {
                        aug.swap(col, max_row);
                    }

                    if aug[col][col].mag() < 1e-15 {
                        continue;
                    }

                    {
                        let mut __iter2 = ((col + 1)..n).into_iter();
                        loop {
                            match __iter2.next() {
                                Some(row) => {
                                    let factor = aug[row][col].div(&aug[col][col]);
                                    {
                                        let mut __iter3 = (col..(n + 1)).into_iter();
                                        loop {
                                            match __iter3.next() {
                                                Some(j) => {
                                                    let sub = factor.mul(&aug[col][j]);
                                                    aug[row][j] = aug[row][j].sub(&sub);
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

    let mut x = vec![Complex::zero(); n];
    {
        let mut i = n;
        loop {
            if i == 0 {
                break;
            }
            i -= 1;

            if aug[i][i].mag() < 1e-15 {
                continue;
            }

            let mut sum = aug[i][n]; // RHS
            {
                let mut __iter = ((i + 1)..n).into_iter();
                loop {
                    match __iter.next() {
                        Some(j) => {
                            sum = sum.sub(&aug[i][j].mul(&x[j]));
                        }
                        None => break,
                    }
                }
            }
            x[i] = sum.div(&aug[i][i]);
        }
    }

    x
}

pub fn lc_resonance(l: f64, c: f64) -> f64 {
    if l * c <= 0.0 {
        return 0.0;
    }
    1.0 / (l * c).sqrt()
}

pub fn rlc_quality_factor(r: f64, l: f64, c: f64) -> f64 {
    if r <= 0.0 || l <= 0.0 || c <= 0.0 {
        return 0.0;
    }
    let omega_0 = lc_resonance(l, c);
    omega_0 * l / r
}

pub fn series_rlc_impedance(r: f64, l: f64, c: f64, omega: f64) -> Complex {
    let z_r = resistor(r);
    let z_l = inductor(l, omega);
    let z_c = capacitor(c, omega);
    series(series(z_r, z_l), z_c)
}

pub fn parallel_rlc_impedance(r: f64, l: f64, c: f64, omega: f64) -> Complex {
    let z_r = resistor(r);
    let z_l = inductor(l, omega);
    let z_c = capacitor(c, omega);
    parallel(parallel(z_r, z_l), z_c)
}

pub fn complex_power(v: Complex, i: Complex) -> Complex {
    v.mul(&i.conj())
}

pub fn power_factor(s: Complex) -> f64 {
    let apparent = s.mag();
    if apparent < 1e-15 {
        return 1.0;
    }
    s.re / apparent
}

#[cfg(test)]
mod tests {
    use super::*;

    const TOL: f64 = 1e-9;
    const OMEGA: f64 = 2.0 * PI * 60.0; // 60 Hz

    #[test]
    fn test_complex_add() {
        let a = Complex::new(1.0, 2.0);
        let b = Complex::new(3.0, 4.0);
        let c = a.add(&b);
        assert!((c.re - 4.0).abs() < TOL);
        assert!((c.im - 6.0).abs() < TOL);
    }

    #[test]
    fn test_complex_mul() {
        let a = Complex::new(1.0, 2.0);
        let b = Complex::new(3.0, 4.0);
        let c = a.mul(&b);
        assert!((c.re - (-5.0)).abs() < TOL);
        assert!((c.im - 10.0).abs() < TOL);
    }

    #[test]
    fn test_complex_div() {
        let a = Complex::new(1.0, 0.0);
        let b = Complex::new(0.0, 1.0);
        let c = a.div(&b);
        assert!(c.re.abs() < TOL);
        assert!((c.im + 1.0).abs() < TOL);
    }

    #[test]
    fn test_complex_mag_phase() {
        let z = Complex::new(1.0, 1.0);
        assert!((z.mag() - 2.0_f64.sqrt()).abs() < TOL);
        assert!((z.phase() - PI / 4.0).abs() < TOL);
    }

    #[test]
    fn test_complex_from_polar() {
        let z = Complex::from_polar(2.0, PI / 3.0);
        assert!((z.re - 1.0).abs() < TOL);
        assert!((z.im - 3.0_f64.sqrt()).abs() < TOL);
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
    fn test_resistor_impedance() {
        let z = resistor(100.0);
        assert!((z.re - 100.0).abs() < TOL);
        assert!(z.im.abs() < TOL);
    }

    #[test]
    fn test_inductor_impedance() {
        let l = 0.1; // 100 mH
        let z = inductor(l, OMEGA);
        assert!(z.re.abs() < TOL);
        assert!((z.im - OMEGA * l).abs() < TOL);
    }

    #[test]
    fn test_capacitor_impedance() {
        let c = 100e-6; // 100 uF
        let z = capacitor(c, OMEGA);
        assert!(z.re.abs() < TOL);
        assert!((z.im + 1.0 / (OMEGA * c)).abs() < TOL);
    }

    #[test]
    fn test_series_resistors() {
        let z1 = resistor(100.0);
        let z2 = resistor(200.0);
        let z_total = series(z1, z2);
        assert!((z_total.re - 300.0).abs() < TOL);
        assert!(z_total.im.abs() < TOL);
    }

    #[test]
    fn test_parallel_resistors() {
        let z1 = resistor(100.0);
        let z2 = resistor(100.0);
        let z_total = parallel(z1, z2);
        assert!((z_total.re - 50.0).abs() < TOL);
        assert!(z_total.im.abs() < TOL);
    }

    #[test]
    fn test_series_rlc_at_resonance() {
        let r = 10.0;
        let l = 0.1;
        let c = 100e-6;
        let omega_0 = lc_resonance(l, c);
        let z = series_rlc_impedance(r, l, c, omega_0);
        assert!((z.re - r).abs() < 0.1);
        assert!(z.im.abs() < 0.1);
    }

    #[test]
    fn test_lc_resonance() {
        let l = 0.1; // 100 mH
        let c = 100e-6; // 100 uF
        let omega_0 = lc_resonance(l, c);
        let expected = 1.0 / (l * c).sqrt();
        assert!((omega_0 - expected).abs() < TOL);
    }

    #[test]
    fn test_rlc_quality_factor() {
        let r = 10.0;
        let l = 0.1;
        let c = 100e-6;
        let q = rlc_quality_factor(r, l, c);
        let omega_0 = lc_resonance(l, c);
        let expected = omega_0 * l / r;
        assert!((q - expected).abs() < TOL);
    }

    #[test]
    fn test_incidence_matrix_simple() {
        let mut net = CircuitNetwork::new(2);
        net.add_branch(0, 1, resistor(100.0));
        let a = incidence_matrix(&net);
        assert!((a[0][0] - (-1.0)).abs() < TOL);
        assert!((a[1][0] - 1.0).abs() < TOL);
    }

    #[test]
    fn test_kvl_consistent_network() {
        let mut net = CircuitNetwork::new(2);
        net.add_branch(0, 1, resistor(100.0));
        let node_voltages = vec![Complex::real(10.0), Complex::real(0.0)];
        let kvl = kvl_residual(&net, &node_voltages);
        assert!(kvl < TOL, "KVL residual should be ~0, got {}", kvl);
    }

    #[test]
    fn test_kcl_consistent_currents() {
        let mut net = CircuitNetwork::new(3);
        net.add_branch(0, 1, resistor(100.0)); // branch 0: 0 -> 1
        net.add_branch(1, 2, resistor(100.0)); // branch 1: 1 -> 2
        net.add_branch(2, 0, resistor(100.0)); // branch 2: 2 -> 0

        let i = Complex::real(0.1);
        let branch_currents = vec![i, i, i];
        let kcl = kcl_residual(&net, &branch_currents);
        assert!(
            kcl < TOL,
            "KCL residual should be ~0 for loop current, got {}",
            kcl
        );
    }

    #[test]
    fn test_resistive_divider() {
        let mut net = CircuitNetwork::new(3);
        net.add_branch(0, 1, resistor(1000.0)); // R1 = 1k
        net.add_branch(1, 2, resistor(1000.0)); // R2 = 1k

        let verdict = solve_dc_simple(&net, 0, 2, 10.0);

        let v_out = verdict.node_voltages[1].re;
        assert!(
            (v_out - 5.0).abs() < 0.1,
            "Voltage divider: expected 5V, got {}",
            v_out
        );
        assert!(verdict.is_consistent);
    }

    #[test]
    fn test_rc_impedance() {
        let r = 1000.0;
        let c = 1e-6;
        let omega = 1000.0;

        let z_r = resistor(r);
        let z_c = capacitor(c, omega);
        let z_total = series(z_r, z_c);

        let expected_im = -1.0 / (omega * c);
        assert!((z_total.re - r).abs() < TOL);
        assert!((z_total.im - expected_im).abs() < TOL);
    }

    #[test]
    fn test_power_dissipation() {
        let v = Complex::real(10.0);
        let i = Complex::real(0.1); // 100 mA
        let s = complex_power(v, i);

        assert!((s.re - 1.0).abs() < TOL);
        assert!(s.im.abs() < TOL);

        let pf = power_factor(s);
        assert!((pf - 1.0).abs() < TOL); // Unity power factor for resistive load
    }

    #[test]
    fn test_reactive_power() {
        let v = Complex::real(10.0);
        let i = Complex::new(0.0, 0.1); // Current leads by 90 degrees
        let s = complex_power(v, i);

        assert!(s.re.abs() < TOL);
        assert!((s.im.abs() - 1.0).abs() < TOL);

        let pf = power_factor(s);
        assert!(pf.abs() < TOL); // Zero power factor
    }

    #[test]
    fn test_h1_zero_consistent_network() {
        let mut net = CircuitNetwork::new(2);
        net.add_branch(0, 1, resistor(100.0));

        let node_voltages = vec![Complex::real(10.0), Complex::real(0.0)];
        let branch_currents = vec![Complex::real(0.1)]; // I = V/R = 10/100

        let verdict = evaluate_network(&net, &branch_currents, &node_voltages);
        assert!(
            verdict.h1_obstruction < 1e-6,
            "H1 should be ~0, got {}",
            verdict.h1_obstruction
        );
        assert!(verdict.is_consistent);
    }

    #[test]
    fn test_zero_impedance() {
        let z = resistor(0.0);
        assert!(z.mag() < TOL);

        let z_r = resistor(1000.0);
        let z_parallel = parallel(z, z_r);
        assert!(z_parallel.mag() < 0.1);
    }

    #[test]
    fn test_capacitor_dc_impedance() {
        let z = capacitor(1e-6, 0.0);
        assert!(z.re.is_infinite() || z.re > 1e100);
    }

    #[test]
    fn test_parallel_lc_resonance() {
        let l = 0.1;
        let c = 100e-6;
        let omega_0 = lc_resonance(l, c);

        let z_l = inductor(l, omega_0);
        let z_c = capacitor(c, omega_0);
        let z_parallel = parallel(z_l, z_c);

        assert!(
            z_parallel.mag() > 1e6,
            "Parallel LC should have high impedance at resonance"
        );
    }

    #[test]
    fn test_complex_conjugate() {
        let z = Complex::new(3.0, 4.0);
        let zc = z.conj();
        assert!((zc.re - 3.0).abs() < TOL);
        assert!((zc.im + 4.0).abs() < TOL);

        let prod = z.mul(&zc);
        assert!((prod.re - 25.0).abs() < TOL);
        assert!(prod.im.abs() < TOL);
    }

    #[test]
    fn test_three_resistor_network() {

        let mut net = CircuitNetwork::new(4);
        net.add_branch(0, 1, resistor(100.0)); // Source to center
        net.add_branch(1, 2, resistor(200.0)); // Center to ground via R2
        net.add_branch(1, 3, resistor(200.0)); // Center to ground via R3

        let verdict = solve_dc_simple(&net, 0, 2, 10.0);
        let v_center = verdict.node_voltages[1].re;
        assert!(v_center > 0.0 && v_center < 10.0);
    }

    #[test]
    fn test_branch_current_calculation() {
        let z = Complex::new(100.0, 50.0); // R + jX
        let v = Complex::real(10.0);
        let i = v.div(&z);

        let z_mag = z.mag();
        let i_mag = v.mag() / z_mag;
        assert!((i.mag() - i_mag).abs() < TOL);
    }

    #[test]
    fn test_power_factor_rl() {
        let r = 100.0;
        let l = 0.1;
        let omega = 1000.0;

        let z = series(resistor(r), inductor(l, omega));
        let v = Complex::real(10.0);
        let i = v.div(&z);
        let s = complex_power(v, i);

        let expected_pf = r / z.mag();
        let actual_pf = power_factor(s);
        assert!((actual_pf - expected_pf).abs() < 0.01);
    }

    #[test]
    fn test_multi_branch_network() {

        let mut net = CircuitNetwork::new(4);
        net.add_branch(0, 1, resistor(100.0));
        net.add_branch(0, 2, resistor(100.0));
        net.add_branch(1, 3, resistor(100.0));
        net.add_branch(2, 3, resistor(100.0));

        let verdict = solve_dc_simple(&net, 0, 3, 10.0);

        assert!((verdict.node_voltages[1].re - verdict.node_voltages[2].re).abs() < 0.5);
        assert!(verdict.is_consistent);
    }
}
