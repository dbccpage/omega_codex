use crate::obstruction_engine::functionals::l1_seminorm::EdgeCochain;

#[derive(Debug, Clone)]
pub struct VertexState {
    pub values: Vec<f64>,
}

#[derive(Debug, Clone)]
pub struct DualWitness {
    pub values: Vec<f64>,
}

impl DualWitness {
    pub fn linf_project(&mut self) {
        for x in &mut self.values {
            *x = x.clamp(-1.0, 1.0);
        }
    }

    pub fn pairing(&self, omega: &EdgeCochain) -> Result<f64, String> {
        if self.values.len() != omega.values.len() {
            return Err("dimension mismatch in φ·ω".into());
        }

        Ok(self
            .values
            .iter()
            .zip(&omega.values)
            .map(|(a, b)| a * b)
            .sum())
    }
}

pub fn coboundary(
    n_edges: usize,
    edges: &[(usize, usize)],
    state: &VertexState,
) -> Result<EdgeCochain, String> {
    if n_edges != edges.len() {
        return Err("edge count mismatch".into());
    }

    let mut out = vec![0.0; edges.len()];

    for (i, &(u, v)) in edges.iter().enumerate() {
        out[i] = state.values[v] - state.values[u];
    }

    Ok(EdgeCochain { values: out })
}

pub fn divergence(
    n_nodes: usize,
    edges: &[(usize, usize)],
    phi: &DualWitness,
) -> Result<Vec<f64>, String> {
    if phi.values.len() != edges.len() {
        return Err("φ length must equal edge count".into());
    }

    let mut div = vec![0.0; n_nodes];

    for (i, &(u, v)) in edges.iter().enumerate() {
        div[u] -= phi.values[i];
        div[v] += phi.values[i];
    }

    Ok(div)
}

pub fn dual_driven_step(
    n_nodes: usize,
    edges: &[(usize, usize)],
    state: &VertexState,
    phi: &mut DualWitness,
    sigma: f64,
    eta: f64,
) -> Result<VertexState, String> {
    let omega = coboundary(edges.len(), edges, state)?;

    // φ ← φ + σδ
    for (p, d) in phi.values.iter_mut().zip(&omega.values) {
        *p += sigma * d;
    }

    // ||φ||∞ ≤ 1
    phi.linf_project();

    // s ← s - η d₀*φ
    let div = divergence(n_nodes, edges, phi)?;

    let mut next = state.values.clone();
    for i in 0..n_nodes {
        next[i] -= eta * div[i];
    }

    Ok(VertexState { values: next })
}

pub struct DualCertificate {
    pub divergence_free: bool,
    pub linf_ok: bool,
    pub dual_value: f64,
    pub duality_tight: bool,
}

impl DualCertificate {
    pub fn certified(&self) -> bool {
        self.divergence_free && self.linf_ok && self.duality_tight
    }
}

pub fn certify_dual(
    n_nodes: usize,
    edges: &[(usize, usize)],
    omega: &EdgeCochain,
    phi: &DualWitness,
    phi1: f64,
    tol: f64,
) -> Result<DualCertificate, String> {
    let div = divergence(n_nodes, edges, phi)?;

    let divergence_free = div.iter().all(|x| x.abs() <= tol);
    let linf_ok = phi.values.iter().all(|x| x.abs() <= 1.0 + tol);
    let dual_value = phi.pairing(omega)?;
    let duality_tight = (dual_value - phi1).abs() <= tol;

    Ok(DualCertificate {
        divergence_free,
        linf_ok,
        dual_value,
        duality_tight,
    })
}

/// Certify the cycle-space dual witness for the target-cochain formulation.
///
/// This checks the dual LP identity:
/// `Phi1(tau) = max { <p,tau> : B^T p = 0, ||p||_inf <= 1 }`.
pub fn certify_cycle_dual_witness(
    n_nodes: usize,
    edges: &[(usize, usize)],
    tau: &EdgeCochain,
    witness: &DualWitness,
    phi1: f64,
    tol: f64,
) -> Result<DualCertificate, String> {
    certify_dual(n_nodes, edges, tau, witness, phi1, tol)
}
