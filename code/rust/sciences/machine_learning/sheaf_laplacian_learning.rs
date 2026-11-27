//! `sheaf_laplacian_learning` — finite dual-face object for `omega_machine_learning`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_ced697ff;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_ced697ff<T> = std::result::Result<T, BoundaryError_ced697ff>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `sheaf_laplacian_learning` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct SheafLaplacianLearning {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl SheafLaplacianLearning {
    /// Construct a finite carrier.
    pub fn new(degree: usize, label: impl Into<String>) -> Self {
        Self {
            degree,
            label: label.into(),
        }
    }

    /// Authority fence (never mints PROVED/GlobalGreen).
    pub fn authority_fence() -> &'static str {
        AUTHORITY_FENCE
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = SheafLaplacianLearning::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(SheafLaplacianLearning::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Refusal from an integer graph Dirichlet form.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LaplacianError {
    /// A signal length differs from the vertex count.
    Ragged,
    /// An endpoint lies outside the vertex set.
    Endpoint { edge: usize },
    /// An edge is a loop. The form uses simple edges.
    Loop { edge: usize },
    /// Checked arithmetic overflowed, or `x^T L x` disagreed with the edge sum.
    Overflow,
}

// Origin: code/rust/src/sciences/machine_learning/src/sheaf_laplacian_learning.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:sheaf-laplacian-learning:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for LaplacianError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for LaplacianError {}

/// `x^T L x` for `L = D - A`, together with the row-sum witness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DirichletEnergy {
    quadratic: i128,
}

fn process_laplacian_edge(
    edge: usize,
    u: u32,
    v: u32,
    n: u32,
    x: &[i64],
    degree: &mut [i128],
) -> Result<i128, LaplacianError> {
    if u >= n || v >= n {
        return Err(LaplacianError::Endpoint { edge });
    }
    if u == v {
        return Err(LaplacianError::Loop { edge });
    }
    let xu = x[u as usize];
    let xv = x[v as usize];
    let diff = i128::from(xu).checked_sub(i128::from(xv)).ok_or(LaplacianError::Overflow)?;
    let square = diff.checked_mul(diff).ok_or(LaplacianError::Overflow)?;
    degree[u as usize] = degree[u as usize].checked_add(1).ok_or(LaplacianError::Overflow)?;
    degree[v as usize] = degree[v as usize].checked_add(1).ok_or(LaplacianError::Overflow)?;
    Ok(square)
}

fn accumulate_edge_energy(
    n: u32,
    edges: &[(u32, u32)],
    x: &[i64],
) -> Result<(Vec<i128>, i128), LaplacianError> {
    let mut degree = vec![0i128; n as usize];
    let mut quadratic = 0i128;
    for (edge, &(u, v)) in edges.iter().enumerate() {
        let sq = process_laplacian_edge(edge, u, v, n, x, &mut degree)?;
        quadratic = quadratic.checked_add(sq).ok_or(LaplacianError::Overflow)?;
    }
    Ok((degree, quadratic))
}

fn compute_laplacian_action(
    edges: &[(u32, u32)],
    x: &[i64],
    degree: &[i128],
) -> Result<Vec<i128>, LaplacianError> {
    let mut lx = Vec::with_capacity(x.len());
    for (&deg, &xi) in degree.iter().zip(x.iter()) {
        lx.push(deg.checked_mul(i128::from(xi)).ok_or(LaplacianError::Overflow)?);
    }
    for &(u, v) in edges {
        let xu = i128::from(x[u as usize]);
        let xv = i128::from(x[v as usize]);
        lx[u as usize] = lx[u as usize].checked_sub(xv).ok_or(LaplacianError::Overflow)?;
        lx[v as usize] = lx[v as usize].checked_sub(xu).ok_or(LaplacianError::Overflow)?;
    }
    Ok(lx)
}

fn inner_product_x_lx(x: &[i64], lx: &[i128]) -> Result<i128, LaplacianError> {
    let mut dot = 0i128;
    for (&xi, &lxi) in x.iter().zip(lx.iter()) {
        let term = i128::from(xi).checked_mul(lxi).ok_or(LaplacianError::Overflow)?;
        dot = dot.checked_add(term).ok_or(LaplacianError::Overflow)?;
    }
    Ok(dot)
}

fn verify_row_sums_zero(edges: &[(u32, u32)], degree: &[i128]) -> Result<(), LaplacianError> {
    let mut ones = degree.to_vec();
    for &(u, v) in edges {
        ones[u as usize] = ones[u as usize].checked_sub(1).ok_or(LaplacianError::Overflow)?;
        ones[v as usize] = ones[v as usize].checked_sub(1).ok_or(LaplacianError::Overflow)?;
    }
    if ones.iter().any(|&entry| entry != 0) {
        return Err(LaplacianError::Overflow);
    }
    Ok(())
}

impl DirichletEnergy {
    /// Sum `(x_u - x_v)^2` over edges and require it to equal `x · Lx`.
    ///
    /// Also require `L 1 = 0`.
    pub fn try_energy(n: u32, edges: &[(u32, u32)], x: &[i64]) -> Result<Self, LaplacianError> {
        if x.len() != n as usize {
            return Err(LaplacianError::Ragged);
        }
        let (degree, quadratic) = accumulate_edge_energy(n, edges, x)?;
        let lx = compute_laplacian_action(edges, x, &degree)?;
        let dot = inner_product_x_lx(x, &lx)?;
        if dot != quadratic {
            return Err(LaplacianError::Overflow);
        }
        verify_row_sums_zero(edges, &degree)?;
        Ok(Self { quadratic })
    }

    /// Edge sum of squared differences.
    pub fn quadratic(&self) -> i128 {
        self.quadratic
    }
}

#[cfg(test)]
mod dirichlet_tests {
    use super::*;

    #[test]
    fn a_triangle_signal_has_energy_two() {
        let energy = DirichletEnergy::try_energy(3, &[(0, 1), (1, 2), (2, 0)], &[1, 0, 0]);
        assert!(matches!(energy, Ok(ref e) if e.quadratic() == 2));
    }

    #[test]
    fn a_loop_is_refused() {
        let err = DirichletEnergy::try_energy(1, &[(0, 0)], &[1]);
        assert!(matches!(err, Err(LaplacianError::Loop { edge: 0 })));
    }
}
