pub mod algebra;
pub mod engine;
pub mod theory;

// Backward-compatible aliases for existing import paths
pub use algebra::lambdas;
pub use theory::metas;

// ── Stub types pending re-implementation ──
// These were referenced across the tower but definitions were lost.

/// Level in the ascent tower — trait implemented by each meta layer.
pub trait AscentLevel {
    type Object;
    fn character() -> &'static str;
    fn level() -> u8;
}

/// Simplex in a presheaf category (F-valued).
#[derive(Debug, Clone)]
pub enum PresheafSimplex<F> {
    /// 0-simplex: a point
    Zero(F),
    /// 1-simplex: edge with defect measure
    One(F, F, f64),
    /// 2-simplex: triangle with area measure
    Two(F, F, F, f64),
    /// 3-simplex: tetrahedron with volume
    Three(F, F, F, F, f64),
}

/// FSP (Fermion Sign Problem) classification.
#[derive(Debug, Clone)]
pub enum FspClassification {
    Stoquastic,
    GaugeRemovable,
    TopologicallyIrreducible,
    HolographicResolved {
        bulk_curvature: f64,
        boundary_cft_entanglement: f64,
    },
}

/// FSP problem descriptor.
#[derive(Debug, Clone)]
pub struct FspProblem {
    pub n_sites: usize,
    pub classification: FspClassification,
}

/// FSP view into the problem space.
#[derive(Debug, Clone)]
pub struct FspView {
    pub level: u8,
    pub character: &'static str,
    pub description: String,
    pub problem: Option<FspProblem>,
    pub classification: Option<FspClassification>,
}
