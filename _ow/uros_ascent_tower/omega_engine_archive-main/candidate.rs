/// The pure algebraic interface for candidate producers.
///
/// A generator enumerates candidate changes (ΔF, ΔE) to structure or tension.
/// Generators produce candidate structures but do NOT assess Hodge Φ₁,
/// do NOT compute Ξ, and do NOT invoke acceptance gates.
pub trait CandidateGenerator<S, C> {
    fn generate(&self, state: &S) -> Vec<C>;
}
