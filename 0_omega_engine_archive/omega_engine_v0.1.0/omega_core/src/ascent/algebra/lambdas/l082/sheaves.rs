//! # L082 — Sheaf Theory
//! status: Coal
//! A sheaf on a space X is a functor F: Open(X)ᵒᵖ → Set satisfying gluing axioms.
//! Sheaves are the right setting for local-to-global arguments.
//! Tower: down → l021 (topology), l071 (topos = category of sheaves)
//! up → l173 (sheaf cohomology = global sections obstruction)

/// A presheaf: assignment of data to open sets, functorial under restriction.
pub trait Presheaf {
    type Section: Clone;
    fn sections(&self, open_id: usize) -> Vec<Self::Section>;
    fn restrict(&self, section: &Self::Section, from: usize, to: usize) -> Self::Section;
}

/// Gluing condition: sections that agree on overlaps glue to a unique global section.
pub fn gluing_condition_check<S: PartialEq>(
    s1: &S,
    s2: &S,
    restriction1: &S,
    restriction2: &S,
) -> bool {
    restriction1 == restriction2 // They agree on overlap, so they glue
}

/// Čech cohomology: H^n(X,F) measures the failure of global sections.
/// H^0 = global sections, H^1 = obstruction to patching, etc.
pub fn cech_h0_rank(sections_per_open: &[usize], n_global: usize) -> usize {
    n_global
}

/// Godement resolution: canonical flabby resolution of a sheaf.
pub fn is_flabby(restriction_always_surjective: bool) -> bool {
    restriction_always_surjective
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_gluing() {
        assert!(gluing_condition_check(&1i32, &1i32, &1i32, &1i32));
    }
}
