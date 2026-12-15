//! --- yaml
//! title: functor
//! file_name: functor.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/functor.rs
//! status: Solid
//! invariance_level: Tier 1
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

//! Functor1: HKT-ish pattern via GAT-like associated type.
//! We model a one-parameter type constructor F<_> with fmap.

pub trait Functor1 {
    type Wrap<A>;

    fn fmap<A, B, F>(fa: Self::Wrap<A>, f: F) -> Self::Wrap<B>
    where
        A: 'static,
        F: FnMut(A) -> B + 'static;
}

/// Example: Vec as a Functor
pub struct VecF;

impl Functor1 for VecF {
    type Wrap<A> = Vec<A>;

    fn fmap<A, B, F>(fa: Self::Wrap<A>, mut f: F) -> Self::Wrap<B>
    where
        F: FnMut(A) -> B + 'static,
    {
        fa.into_iter().map(|a| f(a)).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_vecf_identity_law() {
        let fa = vec![1, 2, 3];
        let id_mapped = VecF::fmap(fa.clone(), |x| x);
        assert_eq!(fa, id_mapped, "VecF must obey the functor identity law");
    }

    #[test]
    fn test_vecf_composition_law() {
        let fa = vec![1, 2, 3];
        // Two mappings
        let f = |x| x + 1;
        let g = |x| x * 2;

        let composite_mapped = VecF::fmap(fa.clone(), |x| g(f(x)));
        let sequential_mapped = VecF::fmap(VecF::fmap(fa, f), g);

        assert_eq!(composite_mapped, sequential_mapped, "VecF must obey the functor composition law");
    }

    // RED TEAM: A structurally invalid functor that breaks laws
    pub struct EvilVecF;
    impl Functor1 for EvilVecF {
        type Wrap<A> = Vec<A>;
        fn fmap<A, B, F>(mut fa: Self::Wrap<A>, mut f: F) -> Self::Wrap<B>
        where
            F: FnMut(A) -> B + 'static,
        {
            // Evil behavior: drops the first element, thus violating both Identity and Composition
            if !fa.is_empty() {
                fa.remove(0);
            }
            fa.into_iter().map(|a| f(a)).collect()
        }
    }

    #[test]
    #[should_panic(expected = "Functor identity law broken!")]
    fn red_team_evil_functor_identity_violation() {
        let fa = vec![1, 2, 3];
        let id_mapped = EvilVecF::fmap(fa.clone(), |x| x);
        if fa != id_mapped {
            panic!("Functor identity law broken!");
        }
    }
}
