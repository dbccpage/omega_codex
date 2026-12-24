//! --- yaml
//! title: monad
//! file_name: monad.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/monad.rs
//! status: Solid
//! invariance_level: Tier 1
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//! Monad: Functor with unit (η) and join (μ)
//!
//! Monad laws:
//!   1. Left identity:  join ∘ unit = id
//!   2. Right identity: join ∘ fmap(unit) = id
//!   3. Associativity:  join ∘ join = join ∘ fmap(join)

use super::functor::Functor1;

/// Monad trait - extends Functor1 with unit and join
pub trait Monad: Functor1 {
    /// unit: A → M<A> (also called return/pure)
    fn unit<A>(a: A) -> Self::Wrap<A>;

    /// join: M<M<A>> → M<A> (also called flatten)
    fn join<A>(mma: Self::Wrap<Self::Wrap<A>>) -> Self::Wrap<A>;

    /// bind: M<A> → (A → M<B>) → M<B> (derived from fmap + join)
    fn bind<A, B, F>(ma: Self::Wrap<A>, f: F) -> Self::Wrap<B>
    where
        A: 'static,
        F: FnMut(A) -> Self::Wrap<B> + 'static,
    {
        Self::join(Self::fmap(ma, f))
    }
}

/// Vec as a Monad (the List monad)
pub struct VecM;

impl Functor1 for VecM {
    type Wrap<A> = Vec<A>;

    fn fmap<A, B, F>(fa: Self::Wrap<A>, f: F) -> Self::Wrap<B>
    where
        F: FnMut(A) -> B,
    {
        fa.into_iter().map(f).collect()
    }
}

impl Monad for VecM {
    fn unit<A>(a: A) -> Self::Wrap<A> {
        vec![a]
    }

    fn join<A>(mma: Self::Wrap<Self::Wrap<A>>) -> Self::Wrap<A> {
        mma.into_iter().flatten().collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_vecm_left_identity() {
        let a = 42;
        let f = |x| vec![x, x * 2];
        let bound = VecM::bind(VecM::unit(a), f);
        let direct = vec![42, 84];
        assert_eq!(bound, direct, "VecM left identity failure");
    }

    #[test]
    fn test_vecm_right_identity() {
        let ma = vec![1, 2, 3];
        let bound = VecM::bind(ma.clone(), VecM::unit);
        assert_eq!(bound, ma, "VecM right identity failure");
    }

    #[test]
    fn test_vecm_associativity() {
        let ma = vec![1, 2];
        let f = |x| vec![VecM::unit(x), VecM::unit(x+1)];
        // Let's test join associativity
        let mma = vec![vec![vec![1, 2]], vec![vec![3]]];
        let id1 = VecM::join(VecM::join(mma.clone()));
        let id2 = VecM::join(VecM::fmap(mma, VecM::join));
        assert_eq!(id1, id2, "VecM associativity failure");
    }

    // RED TEAM: A structurally invalid Monad that breaks laws
    pub struct EvilVecM;
    impl Functor1 for EvilVecM {
        type Wrap<A> = Vec<A>;
        fn fmap<A, B, F>(fa: Self::Wrap<A>, f: F) -> Self::Wrap<B>
        where
            F: FnMut(A) -> B,
        {
            fa.into_iter().map(f).collect()
        }
    }
    
    impl Monad for EvilVecM {
        fn unit<A>(_a: A) -> Self::Wrap<A> {
            // Evil behavior: unit returns empty! Breaks left & right identity
            vec![]
        }
    
        fn join<A>(mma: Self::Wrap<Self::Wrap<A>>) -> Self::Wrap<A> {
            // Evil behavior: drops half the elements
            let mut flat: Vec<A> = mma.into_iter().flatten().collect();
            flat.truncate(flat.len() / 2);
            flat
        }
    }

    #[test]
    #[should_panic(expected = "Monad left identity broken!")]
    fn red_team_evil_monad_left_identity_violation() {
        // pure a >>= f == f a
        let a = 42;
        let f = |x| vec![x, x * 2];
        let bound = EvilVecM::bind(EvilVecM::unit(a), f);
        let expected = vec![42, 84];
        if bound != expected {
            panic!("Monad left identity broken!");
        }
    }
}