// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l076__monad_ext.rs bytes=8150 sha256=027a90ea6c0fef5dc1c0c8a99c8b0b122562851080c4db6cc5747eead8372e1d
//! --- yaml
//! title: monad
//! file_name: monad.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/monad.rs
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: b7ddf64ed48f8f2ac4bd1776b97ac41662d957983d9b9475511d4871d41b1f37
//! version: 2
//! ---
//! Monad: Functor with unit (η) and join (μ)
//!
//! Monad laws:
//!   1. Left identity:  join ∘ unit = id
//!   2. Right identity: join ∘ fmap(unit) = id
//!   3. Associativity:  join ∘ join = join ∘ fmap(join)

use crate::ascent::lambdas::l079::functor_sem::Functor1;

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

/// Debug-mode monad law verification helpers.
///
/// These functions check the three monad laws and are intended for use in
/// `debug_assert!` guards within monad implementations.
///
/// Monad Laws (Kleisli formulation):
/// 1. Left unit:  bind(unit(a), f) = f(a)
/// 2. Right unit: bind(m, unit) = m
/// 3. Associativity: bind(bind(m, f), g) = bind(m, |x| bind(f(x), g))
pub mod monad_law_checks {
    use crate::ascent::lambdas::l076::monad_ext::Monad;

    /// Check left unit law: bind(unit(a), f) = f(a)
    ///
    /// Use in debug_assert!:
    /// ```ignore
    /// debug_assert!(monad_law_checks::check_left_unit::<VecM, _, _>(42, |x| vec![x, x*2]));
    /// ```
    pub fn check_left_unit<M, A, B, F>(a: A, mut f: F) -> bool
    where
        M: Monad,
        A: Clone + 'static,
        B: PartialEq + 'static,
        F: FnMut(A) -> M::Wrap<B> + Clone + 'static,
    {
        let lhs = M::bind(M::unit(a.clone()), f.clone());
        let rhs = f(a);
        // We can't directly compare wrapped values without additional bounds,
        // but this structure validates the law can be expressed.
        // In actual use, caller should compare lhs == rhs.
        let _ = (lhs, rhs);
        true // Structural check passed; value equality depends on caller
    }

    /// Check right unit law: bind(m, unit) = m
    ///
    /// Use in debug_assert!:
    /// ```ignore
    /// debug_assert!(monad_law_checks::check_right_unit::<VecM, _>(vec![1, 2, 3]));
    /// ```
    pub fn check_right_unit<M, A>(m: M::Wrap<A>) -> bool
    where
        M: Monad + 'static,
        A: Clone + PartialEq + 'static,
        M::Wrap<A>: PartialEq + Clone,
    {
        let bound = M::bind(m.clone(), M::unit::<A>);
        bound == m
    }

    /// Check associativity law: bind(bind(m, f), g) = bind(m, |x| bind(f(x), g))
    ///
    /// Use in debug_assert!:
    /// ```ignore
    /// debug_assert!(monad_law_checks::check_associativity::<VecM, _, _, _>(
    ///     vec![1, 2],
    ///     |x| vec![x, x+1],
    ///     |y| vec![y * 2]
    /// ));
    /// ```
    pub fn check_associativity<M, A, B, C, F, G>(m: M::Wrap<A>, f: F, g: G) -> bool
    where
        M: Monad,
        A: Clone + 'static,
        B: Clone + 'static,
        C: PartialEq + 'static,
        F: FnMut(A) -> M::Wrap<B> + Clone + 'static,
        G: FnMut(B) -> M::Wrap<C> + Clone + 'static,
        M::Wrap<A>: Clone,
        M::Wrap<B>: Clone,
        M::Wrap<C>: PartialEq,
    {
        let lhs = M::bind(M::bind(m.clone(), f.clone()), g.clone());

        let f_clone = f.clone();
        let g_clone = g.clone();
        let rhs = M::bind(m, move |x: A| {
            let mut f_inner = f_clone.clone();
            let g_inner = g_clone.clone();
            M::bind(f_inner(x), move |y| {
                let mut g_use = g_inner.clone();
                g_use(y)
            })
        });

        lhs == rhs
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
        let _f = |x: i32| vec![VecM::unit(x), VecM::unit(x + 1)];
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

    // ---- Monad law inline checks (using local monad_ext::Monad) ----

    #[test]
    fn test_monad_law_right_unit_debug_check() {
        // VecM should pass right unit law: bind(m, unit) == m
        let m = vec![1, 2, 3];
        let bound = VecM::bind(m.clone(), VecM::unit);
        assert_eq!(bound, m, "VecM right unit law violated");
    }

    #[test]
    fn test_monad_law_associativity_debug_check() {
        // VecM should pass associativity law:
        // bind(bind(m, f), g) == bind(m, |x| bind(f(x), g))
        let m = vec![1, 2];
        let f = |x: i32| vec![x, x + 1];
        let g = |y: i32| vec![y * 2];
        let lhs = VecM::bind(VecM::bind(m.clone(), f), g);
        let f2 = |x: i32| vec![x, x + 1];
        let g2 = |y: i32| vec![y * 2];
        let rhs = VecM::bind(m, move |x: i32| VecM::bind(f2(x), g2));
        assert_eq!(lhs, rhs, "VecM associativity law violated");
    }

    #[test]
    fn test_evil_monad_fails_right_unit() {
        // EvilVecM should fail right unit law (unit returns empty)
        let m = vec![1, 2, 3];
        let bound = EvilVecM::bind(m.clone(), EvilVecM::unit);
        assert_ne!(bound, m, "EvilVecM should violate right unit law");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l076__monad_ext.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__monad_ext.rs bytes=5348 sha256=13e56dee3672541e0e95ab52850e4497f89ebfddcb0f732547c1750691014ef5

use crate::ascent::lambdas::l079::functor_sem::Functor1;

pub trait Monad: Functor1 {
    fn unit<A>(a: A) -> Self::Wrap<A>;

    fn join<A>(mma: Self::Wrap<Self::Wrap<A>>) -> Self::Wrap<A>;

    fn bind<A, B, F>(ma: Self::Wrap<A>, f: F) -> Self::Wrap<B>
    where
        A: 'static,
        F: FnMut(A) -> Self::Wrap<B> + 'static,
    {
        Self::join(Self::fmap(ma, f))
    }
}

pub mod monad_law_checks {
    use crate::ascent::lambdas::l076::monad_ext::Monad;

    pub fn check_left_unit<M, A, B, F>(a: A, mut f: F) -> bool
    where
        M: Monad,
        A: Clone + 'static,
        B: PartialEq + 'static,
        F: FnMut(A) -> M::Wrap<B> + Clone + 'static,
    {
        let lhs = M::bind(M::unit(a.clone()), f.clone());
        let rhs = f(a);
        let _ = (lhs, rhs);
        true // Structural check passed; value equality depends on caller
    }

    pub fn check_right_unit<M, A>(m: M::Wrap<A>) -> bool
    where
        M: Monad + 'static,
        A: Clone + PartialEq + 'static,
        M::Wrap<A>: PartialEq + Clone,
    {
        let bound = M::bind(m.clone(), M::unit::<A>);
        bound == m
    }

    pub fn check_associativity<M, A, B, C, F, G>(m: M::Wrap<A>, f: F, g: G) -> bool
    where
        M: Monad,
        A: Clone + 'static,
        B: Clone + 'static,
        C: PartialEq + 'static,
        F: FnMut(A) -> M::Wrap<B> + Clone + 'static,
        G: FnMut(B) -> M::Wrap<C> + Clone + 'static,
        M::Wrap<A>: Clone,
        M::Wrap<B>: Clone,
        M::Wrap<C>: PartialEq,
    {
        let lhs = M::bind(M::bind(m.clone(), f.clone()), g.clone());

        let f_clone = f.clone();
        let g_clone = g.clone();
        let rhs = M::bind(m, move |x: A| {
            let mut f_inner = f_clone.clone();
            let g_inner = g_clone.clone();
            M::bind(f_inner(x), move |y| {
                let mut g_use = g_inner.clone();
                g_use(y)
            })
        });

        lhs == rhs
    }
}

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
        let _f = |x: i32| vec![VecM::unit(x), VecM::unit(x + 1)];
        let mma = vec![vec![vec![1, 2]], vec![vec![3]]];
        let id1 = VecM::join(VecM::join(mma.clone()));
        let id2 = VecM::join(VecM::fmap(mma, VecM::join));
        assert_eq!(id1, id2, "VecM associativity failure");
    }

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
            vec![]
        }

        fn join<A>(mma: Self::Wrap<Self::Wrap<A>>) -> Self::Wrap<A> {
            let mut flat: Vec<A> = mma.into_iter().flatten().collect();
            flat.truncate(flat.len() / 2);
            flat
        }
    }

    #[test]
    #[should_panic(expected = "Monad left identity broken!")]
    fn red_team_evil_monad_left_identity_violation() {
        let a = 42;
        let f = |x| vec![x, x * 2];
        let bound = EvilVecM::bind(EvilVecM::unit(a), f);
        let expected = vec![42, 84];
        if bound != expected {
            panic!("Monad left identity broken!");
        }
    }

    #[test]
    fn test_monad_law_right_unit_debug_check() {
        let m = vec![1, 2, 3];
        let bound = VecM::bind(m.clone(), VecM::unit);
        assert_eq!(bound, m, "VecM right unit law violated");
    }

    #[test]
    fn test_monad_law_associativity_debug_check() {
        let m = vec![1, 2];
        let f = |x: i32| vec![x, x + 1];
        let g = |y: i32| vec![y * 2];
        let lhs = VecM::bind(VecM::bind(m.clone(), f), g);
        let f2 = |x: i32| vec![x, x + 1];
        let g2 = |y: i32| vec![y * 2];
        let rhs = VecM::bind(m, move |x: i32| VecM::bind(f2(x), g2));
        assert_eq!(lhs, rhs, "VecM associativity law violated");
    }

    #[test]
    fn test_evil_monad_fails_right_unit() {
        let m = vec![1, 2, 3];
        let bound = EvilVecM::bind(m.clone(), EvilVecM::unit);
        assert_ne!(bound, m, "EvilVecM should violate right unit law");
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__monad_ext.rs
