//! --- yaml
//! title: free
//! file_name: free.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/free.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

//! Free monad (λ-058 part): Free<F, A> = Pure(A) | Roll(F (Free F A))
//! Includes map, flat_map (bind), lift_free, and a generic interpreter.

use super::functor::Functor1;

pub enum Free<F: Functor1, A> {
    Pure(A),
    Roll(<F as Functor1>::Wrap<Box<Free<F, A>>>),
}

impl<F: Functor1, A> Free<F, A> {
    pub fn pure(a: A) -> Self {
        Free::Pure(a)
    }

    pub fn map<B, M>(self, m: M) -> Free<F, B>
    where
        M: Fn(A) -> B + Clone + 'static,
        F: 'static,
        A: 'static,
    {
        let m_clone = m.clone();
        self.flat_map(move |a| Free::Pure(m_clone.clone()(a)))
    }

    pub fn flat_map<B, K>(self, k: K) -> Free<F, B>
    where
        K: Fn(A) -> Free<F, B> + Clone + 'static,
        F: 'static,
        A: 'static,
    {
        match self {
            Free::Pure(a) => k(a),
            Free::Roll(fa) => {
                let k_clone = k.clone();
                let mapped = F::fmap(fa, move |cont: Box<Free<F, A>>| {
                    let k_inner = k_clone.clone();
                    Box::new((*cont).flat_map(k_inner))
                });
                Free::Roll(mapped)
            }
        }
    }
}

/// Lift a single functor layer into Free: F A -> Free F A
pub fn lift_free<F, A>(fa: <F as Functor1>::Wrap<A>) -> Free<F, A>
where
    F: Functor1 + 'static,
    A: 'static,
{
    let boxed = F::fmap::<A, Box<Free<F, A>>, _>(fa, |a| Box::new(Free::Pure(a)));
    Free::Roll(boxed)
}

/// Interpret Free into any monad-like target by providing an algebra:
///   alg: F T -> T    (a "handler") and a pure lift.
pub fn interpret_free<F, A, T, Alg, Pure>(t_pure: Pure, alg: Alg, fa: Free<F, A>) -> T
where
    F: Functor1 + 'static,
    A: 'static,
    T: 'static,
    Alg: Fn(<F as Functor1>::Wrap<T>) -> T + Clone + 'static,
    Pure: Fn(A) -> T + Clone + 'static,
{
    match fa {
        Free::Pure(a) => t_pure(a),
        Free::Roll(layer) => {
            let t_pure_clone = t_pure.clone();
            let alg_clone = alg.clone();
            let next = F::fmap(layer, move |cont: Box<Free<F, A>>| {
                interpret_free(t_pure_clone.clone(), alg_clone.clone(), *cont)
            });
            alg(next)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::catkit::functor::{Functor1, VecF};

    #[test]
    fn free_monad_laws_vec_sanity() {
        // Left identity: pure a >>= k == k a
        let k = |x| Free::<VecF, _>::pure(x + 1);
        let left = Free::<VecF, _>::pure(41).flat_map(k);
        let right = k(41);
        // Simple equality via a fold to concrete type:
        fn to_list<F: Functor1 + 'static>(m: Free<F, i32>) -> Vec<i32>
        where
            <F as Functor1>::Wrap<Vec<i32>>: IntoIterator<Item = Vec<i32>>,
        {
            interpret_free::<F, i32, Vec<i32>, _, _>(
                |a| vec![a],
                |ft: <F as Functor1>::Wrap<Vec<i32>>| ft.into_iter().flatten().collect(),
                m,
            )
        }
        assert_eq!(to_list::<VecF>(left), to_list::<VecF>(right));
    }
}
