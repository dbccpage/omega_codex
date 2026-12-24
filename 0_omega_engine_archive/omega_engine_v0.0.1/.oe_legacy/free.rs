

use crate::ascent::lambdas::l079::functor_sem::Functor1;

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

pub fn lift_free<F, A>(fa: <F as Functor1>::Wrap<A>) -> Free<F, A>
where
    F: Functor1 + 'static,
    A: 'static,
{
    let boxed = F::fmap::<A, Box<Free<F, A>>, _>(fa, |a| Box::new(Free::Pure(a)));
    Free::Roll(boxed)
}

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
    use crate::ascent::lambdas::l079::functor_sem::{Functor1, VecF};

    #[test]
    fn free_monad_laws_vec_sanity() {
        let k = |x| Free::<VecF, _>::pure(x + 1);
        let left = Free::<VecF, _>::pure(41).flat_map(k);
        let right = k(41);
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

    fn to_list_helper(m: Free<VecF, i32>) -> Vec<i32> {
        interpret_free::<VecF, i32, Vec<i32>, _, _>(
            |a| vec![a],
            |ft: Vec<Vec<i32>>| ft.into_iter().flatten().collect(),
            m,
        )
    }

    #[test]
    fn free_monad_pure_identity() {
        let m = Free::<VecF, _>::pure(42);
        assert_eq!(to_list_helper(m), vec![42]);
    }

    #[test]
    fn free_monad_map_applies_function() {
        let m = Free::<VecF, _>::pure(10);
        let mapped = m.map(|x| x * 3);
        assert_eq!(to_list_helper(mapped), vec![30]);
    }

    #[test]
    fn free_monad_right_identity() {
        let m = Free::<VecF, _>::pure(99);
        let bound = m.flat_map(Free::<VecF, _>::pure);
        assert_eq!(to_list_helper(bound), vec![99]);
    }

    #[test]
    fn free_monad_associativity() {
        let f = |x: i32| Free::<VecF, _>::pure(x + 1);
        let g = |x: i32| Free::<VecF, _>::pure(x * 2);

        let m = Free::<VecF, _>::pure(5);
        let left = m.flat_map(f.clone()).flat_map(g.clone());

        let m2 = Free::<VecF, _>::pure(5);
        let right = m2.flat_map(move |x| {
            let g_inner = g.clone();
            f(x).flat_map(g_inner)
        });

        assert_eq!(to_list_helper(left), to_list_helper(right));
    }

    #[test]
    fn lift_free_creates_roll() {
        let lifted = lift_free::<VecF, i32>(vec![1, 2, 3]);
        let result = to_list_helper(lifted);
        assert_eq!(result, vec![1, 2, 3]);
    }
}
