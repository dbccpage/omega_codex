use super::dsl_signatures::{ArithSig, MorphismSig};
use std::fmt;

pub trait Signature: Clone + fmt::Debug + Send + Sync + Sized {
    type Holes;
    type WithHoles<B>;

    fn map_holes<B, F>(self, f: F) -> Self::WithHoles<B>
    where
        F: FnMut(Self::Holes) -> B;
}

#[derive(Debug)]
pub enum FreeDsl<S, A>
where
    S: Signature,
{
    Pure(A),
    Roll(S::WithHoles<Box<FreeDsl<S, A>>>),
}

impl<S, A> FreeDsl<S, A>
where
    S: Signature + 'static,
    A: 'static,
{
    pub fn pure(a: A) -> Self {
        FreeDsl::Pure(a)
    }

    pub fn lift(sig: S) -> Self
    where
        S: Signature<Holes = A>,
    {
        let boxed = sig.map_holes(|a| Box::new(FreeDsl::Pure(a)));
        FreeDsl::Roll(boxed)
    }

    pub fn flat_map<B, K>(self, k: K) -> FreeDsl<S, B>
    where
        K: Fn(A) -> FreeDsl<S, B> + Clone + 'static,
        B: 'static,
        S::WithHoles<Box<FreeDsl<S, A>>>: Signature<
            Holes = Box<FreeDsl<S, A>>,
            WithHoles<Box<FreeDsl<S, B>>> = S::WithHoles<Box<FreeDsl<S, B>>>,
        >,
        S::WithHoles<Box<FreeDsl<S, B>>>: Signature<Holes = Box<FreeDsl<S, B>>>,
    {
        match self {
            FreeDsl::Pure(a) => k(a),
            FreeDsl::Roll(layer) => {
                let mapped = map_boxed_layer::<S, A, B, K>(layer, k);
                FreeDsl::Roll(mapped)
            }
        }
    }

    pub fn map<B, F>(self, f: F) -> FreeDsl<S, B>
    where
        F: Fn(A) -> B + Clone + 'static,
        B: 'static,
        S::WithHoles<Box<FreeDsl<S, A>>>: Signature<
            Holes = Box<FreeDsl<S, A>>,
            WithHoles<Box<FreeDsl<S, B>>> = S::WithHoles<Box<FreeDsl<S, B>>>,
        >,
        S::WithHoles<Box<FreeDsl<S, B>>>: Signature<Holes = Box<FreeDsl<S, B>>>,
    {
        let f_clone = f.clone();
        self.flat_map(move |a| FreeDsl::Pure(f_clone(a)))
    }

    pub fn cata<R, PureF, Alg>(self, pure_to_r: PureF, alg: Alg) -> R
    where
        PureF: Fn(A) -> R + Clone + 'static,
        Alg: Fn(<S::WithHoles<Box<FreeDsl<S, A>>> as Signature>::WithHoles<R>) -> R
            + Clone
            + 'static,
        R: 'static,
        S::WithHoles<Box<FreeDsl<S, A>>>: Signature<Holes = Box<FreeDsl<S, A>>>,
        <S::WithHoles<Box<FreeDsl<S, A>>> as Signature>::WithHoles<R>: 'static,
    {
        match self {
            FreeDsl::Pure(a) => pure_to_r(a),
            FreeDsl::Roll(layer) => {
                let pure_clone = pure_to_r.clone();
                let alg_clone = alg.clone();
                let folded = layer.map_holes(move |boxed_tree| {
                    (*boxed_tree).cata(pure_clone.clone(), alg_clone.clone())
                });
                alg(folded)
            }
        }
    }
}

fn map_boxed_layer<S, A, B, K>(
    layer: S::WithHoles<Box<FreeDsl<S, A>>>,
    k: K,
) -> S::WithHoles<Box<FreeDsl<S, B>>>
where
    S: Signature + 'static,
    A: 'static,
    B: 'static,
    K: Fn(A) -> FreeDsl<S, B> + Clone + 'static,
    S::WithHoles<Box<FreeDsl<S, A>>>: Signature<
        Holes = Box<FreeDsl<S, A>>,
        WithHoles<Box<FreeDsl<S, B>>> = S::WithHoles<Box<FreeDsl<S, B>>>,
    >,
    S::WithHoles<Box<FreeDsl<S, B>>>: Signature<Holes = Box<FreeDsl<S, B>>>,
{
    layer.map_holes(move |boxed_tree| {
        let k_inner = k.clone();
        Box::new((*boxed_tree).flat_map(k_inner))
    })
}

pub trait Algebra<S: Signature> {
    type Carrier;

    fn apply(&self, layer: S::WithHoles<Self::Carrier>) -> Self::Carrier;
}

pub type Arith = FreeDsl<ArithSig<()>, ()>;
pub type MorphismPipeline = FreeDsl<MorphismSig<()>, ()>;

pub mod arith {
    use super::FreeDsl;
    use crate::obstruction_engine::algebra::dsl::dsl_signatures::ArithSig;

    pub fn lit(n: i64) -> FreeDsl<ArithSig<()>, i64> {
        FreeDsl::Roll(ArithSig::Lit(n))
    }

    pub fn add(
        l: FreeDsl<ArithSig<()>, i64>,
        r: FreeDsl<ArithSig<()>, i64>,
    ) -> FreeDsl<ArithSig<()>, i64> {
        FreeDsl::Roll(ArithSig::Add(Box::new(l), Box::new(r)))
    }

    pub fn mul(
        l: FreeDsl<ArithSig<()>, i64>,
        r: FreeDsl<ArithSig<()>, i64>,
    ) -> FreeDsl<ArithSig<()>, i64> {
        FreeDsl::Roll(ArithSig::Mul(Box::new(l), Box::new(r)))
    }

    pub fn neg(x: FreeDsl<ArithSig<()>, i64>) -> FreeDsl<ArithSig<()>, i64> {
        FreeDsl::Roll(ArithSig::Neg(Box::new(x)))
    }
}

pub mod morphism_dsl {
    use super::FreeDsl;
    use crate::obstruction_engine::algebra::dsl::dsl_signatures::MorphismSig;
    use crate::obstruction_engine::types::MorphismId;

    pub fn morph_ref(name: &str) -> FreeDsl<MorphismSig<()>, String> {
        FreeDsl::Roll(MorphismSig::Ref(MorphismId::new(name)))
    }

    pub fn compose(
        left: FreeDsl<MorphismSig<()>, String>,
        right: FreeDsl<MorphismSig<()>, String>,
    ) -> FreeDsl<MorphismSig<()>, String> {
        FreeDsl::Roll(MorphismSig::Compose(Box::new(left), Box::new(right)))
    }

    pub fn parallel(
        left: FreeDsl<MorphismSig<()>, String>,
        right: FreeDsl<MorphismSig<()>, String>,
    ) -> FreeDsl<MorphismSig<()>, String> {
        FreeDsl::Roll(MorphismSig::Parallel(Box::new(left), Box::new(right)))
    }

    pub fn identity() -> FreeDsl<MorphismSig<()>, String> {
        FreeDsl::Roll(MorphismSig::Identity)
    }
}

#[macro_export]
macro_rules! define_signature {
    (
        $name:ident {
            $( $variant:ident $( ( $($field:ty),* ) )? ),* $(,)?
        }
    ) => {
        #[derive(Clone, Debug)]
        pub enum $name<H> {
            $( $variant $( ( $( $crate::obstruction_engine::types::dsl_signatures::SigField<$field, H> ),* ) )? ),*
        }
    };
}

#[cfg(test)]
mod tests {
    #[test]
    fn dummy() {}
}
