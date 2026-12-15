
use std::fmt;
use std::marker::PhantomData;

pub trait Signature: Clone + fmt::Debug + Send + Sync + Sized {
    fn map_holes<B, F>(self, f: F) -> Self::WithHoles<B>
    where
        F: FnMut(Self::Holes) -> B;

    type Holes;

    type WithHoles<B>;
}

#[derive(Clone, Debug)]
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
                let k_clone = k.clone();
                let mapped = map_boxed_layer::<S, A, B, K>(layer, k_clone);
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

pub trait DslInterpreters {
    fn size(&self) -> usize;

    fn depth(&self) -> usize;
}

#[derive(Clone, Debug)]
pub enum ArithSig<H> {
    Lit(i64),
    Add(H, H),
    Mul(H, H),
    Neg(H),
}

impl<H: Clone + fmt::Debug + Send + Sync> Signature for ArithSig<H> {
    type Holes = H;
    type WithHoles<B> = ArithSig<B>;

    fn map_holes<B, F>(self, mut f: F) -> ArithSig<B>
    where
        F: FnMut(H) -> B,
    {
        match self {
            ArithSig::Lit(n) => ArithSig::Lit(n),
            ArithSig::Add(l, r) => ArithSig::Add(f(l), f(r)),
            ArithSig::Mul(l, r) => ArithSig::Mul(f(l), f(r)),
            ArithSig::Neg(x) => ArithSig::Neg(f(x)),
        }
    }
}

pub type Arith = FreeDsl<ArithSig<()>, ()>;

pub mod arith {
    use super::*;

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

    pub fn eval(expr: FreeDsl<ArithSig<()>, i64>) -> i64 {
        match expr {
            FreeDsl::Pure(n) => n,
            FreeDsl::Roll(ArithSig::Lit(n)) => n,
            FreeDsl::Roll(ArithSig::Add(l, r)) => eval(*l) + eval(*r),
            FreeDsl::Roll(ArithSig::Mul(l, r)) => eval(*l) * eval(*r),
            FreeDsl::Roll(ArithSig::Neg(x)) => -eval(*x),
        }
    }

    pub fn pretty(expr: &FreeDsl<ArithSig<()>, i64>) -> String {
        match expr {
            FreeDsl::Pure(n) => n.to_string(),
            FreeDsl::Roll(ArithSig::Lit(n)) => n.to_string(),
            FreeDsl::Roll(ArithSig::Add(l, r)) => format!("({} + {})", pretty(l), pretty(r)),
            FreeDsl::Roll(ArithSig::Mul(l, r)) => format!("({} * {})", pretty(l), pretty(r)),
            FreeDsl::Roll(ArithSig::Neg(x)) => format!("(-{})", pretty(x)),
        }
    }

    pub fn size(expr: &FreeDsl<ArithSig<()>, i64>) -> usize {
        match expr {
            FreeDsl::Pure(_) => 1,
            FreeDsl::Roll(ArithSig::Lit(_)) => 1,
            FreeDsl::Roll(ArithSig::Add(l, r)) => 1 + size(l) + size(r),
            FreeDsl::Roll(ArithSig::Mul(l, r)) => 1 + size(l) + size(r),
            FreeDsl::Roll(ArithSig::Neg(x)) => 1 + size(x),
        }
    }

    pub fn depth(expr: &FreeDsl<ArithSig<()>, i64>) -> usize {
        match expr {
            FreeDsl::Pure(_) => 0,
            FreeDsl::Roll(ArithSig::Lit(_)) => 1,
            FreeDsl::Roll(ArithSig::Add(l, r)) => 1 + depth(l).max(depth(r)),
            FreeDsl::Roll(ArithSig::Mul(l, r)) => 1 + depth(l).max(depth(r)),
            FreeDsl::Roll(ArithSig::Neg(x)) => 1 + depth(x),
        }
    }
}

#[derive(Clone, Debug)]
pub enum MorphismSig<H> {
    Ref(String),
    Compose(H, H),
    Parallel(H, H),
    Identity,
}

impl<H: Clone + fmt::Debug + Send + Sync> Signature for MorphismSig<H> {
    type Holes = H;
    type WithHoles<B> = MorphismSig<B>;

    fn map_holes<B, F>(self, mut f: F) -> MorphismSig<B>
    where
        F: FnMut(H) -> B,
    {
        match self {
            MorphismSig::Ref(name) => MorphismSig::Ref(name),
            MorphismSig::Compose(l, r) => MorphismSig::Compose(f(l), f(r)),
            MorphismSig::Parallel(l, r) => MorphismSig::Parallel(f(l), f(r)),
            MorphismSig::Identity => MorphismSig::Identity,
        }
    }
}

pub type MorphismPipeline = FreeDsl<MorphismSig<()>, ()>;

pub mod morphism_dsl {
    use super::*;

    pub fn morph_ref(name: &str) -> FreeDsl<MorphismSig<()>, String> {
        FreeDsl::Roll(MorphismSig::Ref(name.to_string()))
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

    pub fn pretty(expr: &FreeDsl<MorphismSig<()>, String>) -> String {
        match expr {
            FreeDsl::Pure(s) => s.clone(),
            FreeDsl::Roll(MorphismSig::Ref(name)) => name.clone(),
            FreeDsl::Roll(MorphismSig::Compose(l, r)) => {
                format!("({} ; {})", pretty(l), pretty(r))
            }
            FreeDsl::Roll(MorphismSig::Parallel(l, r)) => {
                format!("({} x {})", pretty(l), pretty(r))
            }
            FreeDsl::Roll(MorphismSig::Identity) => "id".to_string(),
        }
    }

    pub fn math_notation(expr: &FreeDsl<MorphismSig<()>, String>) -> String {
        match expr {
            FreeDsl::Pure(s) => s.clone(),
            FreeDsl::Roll(MorphismSig::Ref(name)) => name.clone(),
            FreeDsl::Roll(MorphismSig::Compose(l, r)) => {
                format!("{} . {}", math_notation(r), math_notation(l))
            }
            FreeDsl::Roll(MorphismSig::Parallel(l, r)) => {
                format!("{} x {}", math_notation(l), math_notation(r))
            }
            FreeDsl::Roll(MorphismSig::Identity) => "id".to_string(),
        }
    }

    pub fn referenced_morphisms(expr: &FreeDsl<MorphismSig<()>, String>) -> Vec<String> {
        let mut names = Vec::new();
        collect_refs(expr, &mut names);
        names
    }

    fn collect_refs(expr: &FreeDsl<MorphismSig<()>, String>, acc: &mut Vec<String>) {
        match expr {
            FreeDsl::Pure(_) => {}
            FreeDsl::Roll(MorphismSig::Ref(name)) => acc.push(name.clone()),
            FreeDsl::Roll(MorphismSig::Compose(l, r)) => {
                collect_refs(l, acc);
                collect_refs(r, acc);
            }
            FreeDsl::Roll(MorphismSig::Parallel(l, r)) => {
                collect_refs(l, acc);
                collect_refs(r, acc);
            }
            FreeDsl::Roll(MorphismSig::Identity) => {}
        }
    }

    pub fn size(expr: &FreeDsl<MorphismSig<()>, String>) -> usize {
        match expr {
            FreeDsl::Pure(_) => 1,
            FreeDsl::Roll(MorphismSig::Ref(_)) => 1,
            FreeDsl::Roll(MorphismSig::Compose(l, r)) => 1 + size(l) + size(r),
            FreeDsl::Roll(MorphismSig::Parallel(l, r)) => 1 + size(l) + size(r),
            FreeDsl::Roll(MorphismSig::Identity) => 1,
        }
    }

    pub fn depth(expr: &FreeDsl<MorphismSig<()>, String>) -> usize {
        match expr {
            FreeDsl::Pure(_) => 0,
            FreeDsl::Roll(MorphismSig::Ref(_)) => 1,
            FreeDsl::Roll(MorphismSig::Compose(l, r)) => 1 + depth(l).max(depth(r)),
            FreeDsl::Roll(MorphismSig::Parallel(l, r)) => 1 + depth(l).max(depth(r)),
            FreeDsl::Roll(MorphismSig::Identity) => 1,
        }
    }
}

pub trait Algebra<S: Signature> {
    type Carrier;

    fn apply(&self, layer: S::WithHoles<Self::Carrier>) -> Self::Carrier;
}

pub struct ArithEval;

impl Algebra<ArithSig<i64>> for ArithEval {
    type Carrier = i64;

    fn apply(&self, layer: ArithSig<i64>) -> i64 {
        match layer {
            ArithSig::Lit(n) => n,
            ArithSig::Add(l, r) => l + r,
            ArithSig::Mul(l, r) => l * r,
            ArithSig::Neg(x) => -x,
        }
    }
}

pub struct ArithPretty;

impl Algebra<ArithSig<String>> for ArithPretty {
    type Carrier = String;

    fn apply(&self, layer: ArithSig<String>) -> String {
        match layer {
            ArithSig::Lit(n) => n.to_string(),
            ArithSig::Add(l, r) => format!("({} + {})", l, r),
            ArithSig::Mul(l, r) => format!("({} * {})", l, r),
            ArithSig::Neg(x) => format!("(-{})", x),
        }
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
            $( $variant $( ( $( $crate::omega_engine::dsl_gen::SigField<$field, H> ),* ) )? ),*
        }
    };
}

#[derive(Clone, Debug)]
pub struct SigField<T, H>(PhantomData<(T, H)>);

#[cfg(test)]
mod tests {
    use super::arith;
    use super::arith::{add, eval, lit, mul, neg};
    use super::morphism_dsl;
    use super::morphism_dsl::{
        compose, identity, math_notation, morph_ref, parallel, referenced_morphisms,
    };
    use super::*;

    #[test]
    fn test_arith_lit_eval() {
        let expr = lit(42);
        assert_eq!(eval(expr), 42);
    }

    #[test]
    fn test_arith_add_eval() {
        let expr = add(lit(10), lit(32));
        assert_eq!(eval(expr), 42);
    }

    #[test]
    fn test_arith_mul_eval() {
        let expr = mul(lit(6), lit(7));
        assert_eq!(eval(expr), 42);
    }

    #[test]
    fn test_arith_neg_eval() {
        let expr = neg(lit(-42));
        assert_eq!(eval(expr), 42);
    }

    #[test]
    fn test_arith_complex_eval() {
        let expr = mul(add(lit(3), lit(4)), add(lit(2), neg(lit(1))));
        assert_eq!(eval(expr), 7);
    }

    #[test]
    fn test_arith_pretty() {
        let expr = add(lit(3), mul(lit(4), lit(5)));
        assert_eq!(arith::pretty(&expr), "(3 + (4 * 5))");
    }

    #[test]
    fn test_arith_size() {
        let expr = add(lit(1), mul(lit(2), lit(3)));
        assert_eq!(arith::size(&expr), 5);
    }

    #[test]
    fn test_arith_depth() {
        let expr = add(lit(1), mul(lit(2), lit(3)));
        assert_eq!(arith::depth(&expr), 3);
    }

    #[test]
    fn test_morphism_ref() {
        let m = morph_ref("monkey");
        assert_eq!(morphism_dsl::pretty(&m), "monkey");
    }

    #[test]
    fn test_morphism_compose_pretty() {
        let pipeline = compose(
            compose(morph_ref("monkey"), morph_ref("jester")),
            morph_ref("sentinel"),
        );
        assert_eq!(
            morphism_dsl::pretty(&pipeline),
            "((monkey ; jester) ; sentinel)"
        );
    }

    #[test]
    fn test_morphism_math_notation() {
        let pipeline = compose(
            compose(morph_ref("monkey"), morph_ref("jester")),
            morph_ref("sentinel"),
        );
        assert_eq!(math_notation(&pipeline), "sentinel . jester . monkey");
    }

    #[test]
    fn test_morphism_parallel() {
        let parallel_pipeline = parallel(morph_ref("parse_left"), morph_ref("parse_right"));
        assert_eq!(
            morphism_dsl::pretty(&parallel_pipeline),
            "(parse_left x parse_right)"
        );
    }

    #[test]
    fn test_morphism_identity() {
        let id_pipeline = identity();
        assert_eq!(morphism_dsl::pretty(&id_pipeline), "id");
        assert_eq!(math_notation(&id_pipeline), "id");
    }

    #[test]
    fn test_morphism_referenced_names() {
        let pipeline = compose(
            parallel(morph_ref("a"), morph_ref("b")),
            compose(morph_ref("c"), morph_ref("d")),
        );
        let refs = referenced_morphisms(&pipeline);
        assert_eq!(refs.len(), 4);
        assert!(refs.contains(&"a".to_string()));
        assert!(refs.contains(&"b".to_string()));
        assert!(refs.contains(&"c".to_string()));
        assert!(refs.contains(&"d".to_string()));
    }

    #[test]
    fn test_morphism_size() {
        let pipeline = compose(morph_ref("a"), morph_ref("b"));
        assert_eq!(morphism_dsl::size(&pipeline), 3);
    }

    #[test]
    fn test_morphism_depth() {
        let pipeline = compose(compose(morph_ref("a"), morph_ref("b")), morph_ref("c"));
        assert_eq!(morphism_dsl::depth(&pipeline), 3);
    }

    #[test]
    fn test_diamond_press_pipeline() {
        let diamond = compose(
            compose(morph_ref("Monkey"), morph_ref("Jester")),
            morph_ref("Sentinel"),
        );

        assert_eq!(math_notation(&diamond), "Sentinel . Jester . Monkey");

        let refs = referenced_morphisms(&diamond);
        assert_eq!(refs.len(), 3);
        assert!(refs.contains(&"Monkey".to_string()));
        assert!(refs.contains(&"Jester".to_string()));
        assert!(refs.contains(&"Sentinel".to_string()));

        assert_eq!(morphism_dsl::size(&diamond), 5); // 2 compose + 3 ref
        assert_eq!(morphism_dsl::depth(&diamond), 3);
    }

    #[test]
    fn test_pure_is_leaf() {
        let p: FreeDsl<ArithSig<()>, i64> = FreeDsl::pure(42);
        match p {
            FreeDsl::Pure(n) => assert_eq!(n, 42),
            _ => panic!("Expected Pure"),
        }
    }

    #[test]
    fn test_arith_eval_algebra() {
        let alg = ArithEval;
        assert_eq!(alg.apply(ArithSig::Lit(5)), 5);
        assert_eq!(alg.apply(ArithSig::Add(3, 4)), 7);
        assert_eq!(alg.apply(ArithSig::Mul(3, 4)), 12);
        assert_eq!(alg.apply(ArithSig::Neg(5)), -5);
    }

    #[test]
    fn test_arith_pretty_algebra() {
        let alg = ArithPretty;
        assert_eq!(alg.apply(ArithSig::Lit(5)), "5");
        assert_eq!(alg.apply(ArithSig::Add("a".into(), "b".into())), "(a + b)");
        assert_eq!(alg.apply(ArithSig::Mul("x".into(), "y".into())), "(x * y)");
        assert_eq!(alg.apply(ArithSig::Neg("z".into())), "(-z)");
    }
}
