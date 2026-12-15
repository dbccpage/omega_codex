use super::free_dsl::Signature;
use crate::obstruction_engine::types::morphism_id::MorphismId;

#[derive(Clone, Debug, PartialEq)]
pub enum ArithSig<H> {
    Lit(i64),
    Add(H, H),
    Mul(H, H),
    Neg(H),
}

impl<H> Signature for ArithSig<H>
where
    H: Clone + std::fmt::Debug + Send + Sync,
{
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

#[derive(Clone, Debug, PartialEq)]
pub enum MorphismSig<H> {
    Ref(MorphismId),
    Compose(H, H),
    Parallel(H, H),
    Identity,
}

impl<H> Signature for MorphismSig<H>
where
    H: Clone + std::fmt::Debug + Send + Sync,
{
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn functor_identity_law_arith() {
        let id = |x: i32| x;

        let lit = ArithSig::Lit(42);
        assert_eq!(lit.clone().map_holes(id), lit);

        let add = ArithSig::Add(10, 20);
        assert_eq!(add.clone().map_holes(id), add);

        let mul = ArithSig::Mul(10, 20);
        assert_eq!(mul.clone().map_holes(id), mul);

        let neg = ArithSig::Neg(10);
        assert_eq!(neg.clone().map_holes(id), neg);
    }

    #[test]
    fn functor_composition_law_arith() {
        let f = |x: i32| x + 5;
        let g = |x: i32| x * 2;
        let f_circ_g = |x: i32| f(g(x));

        let add = ArithSig::Add(10, 20);
        let mapped_comp = add.clone().map_holes(f_circ_g);
        let mapped_seq = add.map_holes(g).map_holes(f);

        assert_eq!(
            mapped_comp, mapped_seq,
            "ArithSig breaks functor composition"
        );

        let mul = ArithSig::Mul(3, 4);
        assert_eq!(
            mul.clone().map_holes(f_circ_g),
            mul.map_holes(g).map_holes(f)
        );

        let neg = ArithSig::Neg(8);
        assert_eq!(
            neg.clone().map_holes(f_circ_g),
            neg.map_holes(g).map_holes(f)
        );

        let lit = ArithSig::Lit(100);
        assert_eq!(
            lit.clone().map_holes(f_circ_g),
            lit.map_holes(g).map_holes(f)
        );
    }

    #[test]
    fn functor_identity_law_morphism() {
        fn id_map(x: &str) -> &str {
            x
        }

        let r = MorphismSig::Ref(MorphismId::new("L001"));
        assert_eq!(r.clone().map_holes(id_map), r);

        let c = MorphismSig::Compose("f", "g");
        assert_eq!(c.clone().map_holes(id_map), c);

        let p = MorphismSig::Parallel("f", "g");
        assert_eq!(p.clone().map_holes(id_map), p);

        let id = MorphismSig::Identity;
        assert_eq!(id.clone().map_holes(id_map), id);
    }

    #[test]
    fn functor_composition_law_morphism() {
        let f = |x: &str| format!("{}_f", x);
        let g = |x: &str| format!("{}_g", x);
        let f_circ_g = |x: &str| f(&g(x));

        let c = MorphismSig::Compose("x", "y");
        assert_eq!(
            c.clone().map_holes(|x| f_circ_g(x)),
            c.map_holes(|x| g(x)).map_holes(|x| f(x.as_str()))
        );

        let p = MorphismSig::Parallel("a", "b");
        assert_eq!(
            p.clone().map_holes(|x| f_circ_g(x)),
            p.map_holes(|x| g(x)).map_holes(|x| f(x.as_str()))
        );

        let r = MorphismSig::Ref(MorphismId::new("L001"));
        assert_eq!(
            r.clone().map_holes(|x| f_circ_g(x)),
            r.map_holes(|x| g(x)).map_holes(|x| f(x.as_str()))
        );

        let id = MorphismSig::Identity;
        assert_eq!(
            id.clone().map_holes(|x| f_circ_g(x)),
            id.map_holes(|x| g(x)).map_holes(|x| f(x.as_str()))
        );
    }
}
