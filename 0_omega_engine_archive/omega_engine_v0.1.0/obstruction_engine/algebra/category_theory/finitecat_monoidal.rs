use crate::obstruction_engine::algebra::category_theory::category::Category;
use crate::obstruction_engine::algebra::category_theory::monoidal::{
    BraidedMonoidal, MonoidalCategory, SymmetricMonoidal,
};
use crate::obstruction_engine::types::{ProdMor, ProdOb};

/// FiniteCatMonoidal models product topologies.
pub struct FiniteCatMonoidal;

impl FiniteCatMonoidal {
    fn product_obj(left: &str, right: &str) -> String {
        format!("({left}, {right})")
    }

    fn product_mor(left: &str, right: &str) -> String {
        format!("{left} x {right}")
    }
}

impl Category for FiniteCatMonoidal {
    type Ob = ProdOb;
    type Mor = ProdMor;

    fn id(&self, x: &Self::Ob) -> Self::Mor {
        ProdMor::identity(x)
    }

    fn src(&self, f: &Self::Mor) -> Self::Ob {
        f.src.clone()
    }

    fn tgt(&self, f: &Self::Mor) -> Self::Ob {
        f.tgt.clone()
    }

    fn compose(&self, f: &Self::Mor, g: &Self::Mor) -> Option<Self::Mor> {
        (f.tgt == g.src).then(|| {
            ProdMor::new(
                f.src.clone(),
                g.tgt.clone(),
                &format!("{} ; {}", f.left, g.left),
                &format!("{} ; {}", f.right, g.right),
            )
        })
    }
}

impl MonoidalCategory for FiniteCatMonoidal {
    fn tensor_ob(&self, left: &Self::Ob, right: &Self::Ob) -> Self::Ob {
        ProdOb::new(
            &Self::product_obj(&left.left, &right.left),
            &Self::product_obj(&left.right, &right.right),
        )
    }

    fn tensor_mor(&self, left: &Self::Mor, right: &Self::Mor) -> Self::Mor {
        let src = self.tensor_ob(&left.src, &right.src);
        let tgt = self.tensor_ob(&left.tgt, &right.tgt);
        ProdMor::new(
            src,
            tgt,
            &Self::product_mor(&left.left, &right.left),
            &Self::product_mor(&left.right, &right.right),
        )
    }

    fn unit_ob(&self) -> Self::Ob {
        ProdOb::terminal()
    }

    fn associator(&self, a: &Self::Ob, b: &Self::Ob, c: &Self::Ob) -> Self::Mor {
        let src = self.tensor_ob(&self.tensor_ob(a, b), c);
        let tgt = self.tensor_ob(a, &self.tensor_ob(b, c));
        ProdMor::new(
            src,
            tgt,
            &format!("alpha_({},{},{})", a.left, b.left, c.left),
            &format!("alpha_({},{},{})", a.right, b.right, c.right),
        )
    }

    fn left_unitor(&self, a: &Self::Ob) -> Self::Mor {
        let src = self.tensor_ob(&self.unit_ob(), a);
        ProdMor::new(
            src,
            a.clone(),
            &format!("lambda_{}", a.left),
            &format!("lambda_{}", a.right),
        )
    }

    fn right_unitor(&self, a: &Self::Ob) -> Self::Mor {
        let src = self.tensor_ob(a, &self.unit_ob());
        ProdMor::new(
            src,
            a.clone(),
            &format!("rho_{}", a.left),
            &format!("rho_{}", a.right),
        )
    }
}

impl BraidedMonoidal for FiniteCatMonoidal {
    fn braiding(&self, a: &Self::Ob, b: &Self::Ob) -> Self::Mor {
        let src = self.tensor_ob(a, b);
        let tgt = self.tensor_ob(b, a);
        ProdMor::new(
            src,
            tgt,
            &format!("swap_({},{})", a.left, b.left),
            &format!("swap_({},{})", a.right, b.right),
        )
    }
}

impl SymmetricMonoidal for FiniteCatMonoidal {}

#[cfg(test)]
mod tests {
    use super::*;

    fn make_ob(l: &str, r: &str) -> ProdOb {
        ProdOb::new(l, r)
    }

    #[test]
    fn tensor_object_builds_expected_product_object() {
        let cat = FiniteCatMonoidal;
        let a = make_ob("A", "A'");
        let b = make_ob("B", "B'");
        let ab = cat.tensor_ob(&a, &b);
        assert_eq!(ab.left, "(A, B)");
        assert_eq!(ab.right, "(A', B')");
    }

    #[test]
    fn tensor_morphism_builds_expected_product_morphism() {
        let cat = FiniteCatMonoidal;
        let a = make_ob("A", "A'");
        let b = make_ob("B", "B'");
        let f = ProdMor::identity(&a);
        let g = ProdMor::identity(&b);
        let fg = cat.tensor_mor(&f, &g);
        assert_eq!(fg.left, "id_A x id_B");
        assert_eq!(fg.right, "id_A' x id_B'");
    }

    #[test]
    fn compose_returns_none_on_boundary_mismatch() {
        let cat = FiniteCatMonoidal;
        let a = make_ob("A", "A'");
        let b = make_ob("B", "B'");
        let f = ProdMor::identity(&a);
        let g = ProdMor::identity(&b);
        assert!(cat.compose(&f, &g).is_none());
    }
}
