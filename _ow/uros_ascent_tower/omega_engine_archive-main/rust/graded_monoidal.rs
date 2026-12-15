use crate::obstruction_engine::algebra::category_theory::category::Category;
use crate::obstruction_engine::algebra::category_theory::monoidal::{
    BraidedMonoidal, MonoidalCategory, SymmetricMonoidal,
};
use crate::obstruction_engine::algebra::scalars::parity::{koszul_sign, parity_add};
use crate::obstruction_engine::types::{GradedMor, GradedOb, Parity};

/// GradedMonoidal models graded vector-space-like topology structure.
pub struct GradedMonoidal;

impl Category for GradedMonoidal {
    type Ob = GradedOb;
    type Mor = GradedMor;

    fn id(&self, x: &Self::Ob) -> Self::Mor {
        GradedMor::identity(x)
    }

    fn src(&self, f: &Self::Mor) -> Self::Ob {
        f.src.clone()
    }

    fn tgt(&self, f: &Self::Mor) -> Self::Ob {
        f.tgt.clone()
    }

    fn compose(&self, f: &Self::Mor, g: &Self::Mor) -> Option<Self::Mor> {
        (f.tgt == g.src).then(|| {
            GradedMor::with_sign(
                f.src.clone(),
                g.tgt.clone(),
                parity_add(f.parity, g.parity),
                &format!("{} ; {}", f.name, g.name),
                f.sign * g.sign,
            )
        })
    }
}

impl MonoidalCategory for GradedMonoidal {
    fn tensor_ob(&self, left: &Self::Ob, right: &Self::Ob) -> Self::Ob {
        GradedOb::new(
            &format!("{} tensor {}", left.name, right.name),
            parity_add(left.parity, right.parity),
        )
    }

    fn tensor_mor(&self, left: &Self::Mor, right: &Self::Mor) -> Self::Mor {
        let src = self.tensor_ob(&left.src, &right.src);
        let tgt = self.tensor_ob(&left.tgt, &right.tgt);
        let parity = parity_add(left.parity, right.parity);
        let sign = left.sign * right.sign * koszul_sign(right.parity, left.src.parity);
        GradedMor::with_sign(
            src,
            tgt,
            parity,
            &format!("{} tensor {}", left.name, right.name),
            sign,
        )
    }

    fn unit_ob(&self) -> Self::Ob {
        GradedOb::unit()
    }

    fn associator(&self, a: &Self::Ob, b: &Self::Ob, c: &Self::Ob) -> Self::Mor {
        let src = self.tensor_ob(&self.tensor_ob(a, b), c);
        let tgt = self.tensor_ob(a, &self.tensor_ob(b, c));
        GradedMor::new(
            src,
            tgt,
            Parity::Even,
            &format!("alpha_({},{},{})", a.name, b.name, c.name),
        )
    }

    fn left_unitor(&self, a: &Self::Ob) -> Self::Mor {
        let src = self.tensor_ob(&self.unit_ob(), a);
        GradedMor::new(src, a.clone(), Parity::Even, &format!("lambda_{}", a.name))
    }

    fn right_unitor(&self, a: &Self::Ob) -> Self::Mor {
        let src = self.tensor_ob(a, &self.unit_ob());
        GradedMor::new(src, a.clone(), Parity::Even, &format!("rho_{}", a.name))
    }
}

impl BraidedMonoidal for GradedMonoidal {
    fn braiding(&self, a: &Self::Ob, b: &Self::Ob) -> Self::Mor {
        let src = self.tensor_ob(a, b);
        let tgt = self.tensor_ob(b, a);
        GradedMor::with_sign(
            src,
            tgt,
            Parity::Even,
            &format!("sigma_({},{})", a.name, b.name),
            koszul_sign(a.parity, b.parity),
        )
    }
}

impl SymmetricMonoidal for GradedMonoidal {}
