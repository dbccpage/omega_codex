use crate::obstruction_engine::algebra::category_theory::category::Category;
use crate::obstruction_engine::algebra::category_theory::monoidal::{
    BraidedMonoidal, MonoidalCategory, SymmetricMonoidal,
};
use crate::obstruction_engine::types::{VecMor, VecOb};

/// VecMonoidal represents a symbolic monoidal category of vector-space-shaped objects.
pub struct VecMonoidal;

impl Category for VecMonoidal {
    type Ob = VecOb;
    type Mor = VecMor;

    fn id(&self, x: &Self::Ob) -> Self::Mor {
        VecMor::identity(x)
    }

    fn src(&self, f: &Self::Mor) -> Self::Ob {
        f.src.clone()
    }

    fn tgt(&self, f: &Self::Mor) -> Self::Ob {
        f.tgt.clone()
    }

    fn compose(&self, f: &Self::Mor, g: &Self::Mor) -> Option<Self::Mor> {
        (f.tgt == g.src).then(|| {
            VecMor::new(
                f.src.clone(),
                g.tgt.clone(),
                &format!("{} ; {}", f.name, g.name),
            )
        })
    }
}

impl MonoidalCategory for VecMonoidal {
    fn tensor_ob(&self, left: &Self::Ob, right: &Self::Ob) -> Self::Ob {
        VecOb::new(
            left.dim.saturating_mul(right.dim),
            &format!("{} tensor {}", left.name, right.name),
        )
    }

    fn tensor_mor(&self, left: &Self::Mor, right: &Self::Mor) -> Self::Mor {
        let src = self.tensor_ob(&left.src, &right.src);
        let tgt = self.tensor_ob(&left.tgt, &right.tgt);
        VecMor::new(src, tgt, &format!("{} tensor {}", left.name, right.name))
    }

    fn unit_ob(&self) -> Self::Ob {
        VecOb::one()
    }

    fn associator(&self, a: &Self::Ob, b: &Self::Ob, c: &Self::Ob) -> Self::Mor {
        let src = self.tensor_ob(&self.tensor_ob(a, b), c);
        let tgt = self.tensor_ob(a, &self.tensor_ob(b, c));
        VecMor::new(
            src,
            tgt,
            &format!("alpha_({},{},{})", a.name, b.name, c.name),
        )
    }

    fn left_unitor(&self, a: &Self::Ob) -> Self::Mor {
        let src = self.tensor_ob(&self.unit_ob(), a);
        VecMor::new(src, a.clone(), &format!("lambda_{}", a.name))
    }

    fn right_unitor(&self, a: &Self::Ob) -> Self::Mor {
        let src = self.tensor_ob(a, &self.unit_ob());
        VecMor::new(src, a.clone(), &format!("rho_{}", a.name))
    }
}

impl BraidedMonoidal for VecMonoidal {
    fn braiding(&self, a: &Self::Ob, b: &Self::Ob) -> Self::Mor {
        let src = self.tensor_ob(a, b);
        let tgt = self.tensor_ob(b, a);
        VecMor::new(src, tgt, &format!("sigma_({},{})", a.name, b.name))
    }
}

impl SymmetricMonoidal for VecMonoidal {}
