
use crate::ascent::lambdas::l097::linear::Parity;
use std::fmt::Debug;
use std::hash::Hash;

pub trait MonoidalCategory {
    type Ob: Clone + Debug + PartialEq + Eq + Hash;

    type Mor: Clone + Debug + PartialEq + Eq;

    fn tensor_ob(&self, a: &Self::Ob, b: &Self::Ob) -> Self::Ob;

    fn tensor_mor(&self, f: &Self::Mor, g: &Self::Mor) -> Self::Mor;

    fn unit(&self) -> Self::Ob;

    fn associator(&self, a: &Self::Ob, b: &Self::Ob, c: &Self::Ob) -> Self::Mor;

    fn left_unitor(&self, a: &Self::Ob) -> Self::Mor;

    fn right_unitor(&self, a: &Self::Ob) -> Self::Mor;

    fn identity(&self, a: &Self::Ob) -> Self::Mor;

    fn compose(&self, f: &Self::Mor, g: &Self::Mor) -> Option<Self::Mor>;

    fn source(&self, f: &Self::Mor) -> Self::Ob;

    fn target(&self, f: &Self::Mor) -> Self::Ob;

    fn mor_eq(&self, f: &Self::Mor, g: &Self::Mor) -> bool;

    fn check_pentagon(&self, a: &Self::Ob, b: &Self::Ob, c: &Self::Ob, d: &Self::Ob) -> bool {
        let ab = self.tensor_ob(a, b);
        let cd = self.tensor_ob(c, d);
        let alpha_abc_d = self.associator(&ab, c, d);
        let alpha_a_bcd = self.associator(a, b, &cd);
        let left = self.compose(&alpha_abc_d, &alpha_a_bcd);

        let bc = self.tensor_ob(b, c);
        let alpha_abc = self.associator(a, b, c);
        let id_d = self.identity(d);
        let alpha_abc_tensor_id = self.tensor_mor(&alpha_abc, &id_d);

        let alpha_a_bc_d = self.associator(a, &bc, d);
        let step1 = self.compose(&alpha_abc_tensor_id, &alpha_a_bc_d);

        let id_a = self.identity(a);
        let alpha_bcd = self.associator(b, c, d);
        let id_tensor_alpha = self.tensor_mor(&id_a, &alpha_bcd);

        let right = step1.and_then(|s| self.compose(&s, &id_tensor_alpha));

        match (left, right) {
            (Some(l), Some(r)) => self.mor_eq(&l, &r),
            _ => false,
        }
    }

    fn check_triangle(&self, a: &Self::Ob, b: &Self::Ob) -> bool {
        let i = self.unit();
        let _ai = self.tensor_ob(a, &i);

        let alpha = self.associator(a, &i, b);
        let id_a = self.identity(a);
        let lambda_b = self.left_unitor(b);
        let id_tensor_lambda = self.tensor_mor(&id_a, &lambda_b);
        let left = self.compose(&alpha, &id_tensor_lambda);

        let rho_a = self.right_unitor(a);
        let id_b = self.identity(b);
        let right = self.tensor_mor(&rho_a, &id_b);

        match left {
            Some(l) => self.mor_eq(&l, &right),
            None => false,
        }
    }
}

pub trait BraidedMonoidal: MonoidalCategory {
    fn braiding(&self, a: &Self::Ob, b: &Self::Ob) -> Self::Mor;

    fn check_hexagon_1(&self, a: &Self::Ob, b: &Self::Ob, c: &Self::Ob) -> bool {
        let bc = self.tensor_ob(b, c);
        let alpha_abc = self.associator(a, b, c);
        let sigma_a_bc = self.braiding(a, &bc);
        let alpha_bca = self.associator(b, c, a);

        let step1 = self.compose(&alpha_abc, &sigma_a_bc);
        let left = step1.and_then(|s| self.compose(&s, &alpha_bca));

        let sigma_ab = self.braiding(a, b);
        let id_c = self.identity(c);
        let sigma_ab_tensor_id = self.tensor_mor(&sigma_ab, &id_c);

        let alpha_bac = self.associator(b, a, c);
        let step2 = self.compose(&sigma_ab_tensor_id, &alpha_bac);

        let id_b = self.identity(b);
        let sigma_ac = self.braiding(a, c);
        let id_tensor_sigma = self.tensor_mor(&id_b, &sigma_ac);

        let right = step2.and_then(|s| self.compose(&s, &id_tensor_sigma));

        match (left, right) {
            (Some(l), Some(r)) => self.mor_eq(&l, &r),
            _ => false,
        }
    }

    fn check_hexagon_2(&self, a: &Self::Ob, b: &Self::Ob, c: &Self::Ob) -> bool {

        let ab = self.tensor_ob(a, b);
        let sigma_ab_c = self.braiding(&ab, c);
        let alpha_cab = self.associator(c, a, b);

        let step1 = self.compose(&sigma_ab_c, &alpha_cab);

        let id_a = self.identity(a);
        let sigma_bc = self.braiding(b, c);
        let id_tensor_sigma = self.tensor_mor(&id_a, &sigma_bc);

        let alpha_acb = self.associator(a, c, b);
        let step2 = self.compose(&id_tensor_sigma, &alpha_acb);

        let sigma_ac = self.braiding(a, c);
        let id_b = self.identity(b);
        let sigma_tensor_id = self.tensor_mor(&sigma_ac, &id_b);

        let right = step2.and_then(|s| self.compose(&s, &sigma_tensor_id));

        match (step1, right) {
            (Some(l), Some(r)) => self.mor_eq(&l, &r),
            _ => false,
        }
    }
}

pub trait SymmetricMonoidal: BraidedMonoidal {
    fn check_symmetry(&self, a: &Self::Ob, b: &Self::Ob) -> bool {
        let sigma_ab = self.braiding(a, b);
        let sigma_ba = self.braiding(b, a);

        let composed = self.compose(&sigma_ab, &sigma_ba);
        let ab = self.tensor_ob(a, b);
        let id_ab = self.identity(&ab);

        match composed {
            Some(c) => self.mor_eq(&c, &id_ab),
            None => false,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct VecOb {
    pub dim: usize,
    pub name: String,
}

impl VecOb {
    pub fn new(dim: usize, name: &str) -> Self {
        Self {
            dim,
            name: name.to_string(),
        }
    }

    pub fn zero() -> Self {
        Self::new(0, "0")
    }

    pub fn one() -> Self {
        Self::new(1, "k")
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VecMor {
    pub src: VecOb,
    pub tgt: VecOb,
    pub name: String,
}

impl VecMor {
    pub fn new(src: VecOb, tgt: VecOb, name: &str) -> Self {
        Self {
            src,
            tgt,
            name: name.to_string(),
        }
    }

    pub fn identity(v: &VecOb) -> Self {
        Self::new(v.clone(), v.clone(), &format!("id_{}", v.name))
    }
}

pub struct VecMonoidal;

impl MonoidalCategory for VecMonoidal {
    type Ob = VecOb;
    type Mor = VecMor;

    fn tensor_ob(&self, a: &Self::Ob, b: &Self::Ob) -> Self::Ob {
        VecOb::new(a.dim * b.dim, &format!("{} tensor {}", a.name, b.name))
    }

    fn tensor_mor(&self, f: &Self::Mor, g: &Self::Mor) -> Self::Mor {
        let src = self.tensor_ob(&f.src, &g.src);
        let tgt = self.tensor_ob(&f.tgt, &g.tgt);
        VecMor::new(src, tgt, &format!("{} tensor {}", f.name, g.name))
    }

    fn unit(&self) -> Self::Ob {
        VecOb::one()
    }

    fn associator(&self, a: &Self::Ob, b: &Self::Ob, c: &Self::Ob) -> Self::Mor {
        let ab = self.tensor_ob(a, b);
        let bc = self.tensor_ob(b, c);
        let src = self.tensor_ob(&ab, c);
        let tgt = self.tensor_ob(a, &bc);
        VecMor::new(
            src,
            tgt,
            &format!("alpha_({},{},{})", a.name, b.name, c.name),
        )
    }

    fn left_unitor(&self, a: &Self::Ob) -> Self::Mor {
        let i = self.unit();
        let src = self.tensor_ob(&i, a);
        VecMor::new(src, a.clone(), &format!("lambda_{}", a.name))
    }

    fn right_unitor(&self, a: &Self::Ob) -> Self::Mor {
        let i = self.unit();
        let src = self.tensor_ob(a, &i);
        VecMor::new(src, a.clone(), &format!("rho_{}", a.name))
    }

    fn identity(&self, a: &Self::Ob) -> Self::Mor {
        VecMor::identity(a)
    }

    fn compose(&self, f: &Self::Mor, g: &Self::Mor) -> Option<Self::Mor> {
        if f.tgt != g.src {
            return None;
        }
        Some(VecMor::new(
            f.src.clone(),
            g.tgt.clone(),
            &format!("{} ; {}", f.name, g.name),
        ))
    }

    fn source(&self, f: &Self::Mor) -> Self::Ob {
        f.src.clone()
    }

    fn target(&self, f: &Self::Mor) -> Self::Ob {
        f.tgt.clone()
    }

    fn mor_eq(&self, f: &Self::Mor, g: &Self::Mor) -> bool {
        f.src == g.src && f.tgt == g.tgt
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

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct GradedOb {
    pub name: String,
    pub parity: Parity,
}

impl GradedOb {
    pub fn new(name: &str, parity: Parity) -> Self {
        Self {
            name: name.to_string(),
            parity,
        }
    }

    pub fn even(name: &str) -> Self {
        Self::new(name, Parity::Even)
    }

    pub fn odd(name: &str) -> Self {
        Self::new(name, Parity::Odd)
    }

    pub fn unit() -> Self {
        Self::even("I")
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GradedMor {
    pub src: GradedOb,
    pub tgt: GradedOb,
    pub parity: Parity,
    pub name: String,
    pub sign: i8,
}

impl GradedMor {
    pub fn new(src: GradedOb, tgt: GradedOb, parity: Parity, name: &str) -> Self {
        Self {
            src,
            tgt,
            parity,
            name: name.to_string(),
            sign: 1,
        }
    }

    pub fn with_sign(src: GradedOb, tgt: GradedOb, parity: Parity, name: &str, sign: i8) -> Self {
        Self {
            src,
            tgt,
            parity,
            name: name.to_string(),
            sign,
        }
    }

    pub fn identity(ob: &GradedOb) -> Self {
        Self::new(
            ob.clone(),
            ob.clone(),
            Parity::Even,
            &format!("id_{}", ob.name),
        )
    }

    pub fn koszul_sign(p1: Parity, p2: Parity) -> i8 {
        if p1 == Parity::Odd && p2 == Parity::Odd {
            -1
        } else {
            1
        }
    }
}

pub struct GradedMonoidal;

impl MonoidalCategory for GradedMonoidal {
    type Ob = GradedOb;
    type Mor = GradedMor;

    fn tensor_ob(&self, a: &Self::Ob, b: &Self::Ob) -> Self::Ob {
        GradedOb::new(
            &format!("{} tensor {}", a.name, b.name),
            a.parity * b.parity,
        )
    }

    fn tensor_mor(&self, f: &Self::Mor, g: &Self::Mor) -> Self::Mor {
        let src = self.tensor_ob(&f.src, &g.src);
        let tgt = self.tensor_ob(&f.tgt, &g.tgt);
        let parity = f.parity * g.parity;
        let koszul = GradedMor::koszul_sign(g.parity, f.src.parity);
        let sign = f.sign * g.sign * koszul;
        GradedMor::with_sign(
            src,
            tgt,
            parity,
            &format!("{} tensor {}", f.name, g.name),
            sign,
        )
    }

    fn unit(&self) -> Self::Ob {
        GradedOb::unit()
    }

    fn associator(&self, a: &Self::Ob, b: &Self::Ob, c: &Self::Ob) -> Self::Mor {
        let ab = self.tensor_ob(a, b);
        let bc = self.tensor_ob(b, c);
        let src = self.tensor_ob(&ab, c);
        let tgt = self.tensor_ob(a, &bc);
        GradedMor::new(
            src,
            tgt,
            Parity::Even,
            &format!("alpha_({},{},{})", a.name, b.name, c.name),
        )
    }

    fn left_unitor(&self, a: &Self::Ob) -> Self::Mor {
        let i = self.unit();
        let src = self.tensor_ob(&i, a);
        GradedMor::new(src, a.clone(), Parity::Even, &format!("lambda_{}", a.name))
    }

    fn right_unitor(&self, a: &Self::Ob) -> Self::Mor {
        let i = self.unit();
        let src = self.tensor_ob(a, &i);
        GradedMor::new(src, a.clone(), Parity::Even, &format!("rho_{}", a.name))
    }

    fn identity(&self, a: &Self::Ob) -> Self::Mor {
        GradedMor::identity(a)
    }

    fn compose(&self, f: &Self::Mor, g: &Self::Mor) -> Option<Self::Mor> {
        if f.tgt != g.src {
            return None;
        }
        let parity = f.parity * g.parity;
        let sign = f.sign * g.sign;
        Some(GradedMor::with_sign(
            f.src.clone(),
            g.tgt.clone(),
            parity,
            &format!("{} ; {}", f.name, g.name),
            sign,
        ))
    }

    fn source(&self, f: &Self::Mor) -> Self::Ob {
        f.src.clone()
    }

    fn target(&self, f: &Self::Mor) -> Self::Ob {
        f.tgt.clone()
    }

    fn mor_eq(&self, f: &Self::Mor, g: &Self::Mor) -> bool {
        f.src == g.src && f.tgt == g.tgt && f.sign == g.sign
    }
}

impl BraidedMonoidal for GradedMonoidal {
    fn braiding(&self, a: &Self::Ob, b: &Self::Ob) -> Self::Mor {
        let src = self.tensor_ob(a, b);
        let tgt = self.tensor_ob(b, a);
        let sign = GradedMor::koszul_sign(a.parity, b.parity);
        GradedMor::with_sign(
            src,
            tgt,
            Parity::Even,
            &format!("sigma_({},{})", a.name, b.name),
            sign,
        )
    }
}

impl SymmetricMonoidal for GradedMonoidal {}

use crate::ascent::lambdas::l161::structcat::FiniteCategory;

pub struct FiniteCatMonoidal {
    pub cat: FiniteCategory,
}

impl FiniteCatMonoidal {
    pub fn new(cat: FiniteCategory) -> Self {
        Self { cat }
    }

    fn product_obj(a: &str, b: &str) -> String {
        format!("({}, {})", a, b)
    }

    fn product_mor(f: &str, g: &str) -> String {
        format!("{} x {}", f, g)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ProdOb {
    pub left: String,
    pub right: String,
}

impl ProdOb {
    pub fn new(left: &str, right: &str) -> Self {
        Self {
            left: left.to_string(),
            right: right.to_string(),
        }
    }

    pub fn terminal() -> Self {
        Self::new("*", "*")
    }

    pub fn name(&self) -> String {
        FiniteCatMonoidal::product_obj(&self.left, &self.right)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProdMor {
    pub src: ProdOb,
    pub tgt: ProdOb,
    pub left: String,
    pub right: String,
}

impl ProdMor {
    pub fn new(src: ProdOb, tgt: ProdOb, left: &str, right: &str) -> Self {
        Self {
            src,
            tgt,
            left: left.to_string(),
            right: right.to_string(),
        }
    }

    pub fn name(&self) -> String {
        FiniteCatMonoidal::product_mor(&self.left, &self.right)
    }

    pub fn identity(ob: &ProdOb) -> Self {
        Self::new(
            ob.clone(),
            ob.clone(),
            &format!("id_{}", ob.left),
            &format!("id_{}", ob.right),
        )
    }
}

impl MonoidalCategory for FiniteCatMonoidal {
    type Ob = ProdOb;
    type Mor = ProdMor;

    fn tensor_ob(&self, a: &Self::Ob, b: &Self::Ob) -> Self::Ob {
        ProdOb::new(&a.name(), &b.name())
    }

    fn tensor_mor(&self, f: &Self::Mor, g: &Self::Mor) -> Self::Mor {
        let src = self.tensor_ob(&f.src, &g.src);
        let tgt = self.tensor_ob(&f.tgt, &g.tgt);
        ProdMor::new(src, tgt, &f.name(), &g.name())
    }

    fn unit(&self) -> Self::Ob {
        ProdOb::terminal()
    }

    fn associator(&self, a: &Self::Ob, b: &Self::Ob, c: &Self::Ob) -> Self::Mor {
        let ab = self.tensor_ob(a, b);
        let bc = self.tensor_ob(b, c);
        let src = self.tensor_ob(&ab, c);
        let tgt = self.tensor_ob(a, &bc);
        ProdMor::new(
            src,
            tgt,
            &format!("alpha_({},{},{})", a.name(), b.name(), c.name()),
            "id_*",
        )
    }

    fn left_unitor(&self, a: &Self::Ob) -> Self::Mor {
        let i = self.unit();
        let src = self.tensor_ob(&i, a);
        ProdMor::new(src, a.clone(), &format!("lambda_{}", a.name()), "id_*")
    }

    fn right_unitor(&self, a: &Self::Ob) -> Self::Mor {
        let i = self.unit();
        let src = self.tensor_ob(a, &i);
        ProdMor::new(src, a.clone(), &format!("rho_{}", a.name()), "id_*")
    }

    fn identity(&self, a: &Self::Ob) -> Self::Mor {
        ProdMor::identity(a)
    }

    fn compose(&self, f: &Self::Mor, g: &Self::Mor) -> Option<Self::Mor> {
        if f.tgt != g.src {
            return None;
        }
        Some(ProdMor::new(
            f.src.clone(),
            g.tgt.clone(),
            &format!("{} ; {}", f.left, g.left),
            &format!("{} ; {}", f.right, g.right),
        ))
    }

    fn source(&self, f: &Self::Mor) -> Self::Ob {
        f.src.clone()
    }

    fn target(&self, f: &Self::Mor) -> Self::Ob {
        f.tgt.clone()
    }

    fn mor_eq(&self, f: &Self::Mor, g: &Self::Mor) -> bool {
        f.src == g.src && f.tgt == g.tgt
    }
}

impl BraidedMonoidal for FiniteCatMonoidal {
    fn braiding(&self, a: &Self::Ob, b: &Self::Ob) -> Self::Mor {
        let src = self.tensor_ob(a, b);
        let tgt = self.tensor_ob(b, a);
        ProdMor::new(
            src,
            tgt,
            &format!("swap_{}", a.name()),
            &format!("swap_{}", b.name()),
        )
    }
}

impl SymmetricMonoidal for FiniteCatMonoidal {}

pub fn verify_monoidal_coherence<M: MonoidalCategory>(
    cat: &M,
    objects: &[M::Ob],
) -> Result<(), String> {
    let pentagon_failure = objects
        .iter()
        .flat_map(|a| objects.iter().map(move |b| (a, b)))
        .flat_map(|(a, b)| objects.iter().map(move |c| (a, b, c)))
        .flat_map(|(a, b, c)| objects.iter().map(move |d| (a, b, c, d)))
        .find(|(a, b, c, d)| !cat.check_pentagon(a, b, c, d));

    if let Some((a, b, c, d)) = pentagon_failure {
        return Err(format!(
            "Pentagon axiom failed for ({:?}, {:?}, {:?}, {:?})",
            a, b, c, d
        ));
    }

    let triangle_failure = objects
        .iter()
        .flat_map(|a| objects.iter().map(move |b| (a, b)))
        .find(|(a, b)| !cat.check_triangle(a, b));

    if let Some((a, b)) = triangle_failure {
        return Err(format!("Triangle axiom failed for ({:?}, {:?})", a, b));
    }

    Ok(())
}

pub fn verify_braiding_coherence<M: BraidedMonoidal>(
    cat: &M,
    objects: &[M::Ob],
) -> Result<(), String> {
    let hexagon_failure = objects
        .iter()
        .flat_map(|a| objects.iter().map(move |b| (a, b)))
        .flat_map(|(a, b)| objects.iter().map(move |c| (a, b, c)))
        .find_map(|(a, b, c)| {
            if !cat.check_hexagon_1(a, b, c) {
                Some((1, a, b, c))
            } else if !cat.check_hexagon_2(a, b, c) {
                Some((2, a, b, c))
            } else {
                None
            }
        });

    if let Some((hex_num, a, b, c)) = hexagon_failure {
        return Err(format!(
            "Hexagon {} axiom failed for ({:?}, {:?}, {:?})",
            hex_num, a, b, c
        ));
    }

    Ok(())
}

pub fn verify_symmetry<M: SymmetricMonoidal>(cat: &M, objects: &[M::Ob]) -> Result<(), String> {
    let symmetry_failure = objects
        .iter()
        .flat_map(|a| objects.iter().map(move |b| (a, b)))
        .find(|(a, b)| !cat.check_symmetry(a, b));

    if let Some((a, b)) = symmetry_failure {
        return Err(format!("Symmetry axiom failed for ({:?}, {:?})", a, b));
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_vec_monoidal_tensor_dimensions() {
        let cat = VecMonoidal;
        let v2 = VecOb::new(2, "V2");
        let v3 = VecOb::new(3, "V3");

        let tensor = cat.tensor_ob(&v2, &v3);
        assert_eq!(tensor.dim, 6, "dim(V2 tensor V3) = 2 * 3 = 6");
    }

    #[test]
    fn test_vec_monoidal_unit() {
        let cat = VecMonoidal;
        let i = cat.unit();
        let v = VecOb::new(5, "V");

        let iv = cat.tensor_ob(&i, &v);
        let vi = cat.tensor_ob(&v, &i);

        assert_eq!(iv.dim, v.dim, "I tensor V has same dimension as V");
        assert_eq!(vi.dim, v.dim, "V tensor I has same dimension as V");
    }

    #[test]
    fn test_vec_monoidal_pentagon() {
        let cat = VecMonoidal;
        let a = VecOb::new(2, "A");
        let b = VecOb::new(3, "B");
        let c = VecOb::new(4, "C");
        let d = VecOb::new(5, "D");

        assert!(
            cat.check_pentagon(&a, &b, &c, &d),
            "Pentagon axiom should hold for VecMonoidal"
        );
    }

    #[test]
    fn test_vec_monoidal_triangle() {
        let cat = VecMonoidal;
        let a = VecOb::new(2, "A");
        let b = VecOb::new(3, "B");

        assert!(
            cat.check_triangle(&a, &b),
            "Triangle axiom should hold for VecMonoidal"
        );
    }

    #[test]
    fn test_vec_monoidal_symmetry() {
        let cat = VecMonoidal;
        let a = VecOb::new(2, "A");
        let b = VecOb::new(3, "B");

        assert!(
            cat.check_symmetry(&a, &b),
            "Symmetry axiom should hold for VecMonoidal"
        );
    }

    #[test]
    fn test_graded_monoidal_parity_tensor() {
        let cat = GradedMonoidal;
        let even = GradedOb::even("E");
        let odd = GradedOb::odd("O");

        assert_eq!(
            cat.tensor_ob(&even, &even).parity,
            Parity::Even,
            "Even tensor Even = Even"
        );

        assert_eq!(
            cat.tensor_ob(&even, &odd).parity,
            Parity::Odd,
            "Even tensor Odd = Odd"
        );

        assert_eq!(
            cat.tensor_ob(&odd, &even).parity,
            Parity::Odd,
            "Odd tensor Even = Odd"
        );

        assert_eq!(
            cat.tensor_ob(&odd, &odd).parity,
            Parity::Even,
            "Odd tensor Odd = Even (two fermions make a boson)"
        );
    }

    #[test]
    fn test_graded_monoidal_koszul_sign_braiding() {
        let cat = GradedMonoidal;
        let odd1 = GradedOb::odd("psi");
        let odd2 = GradedOb::odd("phi");
        let even = GradedOb::even("x");

        let sigma_odd_odd = cat.braiding(&odd1, &odd2);
        assert_eq!(
            sigma_odd_odd.sign, -1,
            "sigma(odd, odd) should have Koszul sign -1"
        );

        let sigma_odd_even = cat.braiding(&odd1, &even);
        assert_eq!(
            sigma_odd_even.sign, 1,
            "sigma(odd, even) should have Koszul sign +1"
        );

        let sigma_even_odd = cat.braiding(&even, &odd1);
        assert_eq!(
            sigma_even_odd.sign, 1,
            "sigma(even, odd) should have Koszul sign +1"
        );

        let even2 = GradedOb::even("y");
        let sigma_even_even = cat.braiding(&even, &even2);
        assert_eq!(
            sigma_even_even.sign, 1,
            "sigma(even, even) should have Koszul sign +1"
        );
    }

    #[test]
    fn test_graded_monoidal_hexagons() {
        let cat = GradedMonoidal;
        let a = GradedOb::even("A");
        let b = GradedOb::odd("B");
        let c = GradedOb::even("C");

        assert!(
            cat.check_hexagon_1(&a, &b, &c),
            "Hexagon 1 should hold for GradedMonoidal"
        );

        assert!(
            cat.check_hexagon_2(&a, &b, &c),
            "Hexagon 2 should hold for GradedMonoidal"
        );
    }

    #[test]
    fn test_graded_monoidal_symmetry() {
        let cat = GradedMonoidal;
        let even = GradedOb::even("E");
        let odd = GradedOb::odd("O");

        assert!(
            cat.check_symmetry(&even, &even),
            "Symmetry for (even, even)"
        );
        assert!(cat.check_symmetry(&even, &odd), "Symmetry for (even, odd)");
        assert!(cat.check_symmetry(&odd, &even), "Symmetry for (odd, even)");
        assert!(cat.check_symmetry(&odd, &odd), "Symmetry for (odd, odd)");
    }

    #[test]
    fn test_graded_odd_odd_sign_accumulation() {
        let cat = GradedMonoidal;
        let odd1 = GradedOb::odd("psi");
        let odd2 = GradedOb::odd("phi");

        let sigma1 = cat.braiding(&odd1, &odd2);
        assert_eq!(sigma1.sign, -1);

        let sigma2 = cat.braiding(&odd2, &odd1);
        assert_eq!(sigma2.sign, -1);

        let composed = cat.compose(&sigma1, &sigma2);
        assert!(composed.is_some());
        assert_eq!(
            composed.unwrap().sign,
            1,
            "sigma . sigma = id should have sign +1"
        );
    }

    #[test]
    fn test_graded_tensor_morphism_koszul() {
        let cat = GradedMonoidal;
        let odd_src = GradedOb::odd("O_src");
        let odd_tgt = GradedOb::odd("O_tgt");
        let even_src = GradedOb::even("E_src");
        let even_tgt = GradedOb::even("E_tgt");

        let f = GradedMor::new(odd_src.clone(), odd_tgt.clone(), Parity::Odd, "f");
        let g = GradedMor::new(even_src.clone(), even_tgt.clone(), Parity::Odd, "g");

        let tensor = cat.tensor_mor(&f, &g);
        assert_eq!(
            tensor.sign, -1,
            "Tensor of odd morphism and source with odd parity gives -1"
        );
    }

    #[test]
    fn test_finite_cat_monoidal_unit() {
        let cat = FiniteCatMonoidal::new(FiniteCategory::arrow2());
        let unit = cat.unit();
        assert_eq!(unit.left, "*");
        assert_eq!(unit.right, "*");
    }

    #[test]
    fn test_finite_cat_monoidal_tensor() {
        let cat = FiniteCatMonoidal::new(FiniteCategory::arrow2());
        let a = ProdOb::new("a", "a");
        let b = ProdOb::new("b", "b");

        let tensor = cat.tensor_ob(&a, &b);
        assert!(tensor.name().contains("(a, a)"));
        assert!(tensor.name().contains("(b, b)"));
    }

    #[test]
    fn test_compose_braiding_with_associator() {
        let cat = GradedMonoidal;
        let a = GradedOb::odd("A");
        let b = GradedOb::even("B");
        let c = GradedOb::odd("C");

        let alpha = cat.associator(&a, &b, &c);

        let bc = cat.tensor_ob(&b, &c);
        let a_bc = cat.tensor_ob(&a, &bc);
        let sigma = cat.braiding(&a, &bc);

        let composed = cat.compose(&alpha, &sigma);
        assert!(
            composed.is_some(),
            "Should be able to compose braiding with associator"
        );
    }

    #[test]
    fn test_mac_lane_coherence_small() {
        let cat = VecMonoidal;
        let a = VecOb::new(2, "A");
        let b = VecOb::new(3, "B");

        assert!(cat.check_triangle(&a, &b));
        assert!(cat.check_triangle(&b, &a));
    }

    #[test]
    fn test_verify_coherence_graded() {
        let cat = GradedMonoidal;
        let objects = vec![GradedOb::even("E1"), GradedOb::odd("O1")];

        let result = verify_monoidal_coherence(&cat, &objects);
        assert!(result.is_ok(), "Monoidal coherence: {:?}", result);

        let result = verify_braiding_coherence(&cat, &objects);
        assert!(result.is_ok(), "Braiding coherence: {:?}", result);

        let result = verify_symmetry(&cat, &objects);
        assert!(result.is_ok(), "Symmetry: {:?}", result);
    }

    #[test]
    fn test_tensor_functoriality() {
        let cat = VecMonoidal;
        let v1 = VecOb::new(2, "V1");
        let v2 = VecOb::new(3, "V2");
        let v3 = VecOb::new(4, "V3");

        let f = VecMor::new(v1.clone(), v2.clone(), "f");
        let g = VecMor::new(v2.clone(), v3.clone(), "g");

        let w1 = VecOb::new(5, "W1");
        let w2 = VecOb::new(6, "W2");
        let w3 = VecOb::new(7, "W3");

        let h = VecMor::new(w1.clone(), w2.clone(), "h");
        let k = VecMor::new(w2.clone(), w3.clone(), "k");

        let gf = cat.compose(&f, &g).unwrap();
        let kh = cat.compose(&h, &k).unwrap();
        let left = cat.tensor_mor(&gf, &kh);

        let f_tensor_h = cat.tensor_mor(&f, &h);
        let g_tensor_k = cat.tensor_mor(&g, &k);
        let right = cat.compose(&f_tensor_h, &g_tensor_k).unwrap();

        assert_eq!(cat.source(&left), cat.source(&right));
        assert_eq!(cat.target(&left), cat.target(&right));
    }

    #[test]
    fn test_unit_object_properties() {
        let cat = GradedMonoidal;
        let i = cat.unit();
        let a = GradedOb::odd("A");

        let ia = cat.tensor_ob(&i, &a);
        assert_eq!(ia.parity, a.parity, "I tensor A should preserve parity");

        let ai = cat.tensor_ob(&a, &i);
        assert_eq!(ai.parity, a.parity, "A tensor I should preserve parity");

        assert_eq!(i.parity, Parity::Even, "Unit object should be even");
    }

    #[test]
    fn test_non_composable_morphisms() {
        let cat = VecMonoidal;
        let v2 = VecOb::new(2, "V2");
        let v3 = VecOb::new(3, "V3");
        let v4 = VecOb::new(4, "V4");

        let f = VecMor::new(v2.clone(), v3.clone(), "f");
        let g = VecMor::new(v4.clone(), v2.clone(), "g");

        let result = cat.compose(&f, &g);
        assert!(
            result.is_none(),
            "Should not be able to compose non-composable morphisms"
        );
    }

    #[test]
    fn test_graded_sign_preservation_through_identity() {
        let cat = GradedMonoidal;
        let odd = GradedOb::odd("O");

        let id = cat.identity(&odd);
        assert_eq!(id.sign, 1, "Identity should have sign +1");
        assert_eq!(id.parity, Parity::Even, "Identity should be even");

        let f = GradedMor::with_sign(odd.clone(), odd.clone(), Parity::Odd, "f", -1);
        let f_id = cat.compose(&f, &id).unwrap();
        assert_eq!(
            f_id.sign, f.sign,
            "Composing with identity should preserve sign"
        );
    }
}
