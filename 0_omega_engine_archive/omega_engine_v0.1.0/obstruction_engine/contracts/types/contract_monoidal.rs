use std::fmt::Debug;
use std::hash::Hash;

pub trait MonoidalCategory {
    type Ob: Clone + Debug + PartialEq + Eq + Hash;
    type Mor: Clone + Debug + PartialEq + Eq;

    fn tensor_ob(&self, left: &Self::Ob, right: &Self::Ob) -> Self::Ob;
    fn tensor_mor(&self, left: &Self::Mor, right: &Self::Mor) -> Self::Mor;
    fn unit(&self) -> Self::Ob;
    fn associator(&self, a: &Self::Ob, b: &Self::Ob, c: &Self::Ob) -> Self::Mor;
    fn left_unitor(&self, a: &Self::Ob) -> Self::Mor;
    fn right_unitor(&self, a: &Self::Ob) -> Self::Mor;
    fn identity(&self, a: &Self::Ob) -> Self::Mor;
    fn compose(&self, first: &Self::Mor, second: &Self::Mor) -> Option<Self::Mor>;
    fn source(&self, morphism: &Self::Mor) -> Self::Ob;
    fn target(&self, morphism: &Self::Mor) -> Self::Ob;
    fn mor_eq(&self, left: &Self::Mor, right: &Self::Mor) -> bool;
}

pub trait BraidedMonoidal: MonoidalCategory {
    fn braiding(&self, a: &Self::Ob, b: &Self::Ob) -> Self::Mor;
}

pub trait SymmetricMonoidal: BraidedMonoidal {}
