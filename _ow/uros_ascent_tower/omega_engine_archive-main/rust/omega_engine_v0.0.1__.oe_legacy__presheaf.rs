
use std::collections::{BTreeMap, BTreeSet};

use crate::ascent::lambdas::l096::heyting::HeytingAlgebra;
use crate::ascent::lambdas::l161::structcat::{FiniteCategory, Mor, Obj};

pub trait Presheaf {
    type Element: Clone + Eq + std::hash::Hash + Ord;

    fn ob_map(&self, c: &Obj) -> BTreeSet<Self::Element>;

    fn mor_map(&self, f: &Mor, y: &Self::Element) -> Option<Self::Element>;
}

#[derive(Clone, Debug)]
pub struct Sieve {
    pub target: Obj,
    pub morphisms: BTreeSet<String>,
}

impl PartialEq for Sieve {
    fn eq(&self, other: &Self) -> bool {
        self.target == other.target && self.morphisms == other.morphisms
    }
}

impl Eq for Sieve {}

impl Sieve {
    pub fn empty(target: Obj) -> Self {
        Sieve {
            target: target.clone(),
            morphisms: BTreeSet::new(),
        }
    }

    pub fn maximal(cat: &FiniteCategory, target: &Obj) -> Self {
        let morphisms: BTreeSet<String> = cat
            .morphisms
            .iter()
            .filter(|m| &m.tgt == target)
            .map(|m| m.name.clone())
            .collect();
        Sieve {
            target: target.clone(),
            morphisms,
        }
    }

    pub fn closure(mut self, cat: &FiniteCategory) -> Self {
        let mut changed = true;
        loop {
            if !(changed) {
                break;
            }
            {
                changed = false;
                let names: Vec<String> = self.morphisms.iter().cloned().collect();
                {
                    let mut __iter = (names).into_iter();
                    loop {
                        match __iter.next() {
                            Some(m_name) => {
                                let m = cat.morphisms.iter().find(|x| x.name == m_name);
                                if let Some(m) = m {
                                    {
                                        let mut __iter = (&cat.morphisms).into_iter();
                                        loop {
                                            match __iter.next() {
                                                Some(g) => {
                                                    if g.tgt != m.src {
                                                        continue;
                                                    }
                                                    if let Some(gof) = cat.compose2(g, m) {
                                                        if !self.morphisms.contains(&gof.name) {
                                                            self.morphisms.insert(gof.name.clone());
                                                            changed = true;
                                                        }
                                                    }
                                                }
                                                None => break,
                                            }
                                        }
                                    }
                                }
                            }
                            None => break,
                        }
                    }
                }
            }
        }
        self
    }

    pub fn from_morphisms(cat: &FiniteCategory, target: Obj, names: BTreeSet<String>) -> Self {
        let mut morphisms = BTreeSet::new();
        {
            let mut __iter = (&names).into_iter();
            loop {
                match __iter.next() {
                    Some(name) => {
                        if let Some(m) = cat.morphisms.iter().find(|x| &x.name == name) {
                            if m.tgt == target {
                                morphisms.insert(name.clone());
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        Sieve {
            target: target.clone(),
            morphisms,
        }
        .closure(cat)
    }

    pub fn pullback(cat: &FiniteCategory, f: &Mor, s: &Sieve) -> Option<Sieve> {
        if f.tgt != s.target {
            return None;
        }
        let mut morphisms = BTreeSet::new();
        {
            let mut __iter = (&cat.morphisms).into_iter();
            loop {
                match __iter.next() {
                    Some(g) => {
                        if g.tgt != f.src {
                            continue;
                        }
                        if let Some(fg) = cat.compose2(g, f) {
                            if s.morphisms.contains(&fg.name) {
                                morphisms.insert(g.name.clone());
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        Some(
            Sieve {
                target: f.src.clone(),
                morphisms,
            }
            .closure(cat),
        )
    }

    pub fn meet(&self, other: &Sieve) -> Option<Sieve> {
        if self.target != other.target {
            return None;
        }
        Some(Sieve {
            target: self.target.clone(),
            morphisms: self
                .morphisms
                .intersection(&other.morphisms)
                .cloned()
                .collect(),
        })
    }

    pub fn join_with_closure(&self, other: &Sieve, cat: &FiniteCategory) -> Option<Sieve> {
        if self.target != other.target {
            return None;
        }
        let morphisms: BTreeSet<String> = self.morphisms.union(&other.morphisms).cloned().collect();
        Some(Sieve::from_morphisms(cat, self.target.clone(), morphisms))
    }
}

pub struct SubobjectClassifier<'a> {
    pub cat: &'a FiniteCategory,
}

impl<'a> SubobjectClassifier<'a> {
    pub fn new(cat: &'a FiniteCategory) -> Self {
        SubobjectClassifier { cat }
    }

    pub fn omega_at(&self, c: &Obj) -> Vec<Sieve> {
        let max = Sieve::maximal(self.cat, c);
        let empty = Sieve::empty(c.clone());
        let mut out = vec![empty.clone(), max.clone()];
        let all_mor: Vec<&Mor> = self.cat.morphisms.iter().filter(|m| &m.tgt == c).collect();
        if all_mor.is_empty() || all_mor.len() > 10 {
            return out;
        }
        let names: Vec<String> = all_mor.iter().map(|m| m.name.clone()).collect();
        {
            let mut __iter = (1..(1usize << names.len())).into_iter();
            loop {
                match __iter.next() {
                    Some(bits) => {
                        let subset: BTreeSet<String> = (0..names.len())
                            .filter(|i| (bits >> i) & 1 == 1)
                            .map(|i| names[i].clone())
                            .collect();
                        let s = Sieve::from_morphisms(self.cat, c.clone(), subset);
                        if !out.iter().any(|x| x.morphisms == s.morphisms) {
                            out.push(s);
                        }
                    }
                    None => break,
                }
            }
        }
        out
    }

    pub fn top_sieve(&self, c: &Obj) -> Sieve {
        Sieve::maximal(self.cat, c)
    }

    pub fn bot_sieve(&self, c: &Obj) -> Sieve {
        Sieve::empty(c.clone())
    }
}

#[derive(Clone)]
pub struct SieveAlgebra<'a> {
    pub cat: &'a FiniteCategory,
    pub object: Obj,
    pub sieve: Sieve,
}

impl<'a> SieveAlgebra<'a> {
    pub fn new(cat: &'a FiniteCategory, object: Obj, sieve: Sieve) -> Self {
        debug_assert_eq!(sieve.target, object);
        SieveAlgebra { cat, object, sieve }
    }

    pub fn implies_sieve(s: &Sieve, t: &Sieve, cat: &FiniteCategory) -> Sieve {
        if s.target != t.target {
            return Sieve::empty(s.target.clone());
        }
        let c = &s.target;
        let mut u = BTreeSet::new();
        {
            let mut __iter = (&cat.morphisms).into_iter();
            loop {
                match __iter.next() {
                    Some(m) => {
                        if &m.tgt != c {
                            continue;
                        }
                        let mut in_impl = true;
                        {
                            let mut __iter = (&cat.morphisms).into_iter();
                            loop {
                                match __iter.next() {
                                    Some(g) => {
                                        if g.tgt != m.src {
                                            continue;
                                        }
                                        if let Some(mg) = cat.compose2(g, m) {
                                            if s.morphisms.contains(&mg.name)
                                                && !t.morphisms.contains(&mg.name)
                                            {
                                                in_impl = false;
                                                break;
                                            }
                                        }
                                    }
                                    None => break,
                                }
                            }
                        }
                        if in_impl {
                            u.insert(m.name.clone());
                        }
                    }
                    None => break,
                }
            }
        }
        Sieve::from_morphisms(cat, c.clone(), u)
    }
}

impl<'a> PartialEq for SieveAlgebra<'a> {
    fn eq(&self, other: &Self) -> bool {
        self.sieve == other.sieve
    }
}

impl<'a> Eq for SieveAlgebra<'a> {}

impl<'a> PartialOrd for SieveAlgebra<'a> {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        if self.object != other.object {
            return None;
        }
        if self.sieve.morphisms == other.sieve.morphisms {
            Some(std::cmp::Ordering::Equal)
        } else if self.sieve.morphisms.is_subset(&other.sieve.morphisms) {
            Some(std::cmp::Ordering::Less)
        } else if other.sieve.morphisms.is_subset(&self.sieve.morphisms) {
            Some(std::cmp::Ordering::Greater)
        } else {
            None
        }
    }
}

impl<'a> HeytingAlgebra for SieveAlgebra<'a> {
    fn top() -> Self {
        unreachable!("use SieveAlgebra::new(cat, obj, Sieve::maximal(cat, &obj))")
    }
    fn bot() -> Self {
        unreachable!("use SieveAlgebra::new(cat, obj, Sieve::empty(obj))")
    }
    fn meet(&self, other: &Self) -> Self {
        let sieve = self
            .sieve
            .meet(&other.sieve)
            .unwrap_or_else(|| Sieve::empty(self.object.clone()));
        SieveAlgebra::new(self.cat, self.object.clone(), sieve)
    }
    fn join(&self, other: &Self) -> Self {
        let sieve = self
            .sieve
            .join_with_closure(&other.sieve, self.cat)
            .unwrap_or_else(|| Sieve::empty(self.object.clone()));
        SieveAlgebra::new(self.cat, self.object.clone(), sieve)
    }
    fn implies(&self, other: &Self) -> Self {
        let sieve = SieveAlgebra::implies_sieve(&self.sieve, &other.sieve, self.cat);
        SieveAlgebra::new(self.cat, self.object.clone(), sieve)
    }
}

pub struct NaturalTransformation<F, G>
where
    F: Presheaf,
    G: Presheaf<Element = F::Element>,
{
    pub components: BTreeMap<String, BTreeMap<F::Element, F::Element>>,
    _phantom: std::marker::PhantomData<(F, G)>,
}

impl<F, G> NaturalTransformation<F, G>
where
    F: Presheaf,
    G: Presheaf<Element = F::Element>,
    F::Element: Clone + Eq + std::hash::Hash + Ord,
{
    pub fn new(components: BTreeMap<String, BTreeMap<F::Element, F::Element>>) -> Self {
        Self {
            components,
            _phantom: std::marker::PhantomData,
        }
    }

    pub fn is_natural(
        &self,
        _cat: &FiniteCategory,
        f: &Mor,
        f_presheaf: &F,
        g_presheaf: &G,
    ) -> bool {
        let eta_a = match self.components.get(&f.src.0) {
            Some(map) => map,
            None => return false, // Missing component at source
        };
        let eta_b = match self.components.get(&f.tgt.0) {
            Some(map) => map,
            None => return false, // Missing component at target
        };

        let f_at_b = f_presheaf.ob_map(&f.tgt);
        {
            let mut __iter = (&f_at_b).into_iter();
            loop {
                match __iter.next() {
                    Some(x) => {
                        let f_f_x = match f_presheaf.mor_map(f, x) {
                            Some(y) => y,
                            None => continue, // Restriction undefined, skip this element
                        };
                        let path1 = eta_a.get(&f_f_x).cloned();

                        let eta_b_x = match eta_b.get(x) {
                            Some(y) => y.clone(),
                            None => continue, // Component undefined at x, skip
                        };
                        let path2 = g_presheaf.mor_map(f, &eta_b_x);

                        match (path1, path2) {
                            (Some(p1), Some(p2)) => {
                                if p1 != p2 {
                                    return false;
                                }
                            }
                            (None, None) => {
                            }
                            _ => {
                                return false;
                            }
                        }
                    }
                    None => break,
                }
            }
        }

        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    fn arb_sieve_on_b() -> impl Strategy<Value = Sieve> {
        prop::collection::btree_set(
            prop::sample::select(vec!["id_b".to_string(), "f".to_string()]),
            0..=2,
        )
        .prop_map(|morphisms| Sieve {
            target: Obj("b".into()),
            morphisms,
        })
    }

    proptest! {
        #[test]
        fn prop_closure_idempotent(sieve in arb_sieve_on_b()) {
            let cat = FiniteCategory::arrow2();
            let closed_once = sieve.clone().closure(&cat);
            let closed_twice = closed_once.clone().closure(&cat);
            prop_assert_eq!(closed_once.morphisms, closed_twice.morphisms);
        }

        #[test]
        fn prop_meet_commutative(s in arb_sieve_on_b(), t in arb_sieve_on_b()) {
            let st = s.meet(&t);
            let ts = t.meet(&s);
            prop_assert_eq!(st, ts);
        }

        #[test]
        fn prop_meet_associative(s in arb_sieve_on_b(), t in arb_sieve_on_b(), u in arb_sieve_on_b()) {
            let st = s.meet(&t).unwrap();
            let st_u = st.meet(&u);
            let tu = t.meet(&u).unwrap();
            let s_tu = s.meet(&tu);
            prop_assert_eq!(st_u, s_tu);
        }

        #[test]
        fn prop_meet_idempotent(s in arb_sieve_on_b()) {
            let ss = s.meet(&s);
            prop_assert_eq!(ss, Some(s));
        }

        #[test]
        fn prop_meet_identity_maximal(s in arb_sieve_on_b()) {
            let cat = FiniteCategory::arrow2();
            let b = Obj("b".into());
            let max = Sieve::maximal(&cat, &b);
            let closed_s = s.clone().closure(&cat);
            let result = closed_s.meet(&max).unwrap();
            prop_assert_eq!(result.morphisms, closed_s.morphisms);
        }

        #[test]
        fn prop_meet_absorbing_empty(s in arb_sieve_on_b()) {
            let b = Obj("b".into());
            let empty = Sieve::empty(b);
            let result = s.meet(&empty).unwrap();
            prop_assert!(result.morphisms.is_empty());
        }

        #[test]
        fn prop_join_identity_empty(s in arb_sieve_on_b()) {
            let cat = FiniteCategory::arrow2();
            let b = Obj("b".into());
            let empty = Sieve::empty(b);
            let closed_s = s.clone().closure(&cat);
            let result = closed_s.join_with_closure(&empty, &cat).unwrap();
            prop_assert_eq!(result.morphisms, closed_s.morphisms);
        }

        #[test]
        fn prop_join_commutative(s in arb_sieve_on_b(), t in arb_sieve_on_b()) {
            let cat = FiniteCategory::arrow2();
            let st = s.join_with_closure(&t, &cat);
            let ts = t.join_with_closure(&s, &cat);
            prop_assert_eq!(st, ts);
        }

        #[test]
        fn prop_meet_distributes_over_join(s in arb_sieve_on_b(), t in arb_sieve_on_b(), u in arb_sieve_on_b()) {
            let cat = FiniteCategory::arrow2();
            let s = s.closure(&cat);
            let t = t.closure(&cat);
            let u = u.closure(&cat);
            let t_join_u = t.join_with_closure(&u, &cat).unwrap();
            let left = s.meet(&t_join_u).unwrap();
            let s_meet_t = s.meet(&t).unwrap();
            let s_meet_u = s.meet(&u).unwrap();
            let right = s_meet_t.join_with_closure(&s_meet_u, &cat).unwrap();
            prop_assert_eq!(left.morphisms, right.morphisms);
        }
    }

    proptest! {
        #[test]
        fn prop_heyting_modus_ponens(s in arb_sieve_on_b(), t in arb_sieve_on_b()) {
            let cat = FiniteCategory::arrow2();
            let b = Obj("b".into());
            let s_closed = s.closure(&cat);
            let t_closed = t.closure(&cat);

            let impl_sieve = SieveAlgebra::implies_sieve(&s_closed, &t_closed, &cat);

            let meet_result = s_closed.meet(&impl_sieve).unwrap();

            prop_assert!(meet_result.morphisms.is_subset(&t_closed.morphisms),
                "Modus ponens failed: S ∧ (S ⇒ T) should be ≤ T");
        }

        #[test]
        fn prop_top_implies(s in arb_sieve_on_b()) {
            let cat = FiniteCategory::arrow2();
            let b = Obj("b".into());
            let top = Sieve::maximal(&cat, &b);
            let s_closed = s.closure(&cat);

            let impl_sieve = SieveAlgebra::implies_sieve(&top, &s_closed, &cat);
            prop_assert_eq!(impl_sieve.morphisms, s_closed.morphisms,
                "⊤ ⇒ S should equal S");
        }

        #[test]
        fn prop_implies_top(s in arb_sieve_on_b()) {
            let cat = FiniteCategory::arrow2();
            let b = Obj("b".into());
            let top = Sieve::maximal(&cat, &b);
            let s_closed = s.closure(&cat);

            let impl_sieve = SieveAlgebra::implies_sieve(&s_closed, &top, &cat);
            prop_assert_eq!(impl_sieve.morphisms, top.morphisms,
                "S ⇒ ⊤ should equal ⊤");
        }

        #[test]
        fn prop_bot_implies_anything(s in arb_sieve_on_b()) {
            let cat = FiniteCategory::arrow2();
            let b = Obj("b".into());
            let bot = Sieve::empty(b.clone());
            let top = Sieve::maximal(&cat, &b);
            let s_closed = s.closure(&cat);

            let impl_sieve = SieveAlgebra::implies_sieve(&bot, &s_closed, &cat);
            prop_assert_eq!(impl_sieve.morphisms, top.morphisms,
                "⊥ ⇒ S should equal ⊤ (ex falso)");
        }
    }

    #[test]
    fn sieve_empty_and_maximal() {
        let cat = FiniteCategory::arrow2();
        let a = Obj("a".into());
        let b = Obj("b".into());
        let empty_a = Sieve::empty(a.clone());
        let max_a = Sieve::maximal(&cat, &a);
        assert!(empty_a.morphisms.is_empty());
        assert!(max_a.morphisms.contains("id_a"));
        let max_b = Sieve::maximal(&cat, &b);
        assert!(max_b.morphisms.contains("id_b"));
        assert!(max_b.morphisms.contains("f"));
    }

    #[test]
    fn sieve_meet() {
        let cat = FiniteCategory::arrow2();
        let b = Obj("b".into());
        let max_b = Sieve::maximal(&cat, &b);
        let empty_b = Sieve::empty(b.clone());
        let meet = max_b.meet(&empty_b).unwrap();
        assert!(meet.morphisms.is_empty());
    }

    #[test]
    fn sieve_pullback() {
        let cat = FiniteCategory::arrow2();
        let a = Obj("a".into());
        let b = Obj("b".into());
        let f = cat
            .morphisms
            .iter()
            .find(|m| m.name == "f")
            .unwrap()
            .clone();
        let max_b = Sieve::maximal(&cat, &b);
        let pulled = Sieve::pullback(&cat, &f, &max_b).unwrap();
        assert_eq!(pulled.target, a);
        assert!(pulled.morphisms.contains("id_a"));
    }

    #[test]
    fn subobject_classifier_omega() {
        let cat = FiniteCategory::arrow2();
        let omega = SubobjectClassifier::new(&cat);
        let a = Obj("a".into());
        let sieves = omega.omega_at(&a);
        assert!(sieves.len() >= 2);
        assert!(sieves.iter().any(|s| s.morphisms.is_empty()));
        assert!(sieves.iter().any(|s| s.morphisms.contains("id_a")));
    }

    #[test]
    fn sieve_algebra_heyting() {
        let cat = FiniteCategory::arrow2();
        let b = Obj("b".into());
        let top = SieveAlgebra::new(&cat, b.clone(), Sieve::maximal(&cat, &b));
        let bot = SieveAlgebra::new(&cat, b.clone(), Sieve::empty(b.clone()));
        let meet = top.meet(&bot);
        assert!(meet.sieve.morphisms.is_empty());
        let join = bot.join(&top);
        assert_eq!(join.sieve.morphisms.len(), top.sieve.morphisms.len());
    }

    struct ConstantPresheaf {
        values: BTreeMap<String, BTreeSet<i32>>,
    }

    impl Presheaf for ConstantPresheaf {
        type Element = i32;

        fn ob_map(&self, c: &Obj) -> BTreeSet<Self::Element> {
            self.values.get(&c.0).cloned().unwrap_or_default()
        }

        fn mor_map(&self, _f: &Mor, y: &Self::Element) -> Option<Self::Element> {
            Some(*y)
        }
    }

    #[test]
    fn test_natural_transformation_identity_is_natural() {
        let cat = FiniteCategory::arrow2();
        let f_mor = cat
            .morphisms
            .iter()
            .find(|m| m.name == "f")
            .unwrap()
            .clone();

        let mut values = BTreeMap::new();
        values.insert("a".to_string(), [1, 2].into_iter().collect());
        values.insert("b".to_string(), [1, 2].into_iter().collect());
        let presheaf = ConstantPresheaf { values };

        let mut components = BTreeMap::new();
        let id_map: BTreeMap<i32, i32> = [(1, 1), (2, 2)].into_iter().collect();
        components.insert("a".to_string(), id_map.clone());
        components.insert("b".to_string(), id_map);

        let nat_trans: NaturalTransformation<ConstantPresheaf, ConstantPresheaf> =
            NaturalTransformation::new(components);

        assert!(nat_trans.is_natural(&cat, &f_mor, &presheaf, &presheaf));
    }

    #[test]
    fn test_natural_transformation_non_natural_detected() {
        let cat = FiniteCategory::arrow2();
        let f_mor = cat
            .morphisms
            .iter()
            .find(|m| m.name == "f")
            .unwrap()
            .clone();

        let mut values = BTreeMap::new();
        values.insert("a".to_string(), [1, 2].into_iter().collect());
        values.insert("b".to_string(), [1, 2].into_iter().collect());
        let presheaf = ConstantPresheaf { values };

        let mut components = BTreeMap::new();
        let id_map: BTreeMap<i32, i32> = [(1, 1), (2, 2)].into_iter().collect();
        let swap_map: BTreeMap<i32, i32> = [(1, 2), (2, 1)].into_iter().collect();
        components.insert("a".to_string(), id_map);
        components.insert("b".to_string(), swap_map);

        let nat_trans: NaturalTransformation<ConstantPresheaf, ConstantPresheaf> =
            NaturalTransformation::new(components);

        assert!(!nat_trans.is_natural(&cat, &f_mor, &presheaf, &presheaf));
    }

    #[test]
    fn test_natural_transformation_swap_both_is_natural() {
        let cat = FiniteCategory::arrow2();
        let f_mor = cat
            .morphisms
            .iter()
            .find(|m| m.name == "f")
            .unwrap()
            .clone();

        let mut values = BTreeMap::new();
        values.insert("a".to_string(), [1, 2].into_iter().collect());
        values.insert("b".to_string(), [1, 2].into_iter().collect());
        let presheaf = ConstantPresheaf { values };

        let mut components = BTreeMap::new();
        let swap_map: BTreeMap<i32, i32> = [(1, 2), (2, 1)].into_iter().collect();
        components.insert("a".to_string(), swap_map.clone());
        components.insert("b".to_string(), swap_map);

        let nat_trans: NaturalTransformation<ConstantPresheaf, ConstantPresheaf> =
            NaturalTransformation::new(components);

        assert!(nat_trans.is_natural(&cat, &f_mor, &presheaf, &presheaf));
    }
}
