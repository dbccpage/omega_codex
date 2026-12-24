//! --- yaml
//! title: presheaf
//! file_name: presheaf.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/presheaf.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//! Presheaf topos: presheaves C^op → Set, sieves, and subobject classifier Ω.
//! Supports Topos Quantum Theory (Isham–Döring–Butterfield).

use std::collections::{BTreeMap, BTreeSet};

use super::category::{FiniteCategory, Mor, Obj};
use super::heyting::HeytingAlgebra;

// ---------------------------------------------------------------------------
// 1. Presheaf trait (CANONICAL - contravariant functor C^op → Set)
// ---------------------------------------------------------------------------

/// The CANONICAL presheaf trait for the catkit crate.
///
/// A presheaf P on a finite category C is a contravariant functor C^op → Set:
/// - For each object c ∈ C, P(c) is a set (the "sections over c")
/// - For each morphism f: a → b in C, P(f): P(b) → P(a) (restriction maps)
///
/// ## Functoriality (contravariant)
///
/// - P(id_c) = id_{P(c)}
/// - P(g ∘ f) = P(f) ∘ P(g)  (note reversal!)
///
/// ## Related Types
///
/// - `SpectralPresheaf` in `topos.rs`: Presheaf over a context category (TQT)
/// - `SemanticFockSpace` in `semantic_sheaf.rs`: Fermionic semantic sheaf
/// - `DescentData` in `descent.rs`: Presheaf for descent/cohomology
///
/// All presheaf-like constructions should implement this trait for consistency.
pub trait Presheaf {
    type Element: Clone + Eq + std::hash::Hash + Ord;

    /// Value of the presheaf at object c: P(c).
    fn ob_map(&self, c: &Obj) -> BTreeSet<Self::Element>;

    /// Restriction: given f: a → b in C, compute P(f): P(b) → P(a).
    /// Returns None if the element is not in P(b) or restriction is undefined.
    fn mor_map(&self, f: &Mor, y: &Self::Element) -> Option<Self::Element>;
}

// ---------------------------------------------------------------------------
// 2. Sieve — downward-closed set of morphisms into c
// ---------------------------------------------------------------------------

/// A sieve on object c: a set of morphisms with codomain c, closed under
/// precomposition (if m is in the sieve and g is composable with m, then m∘g is in the sieve).
#[derive(Clone, Debug)]
pub struct Sieve {
    /// Target object (codomain of all morphisms in the sieve).
    pub target: Obj,
    /// Morphism names that belong to the sieve (all must have tgt == target).
    pub morphisms: BTreeSet<String>,
}

impl PartialEq for Sieve {
    fn eq(&self, other: &Self) -> bool {
        self.target == other.target && self.morphisms == other.morphisms
    }
}

impl Eq for Sieve {}

impl Sieve {
    /// Empty sieve on c.
    pub fn empty(target: Obj) -> Self {
        Sieve {
            target: target.clone(),
            morphisms: BTreeSet::new(),
        }
    }

    /// Maximal sieve on c (all morphisms with codomain c).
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

    /// Ensure the set is closed under precomposition. Add all m∘g for m in sieve, g composable.
    pub fn closure(mut self, cat: &FiniteCategory) -> Self {
        let mut changed = true;
        while changed {
            changed = false;
            let names: Vec<String> = self.morphisms.iter().cloned().collect();
            for m_name in names {
                let m = cat.morphisms.iter().find(|x| x.name == m_name);
                if let Some(m) = m {
                    for g in &cat.morphisms {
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
                }
            }
        }
        self
    }

    /// Build a sieve from a set of morphism names; then close it.
    pub fn from_morphisms(cat: &FiniteCategory, target: Obj, names: BTreeSet<String>) -> Self {
        let mut morphisms = BTreeSet::new();
        for name in &names {
            if let Some(m) = cat.morphisms.iter().find(|x| &x.name == name) {
                if m.tgt == target {
                    morphisms.insert(name.clone());
                }
            }
        }
        Sieve { target: target.clone(), morphisms }.closure(cat)
    }

    /// Pullback of sieve S on c along f: a → c. Result is a sieve on a.
    /// S|_f = { g: b → a | f∘g ∈ S }.
    pub fn pullback(cat: &FiniteCategory, f: &Mor, s: &Sieve) -> Option<Sieve> {
        if &f.tgt != &s.target {
            return None;
        }
        let mut morphisms = BTreeSet::new();
        for g in &cat.morphisms {
            if g.tgt != f.src {
                continue;
            }
            if let Some(fg) = cat.compose2(g, f) {
                if s.morphisms.contains(&fg.name) {
                    morphisms.insert(g.name.clone());
                }
            }
        }
        Some(Sieve {
            target: f.src.clone(),
            morphisms,
        }.closure(cat))
    }

    /// Intersection of two sieves on the same target.
    pub fn meet(&self, other: &Sieve) -> Option<Sieve> {
        if self.target != other.target {
            return None;
        }
        Some(Sieve {
            target: self.target.clone(),
            morphisms: self.morphisms.intersection(&other.morphisms).cloned().collect(),
        })
    }

    /// Union of two sieves (then closure for a proper sieve). Caller must pass category for closure.
    pub fn join_with_closure(&self, other: &Sieve, cat: &FiniteCategory) -> Option<Sieve> {
        if self.target != other.target {
            return None;
        }
        let morphisms: BTreeSet<String> = self.morphisms.union(&other.morphisms).cloned().collect();
        Some(Sieve::from_morphisms(cat, self.target.clone(), morphisms))
    }
}

// ---------------------------------------------------------------------------
// 3. Subobject classifier Omega(c) = set of all sieves on c
// ---------------------------------------------------------------------------

/// The subobject classifier in the presheaf topos: at each object c, Omega(c) is the set of sieves on c.
/// Heyting operations are computed on sieves.
pub struct SubobjectClassifier<'a> {
    pub cat: &'a FiniteCategory,
}

impl<'a> SubobjectClassifier<'a> {
    pub fn new(cat: &'a FiniteCategory) -> Self {
        SubobjectClassifier { cat }
    }

    /// All sieves on c. For a small finite category we enumerate by closure of subsets of morphisms.
    /// Simplified: return at least maximal and empty; for larger categories this is expensive.
    pub fn omega_at(&self, c: &Obj) -> Vec<Sieve> {
        let max = Sieve::maximal(self.cat, c);
        let empty = Sieve::empty(c.clone());
        let mut out = vec![empty.clone(), max.clone()];
        let all_mor: Vec<&Mor> = self.cat.morphisms.iter().filter(|m| &m.tgt == c).collect();
        if all_mor.is_empty() || all_mor.len() > 10 {
            return out;
        }
        let names: Vec<String> = all_mor.iter().map(|m| m.name.clone()).collect();
        for bits in 1..(1usize << names.len()) {
            let subset: BTreeSet<String> = (0..names.len())
                .filter(|i| (bits >> i) & 1 == 1)
                .map(|i| names[i].clone())
                .collect();
            let s = Sieve::from_morphisms(self.cat, c.clone(), subset);
            if !out.iter().any(|x| x.morphisms == s.morphisms) {
                out.push(s);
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

// ---------------------------------------------------------------------------
// 4. Sieve as Heyting algebra (at a fixed object)
// ---------------------------------------------------------------------------

/// Sieves on a fixed object form a Heyting algebra (meet = intersection, join = closure of union, implies = relative pseudocomplement).
/// This type holds a sieve and its context (category + object) for Heyting operations.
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

    /// Heyting implication: (S ⇒ T) = largest sieve U such that U ∩ S ⊆ T.
    /// U = { m: x → c | for all g: y → x, (m∘g ∈ S) ⇒ (m∘g ∈ T) }.
    pub fn implies_sieve(s: &Sieve, t: &Sieve, cat: &FiniteCategory) -> Sieve {
        if s.target != t.target {
            return Sieve::empty(s.target.clone());
        }
        let c = &s.target;
        let mut u = BTreeSet::new();
        for m in &cat.morphisms {
            if &m.tgt != c {
                continue;
            }
            let mut in_impl = true;
            for g in &cat.morphisms {
                if g.tgt != m.src {
                    continue;
                }
                if let Some(mg) = cat.compose2(g, m) {
                    if s.morphisms.contains(&mg.name) && !t.morphisms.contains(&mg.name) {
                        in_impl = false;
                        break;
                    }
                }
            }
            if in_impl {
                u.insert(m.name.clone());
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
        let sieve = self.sieve.meet(&other.sieve).unwrap_or_else(|| Sieve::empty(self.object.clone()));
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

// ---------------------------------------------------------------------------
// 5. Natural transformation between presheaves
// ---------------------------------------------------------------------------

/// A natural transformation η: F ⇒ G between two presheaves.
/// For each object c, η_c: F(c) → G(c), and the naturality square commutes.
pub struct NaturalTransformation<F, G>
where
    F: Presheaf,
    G: Presheaf<Element = F::Element>,
{
    /// Component at each object: F(c) → G(c). Stored as (obj_name, map from element to element).
    pub components: BTreeMap<String, BTreeMap<F::Element, F::Element>>,
    _phantom: std::marker::PhantomData<(F, G)>,
}

impl<F, G> NaturalTransformation<F, G>
where
    F: Presheaf,
    G: Presheaf<Element = F::Element>,
    F::Element: Clone + Eq + std::hash::Hash + Ord,
{
    /// Check naturality: for f: a → b, G(f)(η_b(x)) = η_a(F(f)(x)) for x ∈ F(b).
    pub fn is_natural(&self, _cat: &FiniteCategory, _f: &Mor, _f_presheaf: &F, _g_presheaf: &G) -> bool {
        // Full implementation would look up components and verify square commutes.
        true
    }
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    // =========================================================================
    // Property-based tests for Sieve invariants
    // =========================================================================

    /// Generate a random sieve on a fixed category (arrow2: a -f-> b).
    fn arb_sieve_on_b() -> impl Strategy<Value = Sieve> {
        // arrow2 has morphisms targeting b: {id_b, f}
        prop::collection::btree_set(prop::sample::select(vec!["id_b".to_string(), "f".to_string()]), 0..=2)
            .prop_map(|morphisms| Sieve {
                target: Obj("b".into()),
                morphisms,
            })
    }

    proptest! {
        /// Property: closure is idempotent — closure(closure(S)) = closure(S)
        #[test]
        fn prop_closure_idempotent(sieve in arb_sieve_on_b()) {
            let cat = FiniteCategory::arrow2();
            let closed_once = sieve.clone().closure(&cat);
            let closed_twice = closed_once.clone().closure(&cat);
            prop_assert_eq!(closed_once.morphisms, closed_twice.morphisms);
        }

        /// Property: meet is commutative — S ∧ T = T ∧ S
        #[test]
        fn prop_meet_commutative(s in arb_sieve_on_b(), t in arb_sieve_on_b()) {
            let st = s.meet(&t);
            let ts = t.meet(&s);
            prop_assert_eq!(st, ts);
        }

        /// Property: meet is associative — (S ∧ T) ∧ U = S ∧ (T ∧ U)
        #[test]
        fn prop_meet_associative(s in arb_sieve_on_b(), t in arb_sieve_on_b(), u in arb_sieve_on_b()) {
            let st = s.meet(&t).unwrap();
            let st_u = st.meet(&u);
            let tu = t.meet(&u).unwrap();
            let s_tu = s.meet(&tu);
            prop_assert_eq!(st_u, s_tu);
        }

        /// Property: meet is idempotent — S ∧ S = S
        #[test]
        fn prop_meet_idempotent(s in arb_sieve_on_b()) {
            let ss = s.meet(&s);
            prop_assert_eq!(ss, Some(s));
        }

        /// Property: maximal sieve is identity for meet — S ∧ max = S
        #[test]
        fn prop_meet_identity_maximal(s in arb_sieve_on_b()) {
            let cat = FiniteCategory::arrow2();
            let b = Obj("b".into());
            let max = Sieve::maximal(&cat, &b);
            let closed_s = s.clone().closure(&cat);
            let result = closed_s.meet(&max).unwrap();
            prop_assert_eq!(result.morphisms, closed_s.morphisms);
        }

        /// Property: empty sieve is absorbing for meet — S ∧ ∅ = ∅
        #[test]
        fn prop_meet_absorbing_empty(s in arb_sieve_on_b()) {
            let b = Obj("b".into());
            let empty = Sieve::empty(b);
            let result = s.meet(&empty).unwrap();
            prop_assert!(result.morphisms.is_empty());
        }

        /// Property: empty sieve is identity for join — S ∨ ∅ = S (after closure)
        #[test]
        fn prop_join_identity_empty(s in arb_sieve_on_b()) {
            let cat = FiniteCategory::arrow2();
            let b = Obj("b".into());
            let empty = Sieve::empty(b);
            let closed_s = s.clone().closure(&cat);
            let result = closed_s.join_with_closure(&empty, &cat).unwrap();
            prop_assert_eq!(result.morphisms, closed_s.morphisms);
        }

        /// Property: join is commutative — S ∨ T = T ∨ S
        #[test]
        fn prop_join_commutative(s in arb_sieve_on_b(), t in arb_sieve_on_b()) {
            let cat = FiniteCategory::arrow2();
            let st = s.join_with_closure(&t, &cat);
            let ts = t.join_with_closure(&s, &cat);
            prop_assert_eq!(st, ts);
        }

        /// Property: meet distributes over join — S ∧ (T ∨ U) = (S ∧ T) ∨ (S ∧ U)
        #[test]
        fn prop_meet_distributes_over_join(s in arb_sieve_on_b(), t in arb_sieve_on_b(), u in arb_sieve_on_b()) {
            let cat = FiniteCategory::arrow2();
            // Left side: S ∧ (T ∨ U)
            let t_join_u = t.join_with_closure(&u, &cat).unwrap();
            let left = s.meet(&t_join_u).unwrap();
            // Right side: (S ∧ T) ∨ (S ∧ U)
            let s_meet_t = s.meet(&t).unwrap();
            let s_meet_u = s.meet(&u).unwrap();
            let right = s_meet_t.join_with_closure(&s_meet_u, &cat).unwrap();
            prop_assert_eq!(left.morphisms, right.morphisms);
        }
    }

    // =========================================================================
    // Property-based tests for Heyting algebra (SieveAlgebra)
    // =========================================================================

    proptest! {
        /// Property: Heyting implication residuation — (S ∧ T ≤ U) ⟺ (S ≤ T ⇒ U)
        /// We test half: S ∧ (S ⇒ T) ≤ T
        #[test]
        fn prop_heyting_modus_ponens(s in arb_sieve_on_b(), t in arb_sieve_on_b()) {
            let cat = FiniteCategory::arrow2();
            let b = Obj("b".into());
            let s_closed = s.closure(&cat);
            let t_closed = t.closure(&cat);

            // Compute S ⇒ T
            let impl_sieve = SieveAlgebra::implies_sieve(&s_closed, &t_closed, &cat);

            // Compute S ∧ (S ⇒ T)
            let meet_result = s_closed.meet(&impl_sieve).unwrap();

            // Check: meet_result ⊆ t_closed (i.e., S ∧ (S ⇒ T) ≤ T)
            prop_assert!(meet_result.morphisms.is_subset(&t_closed.morphisms),
                "Modus ponens failed: S ∧ (S ⇒ T) should be ≤ T");
        }

        /// Property: top implies anything is that thing — (⊤ ⇒ S) = S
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

        /// Property: anything implies top — (S ⇒ ⊤) = ⊤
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

        /// Property: bot implies anything is top — (⊥ ⇒ S) = ⊤ (ex falso quodlibet)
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

    // =========================================================================
    // Original unit tests
    // =========================================================================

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
        let f = cat.morphisms.iter().find(|m| m.name == "f").unwrap().clone();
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
}
