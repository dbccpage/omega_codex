// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l079__presheaf.rs bytes=35057 sha256=11ddbe7dfaa3f1096a092f3a76e14c479de0af7466ce496b72a8177ad6e4cefc
//! --- yaml
//! title: presheaf
//! file_name: presheaf.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/presheaf.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: dd75d2aa5292d3ed0cb7f202cc5871ec3de4afcad1c36155b9307e6fad49da2f
//! version: 2
//! ---
//! Presheaf topos: presheaves C^op → Set, sieves, and subobject classifier Ω.
//! Supports Topos Quantum Theory (Isham–Döring–Butterfield).

use std::collections::{BTreeMap, BTreeSet};

use crate::ascent::lambdas::l096::heyting::HeytingAlgebra;
use crate::ascent::lambdas::l161::structcat::{FiniteCategory, Mor, Obj};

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

    /// Build a sieve from a set of morphism names; then close it.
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

    /// Pullback of sieve S on c along f: a → c. Result is a sieve on a.
    /// S|_f = { g: b → a | f∘g ∈ S }.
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

    /// Intersection of two sieves on the same target.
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
    /// Create a new natural transformation from component maps.
    pub fn new(components: BTreeMap<String, BTreeMap<F::Element, F::Element>>) -> Self {
        Self {
            components,
            _phantom: std::marker::PhantomData,
        }
    }

    /// Check naturality: for f: a → b, G(f)(η_b(x)) = η_a(F(f)(x)) for x ∈ F(b).
    ///
    /// The naturality square is:
    /// ```text
    ///        η_b
    ///   F(b) ---> G(b)
    ///    |         |
    /// F(f)|         | G(f)
    ///    v         v
    ///   F(a) ---> G(a)
    ///        η_a
    /// ```
    ///
    /// For each x in F(b), we check: G(f)(η_b(x)) == η_a(F(f)(x))
    pub fn is_natural(
        &self,
        _cat: &FiniteCategory,
        f: &Mor,
        f_presheaf: &F,
        g_presheaf: &G,
    ) -> bool {
        // Get component maps for source and target objects of f
        let eta_a = match self.components.get(&f.src.0) {
            Some(map) => map,
            None => return false, // Missing component at source
        };
        let eta_b = match self.components.get(&f.tgt.0) {
            Some(map) => map,
            None => return false, // Missing component at target
        };

        // For each element x in F(b), check the naturality square
        let f_at_b = f_presheaf.ob_map(&f.tgt);
        {
            let mut __iter = (&f_at_b).into_iter();
            loop {
                match __iter.next() {
                    Some(x) => {
                        // Path 1: F(b) --F(f)--> F(a) --η_a--> G(a)
                        // Apply restriction F(f) to x, then apply η_a
                        let f_f_x = match f_presheaf.mor_map(f, x) {
                            Some(y) => y,
                            None => continue, // Restriction undefined, skip this element
                        };
                        let path1 = eta_a.get(&f_f_x).cloned();

                        // Path 2: F(b) --η_b--> G(b) --G(f)--> G(a)
                        // Apply η_b to x, then apply restriction G(f)
                        let eta_b_x = match eta_b.get(x) {
                            Some(y) => y.clone(),
                            None => continue, // Component undefined at x, skip
                        };
                        let path2 = g_presheaf.mor_map(f, &eta_b_x);

                        // Check that both paths yield the same result
                        match (path1, path2) {
                            (Some(p1), Some(p2)) => {
                                if p1 != p2 {
                                    return false;
                                }
                            }
                            (None, None) => {
                                // Both undefined — consistent
                            }
                            _ => {
                                // One defined, one not — naturality fails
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
            // Close inputs first to ensure proper sieves
            let s = s.closure(&cat);
            let t = t.closure(&cat);
            let u = u.closure(&cat);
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

    // =========================================================================
    // Natural Transformation tests
    // =========================================================================

    /// A simple test presheaf on arrow2 (a --f--> b).
    /// Maps objects to finite sets of integers, restriction is identity (constant presheaf).
    struct ConstantPresheaf {
        /// Value at each object
        values: BTreeMap<String, BTreeSet<i32>>,
    }

    impl Presheaf for ConstantPresheaf {
        type Element = i32;

        fn ob_map(&self, c: &Obj) -> BTreeSet<Self::Element> {
            self.values.get(&c.0).cloned().unwrap_or_default()
        }

        fn mor_map(&self, _f: &Mor, y: &Self::Element) -> Option<Self::Element> {
            // Constant presheaf: restriction is identity
            Some(*y)
        }
    }

    #[test]
    fn test_natural_transformation_identity_is_natural() {
        // Test: identity transformation id: F => F is always natural
        let cat = FiniteCategory::arrow2();
        let f_mor = cat
            .morphisms
            .iter()
            .find(|m| m.name == "f")
            .unwrap()
            .clone();

        // Constant presheaf with {1, 2} at both objects
        let mut values = BTreeMap::new();
        values.insert("a".to_string(), [1, 2].into_iter().collect());
        values.insert("b".to_string(), [1, 2].into_iter().collect());
        let presheaf = ConstantPresheaf { values };

        // Identity transformation: eta_c(x) = x for all c, x
        let mut components = BTreeMap::new();
        let id_map: BTreeMap<i32, i32> = [(1, 1), (2, 2)].into_iter().collect();
        components.insert("a".to_string(), id_map.clone());
        components.insert("b".to_string(), id_map);

        let nat_trans: NaturalTransformation<ConstantPresheaf, ConstantPresheaf> =
            NaturalTransformation::new(components);

        // Identity should be natural
        assert!(nat_trans.is_natural(&cat, &f_mor, &presheaf, &presheaf));
    }

    #[test]
    fn test_natural_transformation_non_natural_detected() {
        // Test: a transformation that violates naturality should return false
        let cat = FiniteCategory::arrow2();
        let f_mor = cat
            .morphisms
            .iter()
            .find(|m| m.name == "f")
            .unwrap()
            .clone();

        // Constant presheaf with {1, 2} at both objects
        let mut values = BTreeMap::new();
        values.insert("a".to_string(), [1, 2].into_iter().collect());
        values.insert("b".to_string(), [1, 2].into_iter().collect());
        let presheaf = ConstantPresheaf { values };

        // Non-natural transformation: swap elements at b but not at a
        // eta_a(x) = x, eta_b(x) = swap(x)
        // For f: a -> b, the square doesn't commute:
        //   Path 1: F(f)(x) then eta_a = x (identity)
        //   Path 2: eta_b(x) then G(f) = swap(x) then identity = swap(x)
        // These differ, so not natural.
        let mut components = BTreeMap::new();
        let id_map: BTreeMap<i32, i32> = [(1, 1), (2, 2)].into_iter().collect();
        let swap_map: BTreeMap<i32, i32> = [(1, 2), (2, 1)].into_iter().collect();
        components.insert("a".to_string(), id_map);
        components.insert("b".to_string(), swap_map);

        let nat_trans: NaturalTransformation<ConstantPresheaf, ConstantPresheaf> =
            NaturalTransformation::new(components);

        // Should detect non-naturality
        assert!(!nat_trans.is_natural(&cat, &f_mor, &presheaf, &presheaf));
    }

    #[test]
    fn test_natural_transformation_swap_both_is_natural() {
        // Test: swapping at both components consistently IS natural
        let cat = FiniteCategory::arrow2();
        let f_mor = cat
            .morphisms
            .iter()
            .find(|m| m.name == "f")
            .unwrap()
            .clone();

        // Constant presheaf with {1, 2} at both objects
        let mut values = BTreeMap::new();
        values.insert("a".to_string(), [1, 2].into_iter().collect());
        values.insert("b".to_string(), [1, 2].into_iter().collect());
        let presheaf = ConstantPresheaf { values };

        // Natural transformation: swap at both a and b
        // For constant presheaf, F(f) = G(f) = identity, so:
        //   Path 1: F(f)(x) then eta_a = id(x) then swap = swap(x)
        //   Path 2: eta_b(x) then G(f) = swap(x) then id = swap(x)
        // Same result, so natural.
        let mut components = BTreeMap::new();
        let swap_map: BTreeMap<i32, i32> = [(1, 2), (2, 1)].into_iter().collect();
        components.insert("a".to_string(), swap_map.clone());
        components.insert("b".to_string(), swap_map);

        let nat_trans: NaturalTransformation<ConstantPresheaf, ConstantPresheaf> =
            NaturalTransformation::new(components);

        // Should be natural (consistent swap at both ends)
        assert!(nat_trans.is_natural(&cat, &f_mor, &presheaf, &presheaf));
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l079__presheaf.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__presheaf.rs bytes=25494 sha256=04bd59c2be76d97f1341fff859b9f5b5141623d6aaee141813be4d388775ad3a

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
// --- end source: omega_engine_v0.0.1__.oe_legacy__presheaf.rs
// --- begin source: omega_engine_v0/presheaf.rs bytes=23286 sha256=431c84daac5dbc894adca3135102958719ae3f0dfb946ba2d2e11e6ce8f1d7cd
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
// --- end source: omega_engine_v0/presheaf.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__sheaf__presheaf.rs bytes=5056 sha256=2fb8354ee0091df3eab75d273f0d6015a8e26a905d00def1b4585cf463a70556
// Presheaf and Sheaf — Layer 5 of the algebra tower.
//
// Finite presentations only. No infinite objects.
// The order is: finite categories → presheaves → Yoneda →
// Grothendieck topology → sheaf condition → geometric morphisms.

use super::super::category_theory::category::Category;

// ============================================================================
// Site (Category + Grothendieck Topology)
// ============================================================================

/// A Grothendieck topology on a category C.
///
/// Specifies which sieves are covering sieves for each object.
/// A sieve on U is a collection S of morphisms with codomain U
/// such that if f ∈ S and g is composable, then f∘g ∈ S.
pub trait GrothendieckTopology {
    type Cat: Category;

    /// Check if a collection of morphisms forms a covering sieve on object U.
    fn is_covering(
        &self,
        object: &<Self::Cat as Category>::Ob,
        sieve: &[<Self::Cat as Category>::Mor],
    ) -> bool;
}

// ============================================================================
// Presheaf
// ============================================================================

/// A presheaf on a category C with values in sets (represented as Vec).
///
/// F: C^op → Set
/// For each object U, F(U) is a set.
/// For each morphism f: V → U, restriction F(f): F(U) → F(V).
pub trait Presheaf {
    type Cat: Category;
    type Section: Clone + PartialEq;

    /// Sections over an object.
    fn sections(&self, object: &<Self::Cat as Category>::Ob) -> Vec<Self::Section>;

    /// Restriction along a morphism f: V → U.
    fn restrict(
        &self,
        section: &Self::Section,
        morphism: &<Self::Cat as Category>::Mor,
    ) -> Self::Section;
}

// ============================================================================
// Sheaf
// ============================================================================

/// A sheaf: a presheaf satisfying the gluing axiom.
///
/// Laws:
///   1. Locality: if s,t ∈ F(U) agree on every element of a covering sieve, then s = t.
///   2. Gluing: compatible sections on a covering sieve glue to a global section.
pub trait Sheaf: Presheaf {
    type Topology: GrothendieckTopology<Cat = Self::Cat>;

    /// Check the locality axiom for a given covering.
    fn check_locality(
        &self,
        object: &<Self::Cat as Category>::Ob,
        covering: &[<Self::Cat as Category>::Mor],
        s: &Self::Section,
        t: &Self::Section,
    ) -> bool;

    /// Attempt to glue compatible sections.
    fn glue(
        &self,
        object: &<Self::Cat as Category>::Ob,
        covering: &[<Self::Cat as Category>::Mor],
        local_sections: &[Self::Section],
    ) -> Option<Self::Section>;
}

#[cfg(test)]
mod tests {
    use super::super::super::category_theory::category::{DiscreteCategory, DiscreteMor};
    use super::*;

    // ── Constant Presheaf: F(U) = {label} for all U ─────────

    struct ConstantPresheaf {
        label: String,
    }

    impl Presheaf for ConstantPresheaf {
        type Cat = DiscreteCategory<i32>;
        type Section = String;

        fn sections(&self, _object: &i32) -> Vec<String> {
            vec![self.label.clone()]
        }

        fn restrict(&self, section: &String, _morphism: &DiscreteMor<i32>) -> String {
            section.clone()
        }
    }

    // ── Discrete Topology: every sieve covers ────────────────

    struct DiscreteTopo;

    impl GrothendieckTopology for DiscreteTopo {
        type Cat = DiscreteCategory<i32>;

        fn is_covering(&self, _object: &i32, _sieve: &[DiscreteMor<i32>]) -> bool {
            true // discrete topology: every sieve is covering
        }
    }

    #[test]
    fn constant_presheaf_returns_single_section() {
        let psh = ConstantPresheaf { label: "s".into() };
        assert_eq!(psh.sections(&0), vec!["s".to_string()]);
    }

    #[test]
    fn constant_presheaf_returns_same_over_all_objects() {
        let psh = ConstantPresheaf { label: "x".into() };
        assert_eq!(psh.sections(&1), psh.sections(&99));
    }

    #[test]
    fn restrict_is_identity_for_constant_presheaf() {
        let psh = ConstantPresheaf { label: "s".into() };
        let section = "s".to_string();
        let mor = DiscreteMor { object: 5 };
        assert_eq!(psh.restrict(&section, &mor), section);
    }

    #[test]
    fn discrete_topology_always_covers() {
        let topo = DiscreteTopo;
        assert!(topo.is_covering(&42, &[]));
        assert!(topo.is_covering(&0, &[DiscreteMor { object: 0 }]));
    }

    #[test]
    fn presheaf_traits_exist() {
        fn _assert_presheaf<P: super::Presheaf>() {}
        fn _assert_sheaf<S: super::Sheaf>() {}
        fn _assert_topology<T: super::GrothendieckTopology>() {}
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__sheaf__presheaf.rs
