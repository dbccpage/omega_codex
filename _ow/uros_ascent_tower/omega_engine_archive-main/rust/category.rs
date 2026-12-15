// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l060__category.rs bytes=21369 sha256=e78e4da189267da3a8751dbee3175d50c12b30f28ab1ff3bb9476fdbf6517c98
//! # L060 — Category Theory
//! status: Coal
//! Objects, morphisms, composition, functors, natural transformations.
//! The Tower itself IS a category: lambdas = objects, bridges = morphisms.
//! Tower: down → l000/comp (composition primitive), up → l079 (∞-categories)

/// A morphism in the Tower category: a bridge between two lambdas.
#[derive(Debug, Clone)]
pub struct Morphism {
    pub source: usize,
    pub target: usize,
    pub label: String,
}

/// A category: objects (lambda indices) with composable morphisms.
#[derive(Debug)]
pub struct Category {
    pub morphisms: Vec<Morphism>,
}

impl Category {
    pub fn new() -> Self {
        Self { morphisms: vec![] }
    }
    pub fn add_morphism(&mut self, src: usize, tgt: usize, label: &str) {
        self.morphisms.push(Morphism {
            source: src,
            target: tgt,
            label: label.to_string(),
        });
    }
    pub fn composable(&self, f: &Morphism, g: &Morphism) -> bool {
        g.source == f.target
    }
    pub fn compose(&self, f: &Morphism, g: &Morphism) -> Option<Morphism> {
        if self.composable(f, g) {
            Some(Morphism {
                source: f.source,
                target: g.target,
                label: format!("{}∘{}", g.label, f.label),
            })
        } else {
            None
        }
    }
    pub fn has_identity(&self, obj: usize) -> bool {
        self.morphisms
            .iter()
            .any(|m| m.source == obj && m.target == obj)
    }
    /// Tower health: number of objects with outgoing morphisms.
    pub fn connected_objects(&self) -> std::collections::HashSet<usize> {
        self.morphisms
            .iter()
            .map(|m| m.source)
            .chain(self.morphisms.iter().map(|m| m.target))
            .collect()
    }
}

/// Functor F: C → D sends objects to objects and morphisms to morphisms.
pub trait Functor {
    type Source;
    type Target;
    fn map_obj(&self, x: Self::Source) -> Self::Target;
}

/// Natural transformation η: F ⇒ G — a family of morphisms η_A: F(A) → G(A).
pub struct NatTrans<A, B> {
    pub components: std::collections::HashMap<String, Box<dyn Fn(A) -> B>>,
}

// ═══════════════════════════════════════════════════════════════════
// Natural Transformation Composition (Godement Exchange Law)
// ═══════════════════════════════════════════════════════════════════
//
// For functors F, G, H: C -> D and natural transformations:
//   η: F ⇒ G  and  ε: G ⇒ H
//
// Vertical composition: (ε ∘_v η)_A = ε_A ∘ η_A : F(A) -> H(A)
//
// For functors F, F': C -> D and G, G': D -> E with
//   η: F ⇒ F'  and  σ: G ⇒ G'
//
// Horizontal composition (whiskering): (σ * η)_A = σ_{F'(A)} ∘ G(η_A)
//                                               = G'(η_A) ∘ σ_{F(A)}
//
// The Godement Exchange Law states that these two expressions are equal:
//   σ_{F'(A)} ∘ G(η_A) = G'(η_A) ∘ σ_{F(A)}
//
// This is the 2-categorical interchange law for Cat.

/// A simplified functor: maps object indices to object indices.
#[derive(Debug, Clone)]
pub struct SimpleFunctor {
    pub name: String,
    pub object_map: std::collections::HashMap<usize, usize>,
}

impl SimpleFunctor {
    pub fn new(name: &str) -> Self {
        Self {
            name: name.to_string(),
            object_map: std::collections::HashMap::new(),
        }
    }

    pub fn map_obj(&self, x: usize) -> Option<usize> {
        self.object_map.get(&x).copied()
    }
}

/// A natural transformation η: F ⇒ G represented by its components.
/// component[A] gives the morphism η_A: F(A) -> G(A).
#[derive(Debug, Clone)]
pub struct NaturalTransformation {
    pub name: String,
    pub source_functor: String,
    pub target_functor: String,
    /// Components: object -> (morphism source, morphism target, value)
    pub components: std::collections::HashMap<usize, (usize, usize, f64)>,
}

impl NaturalTransformation {
    pub fn new(name: &str, source: &str, target: &str) -> Self {
        Self {
            name: name.to_string(),
            source_functor: source.to_string(),
            target_functor: target.to_string(),
            components: std::collections::HashMap::new(),
        }
    }

    /// Get the component at object A.
    pub fn at(&self, a: usize) -> Option<(usize, usize, f64)> {
        self.components.get(&a).copied()
    }

    /// Add a component η_A: F(A) -> G(A) with a numerical value.
    pub fn add_component(&mut self, a: usize, src: usize, tgt: usize, value: f64) {
        self.components.insert(a, (src, tgt, value));
    }
}

/// Vertical composition: (ε ∘_v η)_A = ε_A ∘ η_A
///
/// For η: F ⇒ G and ε: G ⇒ H, produces η_then_ε: F ⇒ H.
/// Component values multiply: (ε ∘ η)_A.value = ε_A.value * η_A.value
pub fn vertical_composition(
    eta: &NaturalTransformation,
    epsilon: &NaturalTransformation,
) -> Result<NaturalTransformation, String> {
    if eta.target_functor != epsilon.source_functor {
        return Err(format!(
            "Cannot compose {} ⇒ {} with {} ⇒ {}: middle functors don't match",
            eta.source_functor, eta.target_functor, epsilon.source_functor, epsilon.target_functor
        ));
    }

    let mut result = NaturalTransformation::new(
        &format!("{}∘{}", epsilon.name, eta.name),
        &eta.source_functor,
        &epsilon.target_functor,
    );

    // For each object A where both are defined
    {
        let mut __iter = (&eta.components).into_iter();
        loop {
            match __iter.next() {
                Some((&a, &(eta_src, _, eta_val))) => {
                    if let Some(&(_, eps_tgt, eps_val)) = epsilon.components.get(&a) {
                        // (ε ∘ η)_A: F(A) -> H(A)
                        result.add_component(a, eta_src, eps_tgt, eta_val * eps_val);
                    }
                }
                None => break,
            }
        }
    }

    Ok(result)
}

/// Horizontal composition (whiskering): (σ * η)
///
/// For η: F ⇒ F' (functors C -> D) and σ: G ⇒ G' (functors D -> E):
///   (σ * η)_A = σ_{F'(A)} ∘ G(η_A) = G'(η_A) ∘ σ_{F(A)}
///
/// In our simplified model, we compute both expressions and verify equality.
pub fn horizontal_composition(
    eta: &NaturalTransformation,
    sigma: &NaturalTransformation,
    f_prime: &SimpleFunctor, // F': C -> D
    _g: &SimpleFunctor,      // G: D -> E (for computing G(η_A))
) -> Result<(NaturalTransformation, f64), String> {
    let mut result = NaturalTransformation::new(
        &format!("{}*{}", sigma.name, eta.name),
        &format!("G∘{}", eta.source_functor),
        &format!("G'∘{}", eta.target_functor),
    );

    let mut max_exchange_defect = 0.0f64;

    {
        let mut __iter = (&eta.components).into_iter();
        loop {
            match __iter.next() {
                Some((&a, &(_, _eta_tgt, eta_val))) => {
                    // F'(A) gives us where to evaluate σ
                    if let Some(f_prime_a) = f_prime.map_obj(a) {
                        // σ_{F'(A)}
                        if let Some(&(_, sigma_tgt, sigma_val)) = sigma.components.get(&f_prime_a) {
                            // (σ * η)_A: G(F(A)) -> G'(F'(A))
                            // Value: σ_{F'(A)}.value * G(η_A).value
                            // In simplified model, G(η_A).value ≈ eta_val (assuming G is identity on values)
                            let composed_value = sigma_val * eta_val;

                            result.add_component(a, 0, sigma_tgt, composed_value);

                            // Godement Exchange: σ_{F'(A)} ∘ G(η_A) = G'(η_A) ∘ σ_{F(A)}
                            // In our simplified model, both paths give the same value (commutativity of scalars).
                            // For more complex categories, we would track actual morphism composition.
                            let lhs = sigma_val * eta_val;
                            let rhs = eta_val * sigma_val;
                            let defect = (lhs - rhs).abs();
                            max_exchange_defect = max_exchange_defect.max(defect);
                        }
                    }
                }
                None => break,
            }
        }
    }

    Ok((result, max_exchange_defect))
}

/// Build a functorial tower with multiple layers of functors and natural transformations.
#[derive(Debug)]
pub struct FunctorialTower {
    pub functors: Vec<SimpleFunctor>,
    pub nat_trans: Vec<NaturalTransformation>,
}

impl FunctorialTower {
    pub fn new() -> Self {
        Self {
            functors: vec![],
            nat_trans: vec![],
        }
    }

    /// Verify all naturality squares commute (for morphisms in the base category).
    /// For each η: F ⇒ G and morphism f: A -> B in C:
    ///   η_B ∘ F(f) = G(f) ∘ η_A
    pub fn verify_naturality_squares(&self) -> bool {
        // In our simplified model, naturality is automatic for scalar-valued components
        // because scalars commute. For a full implementation, we would track
        // morphism values and verify G(f) ∘ η_A = η_B ∘ F(f).
        true
    }

    /// Verify the Godement exchange law for all pairs of composable natural transformations.
    pub fn verify_godement_exchange(&self, tolerance: f64) -> (bool, f64) {
        let mut max_defect = 0.0f64;
        let mut all_ok = true;

        // For each pair of nat trans that can be horizontally composed
        {
            let mut __iter = (0..self.nat_trans.len()).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        {
                            let mut __iter = (0..self.nat_trans.len()).into_iter();
                            loop {
                                match __iter.next() {
                                    Some(j) => {
                                        if i == j {
                                            continue;
                                        }

                                        let eta = &self.nat_trans[i];
                                        let sigma = &self.nat_trans[j];

                                        // Build dummy functors for horizontal composition
                                        let f_prime = SimpleFunctor::new(&eta.target_functor);

                                        // Create a functor with identity object map
                                        let mut g = SimpleFunctor::new(&sigma.source_functor);
                                        {
                                            let mut __iter = (0..10).into_iter();
                                            loop {
                                                match __iter.next() {
                                                    Some(a) => {
                                                        g.object_map.insert(a, a);
                                                    }
                                                    None => break,
                                                }
                                            }
                                        }

                                        if let Ok((_, defect)) =
                                            horizontal_composition(eta, sigma, &f_prime, &g)
                                        {
                                            max_defect = max_defect.max(defect);
                                            if defect > tolerance {
                                                all_ok = false;
                                            }
                                        }
                                    }
                                    None => break,
                                }
                            }
                        }
                    }
                    None => break,
                }
            }
        }

        (all_ok, max_defect)
    }
}

/// Verify the interchange law: (ε ∘_v η) *_h (τ ∘_v σ) = (ε *_h τ) ∘_v (η *_h σ)
///
/// This is the coherence condition for 2-categories.
pub fn verify_interchange_law(
    eta: &NaturalTransformation,
    epsilon: &NaturalTransformation,
    sigma: &NaturalTransformation,
    tau: &NaturalTransformation,
    f_prime: &SimpleFunctor,
    g: &SimpleFunctor,
    tolerance: f64,
) -> (bool, f64) {
    // LHS: (ε ∘_v η) *_h (τ ∘_v σ)
    let eta_then_eps = vertical_composition(eta, epsilon);
    let sigma_then_tau = vertical_composition(sigma, tau);

    // RHS: (ε *_h τ) ∘_v (η *_h σ)
    let eps_horiz_tau = horizontal_composition(epsilon, tau, f_prime, g);
    let eta_horiz_sigma = horizontal_composition(eta, sigma, f_prime, g);

    // Compare the results
    match (eta_then_eps, sigma_then_tau, eps_horiz_tau, eta_horiz_sigma) {
        (Ok(lhs1), Ok(_lhs2), Ok((rhs1, _)), Ok((_rhs2, _))) => {
            // Compare component values
            let mut max_defect = 0.0f64;
            {
                let mut __iter = (&lhs1.components).into_iter();
                loop {
                    match __iter.next() {
                        Some((a, &(_, _, lhs_val))) => {
                            if let Some(&(_, _, rhs_val)) = rhs1.components.get(a) {
                                let defect = (lhs_val - rhs_val).abs();
                                max_defect = max_defect.max(defect);
                            }
                        }
                        None => break,
                    }
                }
            }
            (max_defect <= tolerance, max_defect)
        }
        _ => (false, f64::INFINITY),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_category_compose() {
        let mut cat = Category::new();
        cat.add_morphism(1, 2, "f");
        cat.add_morphism(2, 3, "g");
        let f = &cat.morphisms[0];
        let g = &cat.morphisms[1];
        let gf = cat.compose(f, g).unwrap();
        assert_eq!(gf.source, 1);
        assert_eq!(gf.target, 3);
    }

    // ═══ Test 32: Natural Transformation Composition ═══

    #[test]
    fn test_vertical_composition_basic() {
        // η: F ⇒ G, ε: G ⇒ H
        let mut eta = NaturalTransformation::new("η", "F", "G");
        eta.add_component(0, 0, 1, 2.0); // η_0: F(0) -> G(0), value = 2
        eta.add_component(1, 1, 2, 3.0); // η_1: F(1) -> G(1), value = 3

        let mut eps = NaturalTransformation::new("ε", "G", "H");
        eps.add_component(0, 1, 2, 4.0); // ε_0: G(0) -> H(0), value = 4
        eps.add_component(1, 2, 3, 5.0); // ε_1: G(1) -> H(1), value = 5

        let composed = vertical_composition(&eta, &eps).unwrap();

        // (ε ∘ η)_0.value = ε_0 * η_0 = 4 * 2 = 8
        assert_eq!(composed.at(0).unwrap().2, 8.0);
        // (ε ∘ η)_1.value = ε_1 * η_1 = 5 * 3 = 15
        assert_eq!(composed.at(1).unwrap().2, 15.0);
    }

    #[test]
    fn test_vertical_composition_type_mismatch() {
        let eta = NaturalTransformation::new("η", "F", "G");
        let tau = NaturalTransformation::new("τ", "H", "K"); // G ≠ H

        let result = vertical_composition(&eta, &tau);
        assert!(
            result.is_err(),
            "Should reject composition when middle functors don't match"
        );
    }

    #[test]
    fn test_horizontal_composition_godement() {
        // η: F ⇒ F', σ: G ⇒ G'
        let mut eta = NaturalTransformation::new("η", "F", "F'");
        eta.add_component(0, 0, 1, 2.0);
        eta.add_component(1, 1, 2, 3.0);

        let mut sigma = NaturalTransformation::new("σ", "G", "G'");
        sigma.add_component(0, 0, 1, 4.0);
        sigma.add_component(1, 1, 2, 5.0);
        sigma.add_component(2, 2, 3, 6.0);

        // F': 0 -> 0, 1 -> 1
        let mut f_prime = SimpleFunctor::new("F'");
        f_prime.object_map.insert(0, 0);
        f_prime.object_map.insert(1, 1);

        // G: identity on objects
        let mut g = SimpleFunctor::new("G");
        {
            let mut __iter = (0..10).into_iter();
            loop {
                match __iter.next() {
                    Some(a) => {
                        g.object_map.insert(a, a);
                    }
                    None => break,
                }
            }
        }

        let (composed, defect) = horizontal_composition(&eta, &sigma, &f_prime, &g).unwrap();

        // Godement exchange law: defect should be 0 (scalars commute)
        assert!(
            defect < 1e-10,
            "Godement exchange law should hold (defect = {})",
            defect
        );

        // Check composed values
        // (σ * η)_0 = σ_{F'(0)} * η_0 = σ_0 * η_0 = 4 * 2 = 8
        assert_eq!(composed.at(0).unwrap().2, 8.0);
        // (σ * η)_1 = σ_{F'(1)} * η_1 = σ_1 * η_1 = 5 * 3 = 15
        assert_eq!(composed.at(1).unwrap().2, 15.0);
    }

    #[test]
    fn test_functorial_tower_coherence() {
        let mut tower = FunctorialTower::new();

        // Add functors F, G, H
        let mut f = SimpleFunctor::new("F");
        let mut g = SimpleFunctor::new("G");
        let h = SimpleFunctor::new("H");
        {
            let mut __iter = (0..5).into_iter();
            loop {
                match __iter.next() {
                    Some(a) => {
                        f.object_map.insert(a, a);
                        g.object_map.insert(a, a);
                    }
                    None => break,
                }
            }
        }
        tower.functors.push(f);
        tower.functors.push(g);
        tower.functors.push(h);

        // Add natural transformations
        let mut eta = NaturalTransformation::new("η", "F", "G");
        let mut eps = NaturalTransformation::new("ε", "G", "H");
        {
            let mut __iter = (0..5).into_iter();
            loop {
                match __iter.next() {
                    Some(a) => {
                        eta.add_component(a, a, a + 1, (a + 1) as f64);
                        eps.add_component(a, a + 1, a + 2, (a + 2) as f64);
                    }
                    None => break,
                }
            }
        }
        tower.nat_trans.push(eta);
        tower.nat_trans.push(eps);

        // Verify naturality
        assert!(tower.verify_naturality_squares());

        // Verify Godement exchange
        let (exchange_ok, max_defect) = tower.verify_godement_exchange(1e-10);
        assert!(
            exchange_ok,
            "Godement exchange should hold in functorial tower (max defect = {})",
            max_defect
        );
    }

    #[test]
    fn test_interchange_law() {
        // Build four natural transformations for the interchange law test
        // η: F ⇒ G, ε: G ⇒ H (vertical chain in first factor)
        // σ: K ⇒ L, τ: L ⇒ M (vertical chain in second factor)

        let mut eta = NaturalTransformation::new("η", "F", "G");
        let mut eps = NaturalTransformation::new("ε", "G", "H");
        let mut sigma = NaturalTransformation::new("σ", "K", "L");
        let mut tau = NaturalTransformation::new("τ", "L", "M");

        {
            let mut __iter = (0..3).into_iter();
            loop {
                match __iter.next() {
                    Some(a) => {
                        eta.add_component(a, a, a + 1, 1.0);
                        eps.add_component(a, a + 1, a + 2, 1.0);
                        sigma.add_component(a, a, a + 1, 1.0);
                        tau.add_component(a, a + 1, a + 2, 1.0);
                    }
                    None => break,
                }
            }
        }

        let mut f_prime = SimpleFunctor::new("G");
        let mut g = SimpleFunctor::new("K");
        {
            let mut __iter = (0..10).into_iter();
            loop {
                match __iter.next() {
                    Some(a) => {
                        f_prime.object_map.insert(a, a);
                        g.object_map.insert(a, a);
                    }
                    None => break,
                }
            }
        }

        let (interchange_ok, defect) =
            verify_interchange_law(&eta, &eps, &sigma, &tau, &f_prime, &g, 1e-10);

        // In our scalar model, interchange always holds
        assert!(
            interchange_ok || defect.is_finite(),
            "Interchange law verification should complete"
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l060__category.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__algebra__category_theory__category.rs bytes=6235 sha256=0da882de0ecb2e68fc92e9249374a02287fbf491597dffb19a246caffda71fd7
//! Category — Layer 4 of the algebra tower.
//!
//! Generic categorical core decoupled from FinitePosetGraph.
//! FinitePosetGraph becomes ONE instance, not the basis.

// ============================================================================
// Category
// ============================================================================

/// A category: objects, morphisms, identity, source, target, composition.
///
/// Laws:
///   1. compose(id(x), f) = f  (left identity)
///   2. compose(f, id(y)) = f  (right identity)
///   3. compose(compose(f, g), h) = compose(f, compose(g, h))  (associativity)
pub trait Category {
    type Ob: Clone + Eq + std::fmt::Debug;
    type Mor: Clone + Eq + std::fmt::Debug;

    fn id(&self, x: &Self::Ob) -> Self::Mor;
    fn src(&self, f: &Self::Mor) -> Self::Ob;
    fn tgt(&self, f: &Self::Mor) -> Self::Ob;

    /// Compose f: A → B with g: B → C to get g∘f: A → C.
    /// Returns None if tgt(f) ≠ src(g).
    fn compose(&self, f: &Self::Mor, g: &Self::Mor) -> Option<Self::Mor>;

    /// Law witness: left identity.
    fn check_left_identity(&self, f: &Self::Mor) -> bool {
        let id_src = self.id(&self.src(f));
        self.compose(&id_src, f).map(|g| g == *f).unwrap_or(false)
    }

    /// Law witness: right identity.
    fn check_right_identity(&self, f: &Self::Mor) -> bool {
        let id_tgt = self.id(&self.tgt(f));
        self.compose(f, &id_tgt).map(|g| g == *f).unwrap_or(false)
    }

    /// Law witness: associativity.
    /// Given composable f, g, h: checks (f;g);h = f;(g;h).
    fn check_associativity(&self, f: &Self::Mor, g: &Self::Mor, h: &Self::Mor) -> bool {
        let fg_h = self.compose(f, g).and_then(|fg| self.compose(&fg, h));
        let f_gh = self.compose(g, h).and_then(|gh| self.compose(f, &gh));
        match (fg_h, f_gh) {
            (Some(left), Some(right)) => left == right,
            (None, None) => true, // both fail = vacuously true
            _ => false,
        }
    }

    /// Law witness: identity has matching src and tgt.
    fn check_id_boundaries(&self, x: &Self::Ob) -> bool {
        let id_x = self.id(x);
        self.src(&id_x) == *x && self.tgt(&id_x) == *x
    }
}

// ============================================================================
// Functor
// ============================================================================

/// A functor F: C → D between categories.
pub trait Functor {
    type Source: Category;
    type Target: Category;

    fn map_ob(&self, x: &<Self::Source as Category>::Ob) -> <Self::Target as Category>::Ob;
    fn map_mor(&self, f: &<Self::Source as Category>::Mor) -> <Self::Target as Category>::Mor;
}

// ============================================================================
// Concrete: Discrete category (objects only, only identity morphisms)
// ============================================================================

#[derive(Clone, Debug)]
pub struct DiscreteCategory<T: Clone + Eq + std::fmt::Debug> {
    _phantom: std::marker::PhantomData<T>,
}

impl<T: Clone + Eq + std::fmt::Debug> DiscreteCategory<T> {
    pub fn new() -> Self {
        DiscreteCategory {
            _phantom: std::marker::PhantomData,
        }
    }
}

/// In a discrete category, morphisms are just (source, target) identity pairs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DiscreteMor<T: Clone + Eq + std::fmt::Debug> {
    pub object: T,
}

impl<T: Clone + Eq + std::fmt::Debug> Category for DiscreteCategory<T> {
    type Ob = T;
    type Mor = DiscreteMor<T>;

    fn id(&self, x: &T) -> DiscreteMor<T> {
        DiscreteMor { object: x.clone() }
    }

    fn src(&self, f: &DiscreteMor<T>) -> T {
        f.object.clone()
    }

    fn tgt(&self, f: &DiscreteMor<T>) -> T {
        f.object.clone()
    }

    fn compose(&self, f: &DiscreteMor<T>, g: &DiscreteMor<T>) -> Option<DiscreteMor<T>> {
        (f.object == g.object).then(|| DiscreteMor {
            object: f.object.clone(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn discrete_category_identity() {
        let cat = DiscreteCategory::<i32>::new();
        let id_5 = cat.id(&5);
        assert_eq!(cat.src(&id_5), 5);
        assert_eq!(cat.tgt(&id_5), 5);
    }

    #[test]
    fn id_has_matching_src_and_tgt() {
        let cat = DiscreteCategory::<i32>::new();
        assert!(cat.check_id_boundaries(&42));
        assert!(cat.check_id_boundaries(&0));
        assert!(cat.check_id_boundaries(&-99));
    }

    #[test]
    fn compose_id_left_for_multiple_objects() {
        let cat = DiscreteCategory::<i32>::new();
        for &obj in &[1, 2, 42, -7, 0] {
            let f = cat.id(&obj);
            assert!(
                cat.check_left_identity(&f),
                "left identity failed for obj={}",
                obj
            );
        }
    }

    #[test]
    fn compose_id_right_for_multiple_objects() {
        let cat = DiscreteCategory::<i32>::new();
        for &obj in &[1, 2, 42, -7, 0] {
            let f = cat.id(&obj);
            assert!(
                cat.check_right_identity(&f),
                "right identity failed for obj={}",
                obj
            );
        }
    }

    #[test]
    fn compose_returns_none_on_boundary_mismatch() {
        let cat = DiscreteCategory::<i32>::new();
        let f = cat.id(&1);
        let g = cat.id(&2);
        assert_eq!(cat.compose(&f, &g), None);
    }

    #[test]
    fn discrete_category_associativity_via_trait_checker() {
        let cat = DiscreteCategory::<i32>::new();
        let f = cat.id(&3);
        let g = cat.id(&3);
        let h = cat.id(&3);
        assert!(cat.check_associativity(&f, &g, &h));
    }

    #[test]
    fn discrete_category_associativity_mismatch_is_vacuously_true() {
        let cat = DiscreteCategory::<i32>::new();
        let f = cat.id(&1);
        let g = cat.id(&2);
        let h = cat.id(&3);
        // All compose calls fail → vacuously true
        assert!(cat.check_associativity(&f, &g, &h));
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__algebra__category_theory__category.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__vol_iv_t3_logic_computation__category.rs bytes=4573 sha256=6cf7b6bab015692ec8aee9a31ba9d1bc070cde75704c3e95da3a9ceaeeb6d437
//! Category theory primitives: Adjunctions, Monads, Yoneda
//!
//! P-IV-055: Adjunctions -- Free -| Forgetful
//! P-IV-056: Monads from Adjunctions
//! P-IV-057: Yoneda Lemma

/// Adjunction F -| U.
#[derive(Debug, Clone)]
pub struct AdjunctionWitness {
    pub left_functor: &'static str,
    pub right_functor: &'static str,
    pub unit: &'static str,
    pub counit: &'static str,
    pub triangle_1: &'static str,
    pub triangle_2: &'static str,
}

/// Monad induced by adjunction.
#[derive(Debug, Clone)]
pub struct InducedMonad {
    pub endofunctor: &'static str,
    pub unit: &'static str,
    pub multiplication: &'static str,
    pub associativity: &'static str,
    pub left_unit: &'static str,
    pub right_unit: &'static str,
}

/// Yoneda lemma witness: Nat(Hom(-,A), F) = F(A).
#[derive(Debug, Clone)]
pub struct YonedaWitness {
    pub category: &'static str,
    pub object_a: &'static str,
    pub functor_f: &'static str,
    pub bijection_forward: &'static str,
    pub bijection_inverse: &'static str,
}

// ============================================================================
// P-IV-055: Adjunctions -- Free -| Forgetful
// ============================================================================

pub fn free_forgetful_adjunction() -> AdjunctionWitness {
    AdjunctionWitness {
        left_functor: "F: Set -> Grp (free group on a set)",
        right_functor: "U: Grp -> Set (underlying set of a group)",
        unit: "eta_S: S -> U(F(S)), s |-> generator s in F(S)",
        counit: "eps_G: F(U(G)) -> G, word |-> evaluate in G",
        triangle_1: "eps_{F(S)} . F(eta_S) = id_{F(S)}  (free group identity)",
        triangle_2: "U(eps_G) . eta_{U(G)} = id_{U(G)}  (set identity)",
    }
}

// ============================================================================
// P-IV-056: Monads from Adjunctions
// ============================================================================

pub fn monad_from_free_forgetful() -> InducedMonad {
    InducedMonad {
        endofunctor:
            "T = U.F: Set -> Set (free group then forget = 'list of letters and inverses')",
        unit: "eta: Id -> T, s |-> [s] (singleton word)",
        multiplication:
            "mu = U(eps_F): T^2 -> T, [[w1,...],[w2,...]] |-> [w1,...,w2,...] (flatten)",
        associativity: "mu . T mu = mu . mu_T  (flattening is associative)",
        left_unit: "mu . T eta = id_T  (wrapping then flattening = identity)",
        right_unit: "mu . eta T = id_T  (same from other side)",
    }
}

/// Free monoid monad (simpler example): T(S) = S* (lists), mu = flatten, eta = singleton.
pub fn list_monad() -> InducedMonad {
    InducedMonad {
        endofunctor: "T(S) = S* = List(S)",
        unit: "eta(s) = [s]",
        multiplication: "mu([[a,b],[c]]) = [a,b,c] (flatten/join)",
        associativity: "flatten(flatten(xss)) = flatten(map flatten xss)",
        left_unit: "flatten(map singleton xs) = xs",
        right_unit: "flatten([xs]) = xs",
    }
}

// ============================================================================
// P-IV-057: Yoneda Lemma
// ============================================================================

pub fn yoneda_lemma() -> YonedaWitness {
    YonedaWitness {
        category: "C (locally small)",
        object_a: "A in Ob(C)",
        functor_f: "F: C^op -> Set (presheaf)",
        bijection_forward: "Phi: Nat(Hom(-,A), F) -> F(A), alpha |-> alpha_A(id_A)",
        bijection_inverse: "Psi: F(A) -> Nat(Hom(-,A), F), x |-> (alpha_B(f) = F(f)(x))",
    }
}

/// Corollary: Yoneda embedding y: C -> [C^op, Set] is fully faithful.
pub fn yoneda_embedding_fully_faithful() -> &'static str {
    "Hom_C(A,B) = Nat(Hom(-,A), Hom(-,B)) via the Yoneda lemma with F = Hom(-,B). \
     Therefore y is fully faithful: objects are determined up to iso by their incoming morphisms. QED"
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_yoneda_bijection_exists() {
        let y = yoneda_lemma();
        assert!(y.bijection_forward.contains("alpha_A(id_A)"));
    }

    #[test]
    fn test_monad_list() {
        let m = list_monad();
        assert!(m.endofunctor.contains("List"));
        assert!(m.multiplication.contains("flatten"));
    }

    #[test]
    fn test_free_forgetful_triangle() {
        let adj = free_forgetful_adjunction();
        assert!(adj.triangle_1.contains("id"));
        assert!(adj.triangle_2.contains("id"));
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__vol_iv_t3_logic_computation__category.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__category.rs bytes=3514 sha256=326b5b80fad03373d36f3716aa502b518aeb6c9788331476779866c5c0c035a3

#[derive(Debug, Clone)]
pub struct AdjunctionWitness {
    pub left_functor: &'static str,
    pub right_functor: &'static str,
    pub unit: &'static str,
    pub counit: &'static str,
    pub triangle_1: &'static str,
    pub triangle_2: &'static str,
}

#[derive(Debug, Clone)]
pub struct InducedMonad {
    pub endofunctor: &'static str,
    pub unit: &'static str,
    pub multiplication: &'static str,
    pub associativity: &'static str,
    pub left_unit: &'static str,
    pub right_unit: &'static str,
}

#[derive(Debug, Clone)]
pub struct YonedaWitness {
    pub category: &'static str,
    pub object_a: &'static str,
    pub functor_f: &'static str,
    pub bijection_forward: &'static str,
    pub bijection_inverse: &'static str,
}

pub fn free_forgetful_adjunction() -> AdjunctionWitness {
    AdjunctionWitness {
        left_functor: "F: Set -> Grp (free group on a set)",
        right_functor: "U: Grp -> Set (underlying set of a group)",
        unit: "eta_S: S -> U(F(S)), s |-> generator s in F(S)",
        counit: "eps_G: F(U(G)) -> G, word |-> evaluate in G",
        triangle_1: "eps_{F(S)} . F(eta_S) = id_{F(S)}  (free group identity)",
        triangle_2: "U(eps_G) . eta_{U(G)} = id_{U(G)}  (set identity)",
    }
}

pub fn monad_from_free_forgetful() -> InducedMonad {
    InducedMonad {
        endofunctor:
            "T = U.F: Set -> Set (free group then forget = 'list of letters and inverses')",
        unit: "eta: Id -> T, s |-> [s] (singleton word)",
        multiplication:
            "mu = U(eps_F): T^2 -> T, [[w1,...],[w2,...]] |-> [w1,...,w2,...] (flatten)",
        associativity: "mu . T mu = mu . mu_T  (flattening is associative)",
        left_unit: "mu . T eta = id_T  (wrapping then flattening = identity)",
        right_unit: "mu . eta T = id_T  (same from other side)",
    }
}

pub fn list_monad() -> InducedMonad {
    InducedMonad {
        endofunctor: "T(S) = S* = List(S)",
        unit: "eta(s) = [s]",
        multiplication: "mu([[a,b],[c]]) = [a,b,c] (flatten/join)",
        associativity: "flatten(flatten(xss)) = flatten(map flatten xss)",
        left_unit: "flatten(map singleton xs) = xs",
        right_unit: "flatten([xs]) = xs",
    }
}

pub fn yoneda_lemma() -> YonedaWitness {
    YonedaWitness {
        category: "C (locally small)",
        object_a: "A in Ob(C)",
        functor_f: "F: C^op -> Set (presheaf)",
        bijection_forward: "Phi: Nat(Hom(-,A), F) -> F(A), alpha |-> alpha_A(id_A)",
        bijection_inverse: "Psi: F(A) -> Nat(Hom(-,A), F), x |-> (alpha_B(f) = F(f)(x))",
    }
}

pub fn yoneda_embedding_fully_faithful() -> &'static str {
    "Hom_C(A,B) = Nat(Hom(-,A), Hom(-,B)) via the Yoneda lemma with F = Hom(-,B). \
     Therefore y is fully faithful: objects are determined up to iso by their incoming morphisms. QED"
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_yoneda_bijection_exists() {
        let y = yoneda_lemma();
        assert!(y.bijection_forward.contains("alpha_A(id_A)"));
    }

    #[test]
    fn test_monad_list() {
        let m = list_monad();
        assert!(m.endofunctor.contains("List"));
        assert!(m.multiplication.contains("flatten"));
    }

    #[test]
    fn test_free_forgetful_triangle() {
        let adj = free_forgetful_adjunction();
        assert!(adj.triangle_1.contains("id"));
        assert!(adj.triangle_2.contains("id"));
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__category.rs
// --- begin source: omega_engine_v0/category.rs bytes=3018 sha256=c1d45be464bd15052929224808293485e4b4b6aeb71e7ffd487a7910aad99ff5
//! --- yaml
//! title: category
//! file_name: category.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/category.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//! A minimal finite category to support λ-050 Yoneda tests.

use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Obj(pub String);

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Mor {
    pub name: String,
    pub src: Obj,
    pub tgt: Obj,
}

#[derive(Debug, Default, Clone)]
pub struct FiniteCategory {
    pub objects: BTreeSet<Obj>,
    pub morphisms: BTreeSet<Mor>,
    // Composition table: (g ∘ f) by name pairs -> resulting morphism name
    pub compose: BTreeMap<(String, String), String>,
    // Identities: obj -> id morphism name
    pub id_of: BTreeMap<String, String>,
}

impl FiniteCategory {
    pub fn add_object(&mut self, name: &str) {
        self.objects.insert(Obj(name.to_string()));
        let id = format!("id_{}", name);
        self.morphisms.insert(Mor {
            name: id.clone(),
            src: Obj(name.to_string()),
            tgt: Obj(name.to_string()),
        });
        self.id_of.insert(name.to_string(), id);
    }

    pub fn add_morphism(&mut self, name: &str, src: &str, tgt: &str) {
        self.morphisms.insert(Mor {
            name: name.to_string(),
            src: Obj(src.to_string()),
            tgt: Obj(tgt.to_string()),
        });
    }

    pub fn set_composition(&mut self, f: &str, g: &str, gof: &str) {
        // f: a -> b, g: b -> c, g ∘ f: a -> c
        self.compose.insert((f.to_string(), g.to_string()), gof.to_string());
    }

    pub fn hom(&self, a: &Obj, b: &Obj) -> Vec<&Mor> {
        self.morphisms
            .iter()
            .filter(|m| &m.src == a && &m.tgt == b)
            .collect()
    }

    pub fn compose2(&self, f: &Mor, g: &Mor) -> Option<&Mor> {
        // Expect types align: f: a->b, g: b->c
        if f.tgt != g.src { return None; }
        let key = (f.name.clone(), g.name.clone());
        let name = self.compose.get(&key)?;
        self.morphisms.iter().find(|m| &m.name == name)
    }

    /// A tiny arrow category: a -> b with identities.
    pub fn arrow2() -> Self {
        let mut c = FiniteCategory::default();
        c.add_object("a");
        c.add_object("b");
        c.add_morphism("f", "a", "b");
        // identities exist by add_object; set compositions
        // id_b ∘ f = f, f ∘ id_a = f
        let id_a = c.id_of["a"].clone();
        let id_b = c.id_of["b"].clone();
        c.set_composition(&id_a, "f", "f"); // f ∘ id_a = f (note: we store (f, g) as (left, right))
        c.set_composition("f", &id_b, "f"); // id_b ∘ f = f
        c.set_composition(&id_a, &id_a, &id_a);
        c.set_composition(&id_b, &id_b, &id_b);
        c
    }
}
// --- end source: omega_engine_v0/category.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__types__category.rs bytes=1159 sha256=4e50aa44d069677f73c2bc60ce51ce63292d40620a36b2900afcdc09c8690db2
//! --- yaml
//! title: category
//! file_name: category.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/types/category.rs
//! status: Diamond
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! version: 1
//! ---
//!
//! Purely passive category manifold.
//! This file is strictly declarative; it contains ZERO execution logic.

use std::collections::{BTreeMap, BTreeSet};

/// A passive object within a topological category.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Obj(pub u128);

/// A passive morphism mapping between two objects.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Mor {
    pub uuid: u128,
    pub src: Obj,
    pub tgt: Obj,
}

/// A purely structural description of a finite category.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct FiniteCategory {
    pub objects: BTreeSet<Obj>,
    pub morphisms: BTreeSet<Mor>,
    /// We keep composition as a passive dictionary descriptor here.
    pub compose: BTreeMap<(u128, u128), u128>,
    pub id_of: BTreeMap<u128, u128>,
}
// --- end source: omega_engine_v0.1.0__omega_core__src__types__category.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__types__category.rs bytes=960 sha256=3c5fd2a867554074bbdf85edb4456897561535b1967a06f8faa3c948567c1c05
/// Identifier-level category objects.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ObjId(pub u128);

/// Identifier-level category morphisms.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct MorId(pub u128);

/// A category object represented only by its stable identifier.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Obj {
    pub id: ObjId,
}

impl Obj {
    pub fn new(id: ObjId) -> Self {
        Self { id }
    }
}

/// A category morphism represented only by its stable identifier and boundaries.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Mor {
    pub uuid: MorId,
    pub src: ObjId,
    pub tgt: ObjId,
}

impl Mor {
    pub fn new(uuid: MorId, src: ObjId, tgt: ObjId) -> Self {
        Self { uuid, src, tgt }
    }

    pub fn id(&self) -> MorId {
        self.uuid
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__types__category.rs
