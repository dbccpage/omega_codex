// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__vol_iv_t2_logic_computation__types_hott.rs bytes=7052 sha256=17c8498778a01141bf2ba3feee8e4ed09fbf27fa0091a14ca3aeff093a867c8a
//! Types and HoTT: Curry-Howard, dependent types, h-levels, transport, fiber bundles
//!
//! P-IV-037: Curry-Howard correspondence types
//! P-IV-072: Fiber bundle local triviality
//! P-IV-076: Dependent Pi/Sigma types
//! P-IV-080: Transport along paths
//! P-IV-081: h-levels (contractible, proposition, set)

/// Curry-Howard type-proof pair.
#[derive(Debug, Clone)]
pub struct CurryHowardPair {
    pub type_name: &'static str,
    pub logic_formula: &'static str,
    pub lambda_term: &'static str,
}

/// h-level classification in HoTT.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HLevel {
    Contractible,  // h-level -2
    Proposition,   // h-level -1
    Set,           // h-level 0
    Groupoid,      // h-level 1
    Higher(usize), // h-level n
}

/// Dependent type (Pi or Sigma).
#[derive(Debug, Clone)]
pub enum DepType {
    Pi {
        domain: String,
        codomain_family: String,
    },
    Sigma {
        base: String,
        fiber_family: String,
    },
    Id {
        type_name: String,
        left: String,
        right: String,
    },
}

/// Fiber bundle structure.
#[derive(Debug, Clone)]
pub struct FiberBundle {
    pub total_space: &'static str,
    pub base_space: &'static str,
    pub fiber: &'static str,
    pub is_trivial: bool,
    pub obstruction: Option<&'static str>,
}

// ============================================================================
// P-IV-037: Curry-Howard Correspondence
// ============================================================================

/// The Curry-Howard dictionary: types <-> propositions.
pub fn curry_howard_dictionary() -> Vec<CurryHowardPair> {
    vec![
        CurryHowardPair {
            type_name: "A -> B",
            logic_formula: "A => B (implication)",
            lambda_term: "lambda a:A. body : B",
        },
        CurryHowardPair {
            type_name: "A x B",
            logic_formula: "A AND B (conjunction)",
            lambda_term: "(a, b)",
        },
        CurryHowardPair {
            type_name: "A + B",
            logic_formula: "A OR B (disjunction)",
            lambda_term: "inl(a) | inr(b)",
        },
        CurryHowardPair {
            type_name: "bottom (empty type)",
            logic_formula: "bottom (falsum)",
            lambda_term: "absurd : bottom -> C",
        },
        CurryHowardPair {
            type_name: "(A -> B -> C) -> (A -> B) -> A -> C",
            logic_formula: "S combinator axiom (tautology)",
            lambda_term: "lambda f. lambda g. lambda a. f a (g a)",
        },
    ]
}

// ============================================================================
// P-IV-076: Dependent Types (Pi and Sigma)
// ============================================================================

/// pi_1(S^1) = Z witnesses.
pub fn pi_type_examples() -> Vec<DepType> {
    vec![
        DepType::Pi {
            domain: "A".into(),
            codomain_family: "B (constant) -> function type A -> B".into(),
        },
        DepType::Pi {
            domain: "Nat".into(),
            codomain_family: "Vec(n) -> Vec(n+1)  [cons operation]".into(),
        },
        DepType::Sigma {
            base: "A".into(),
            fiber_family: "B (constant) -> product type A x B".into(),
        },
        DepType::Sigma {
            base: "Nat".into(),
            fiber_family: "IsPrime(n) -> Sigma(n:Nat).IsPrime(n) = {primes}".into(),
        },
        DepType::Id {
            type_name: "Nat".into(),
            left: "2 + 3".into(),
            right: "5".into(),
        },
    ]
}

// ============================================================================
// P-IV-080: Transport Along Paths
// ============================================================================

/// Transport: given p : Id_A(a, b), transport_B(p) : B(a) -> B(b).
/// transport(refl_a) = id_{B(a)}.
///
/// For B(x) = Id_A(a, x): transport(p)(q) = q . p (path composition).
pub fn transport_refl_is_identity() -> &'static str {
    "transport(refl_a) = id_{B(a)}. Proof: by J-elimination, \
     J(C, c, a, a, refl_a) = c(a), and c is chosen as id. QED"
}

/// Transport along path p in fiber B(x) = Id(a, x) gives composition.
pub fn transport_as_composition() -> &'static str {
    "For B(x) = Id_A(a, x) and p : Id(b, c): \
     transport(p)(q) = q . p : Id(a, c), where q : Id(a, b). \
     Path composition arises from transport. QED"
}

// ============================================================================
// P-IV-081: h-Levels
// ============================================================================

/// Classify a type by its h-level.
pub fn h_level_examples() -> Vec<(&'static str, HLevel)> {
    vec![
        ("Unit (1)", HLevel::Contractible),
        ("Empty (0)", HLevel::Proposition), // vacuously
        ("Bool", HLevel::Set),
        ("Nat", HLevel::Set),
        ("S^1 (circle)", HLevel::Groupoid),
        ("Type (universe)", HLevel::Higher(2)), // at least 2-groupoid
    ]
}

// ============================================================================
// P-IV-072: Fiber Bundles
// ============================================================================

/// Three canonical fiber bundle examples.
pub fn fiber_bundle_examples() -> Vec<FiberBundle> {
    vec![
        FiberBundle {
            total_space: "B x F",
            base_space: "B",
            fiber: "F",
            is_trivial: true,
            obstruction: None,
        },
        FiberBundle {
            total_space: "Mobius band",
            base_space: "S^1",
            fiber: "[0,1]",
            is_trivial: false,
            obstruction: Some("pi_1(S^1) acts non-trivially on fiber (orientation reversal)"),
        },
        FiberBundle {
            total_space: "TS^2",
            base_space: "S^2",
            fiber: "R^2",
            is_trivial: false,
            obstruction: Some("Hairy ball theorem: chi(S^2)=2!=0, no nonvanishing section"),
        },
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_curry_howard_dictionary() {
        let ch = curry_howard_dictionary();
        assert_eq!(ch.len(), 5);
        assert_eq!(ch[0].type_name, "A -> B");
        assert!(ch[0].logic_formula.contains("implication"));
    }

    #[test]
    fn test_h_levels() {
        let levels = h_level_examples();
        assert_eq!(levels[0].1, HLevel::Contractible, "Unit is contractible");
        assert_eq!(levels[3].1, HLevel::Set, "Nat is a set");
    }

    #[test]
    fn test_fiber_bundle_examples() {
        let bundles = fiber_bundle_examples();
        assert_eq!(bundles.len(), 3);
        assert!(bundles[0].is_trivial, "B x F is trivial");
        assert!(!bundles[1].is_trivial, "Mobius band is non-trivial");
        assert!(!bundles[2].is_trivial, "TS^2 is non-trivial (hairy ball)");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__vol_iv_t2_logic_computation__types_hott.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__types_hott.rs bytes=5179 sha256=fe945e989d0aa03bb1bb653f8a4cb0ff383f5b93fbce6d7f786c7154912eb62b

#[derive(Debug, Clone)]
pub struct CurryHowardPair {
    pub type_name: &'static str,
    pub logic_formula: &'static str,
    pub lambda_term: &'static str,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HLevel {
    Contractible,  // h-level -2
    Proposition,   // h-level -1
    Set,           // h-level 0
    Groupoid,      // h-level 1
    Higher(usize), // h-level n
}

#[derive(Debug, Clone)]
pub enum DepType {
    Pi {
        domain: String,
        codomain_family: String,
    },
    Sigma {
        base: String,
        fiber_family: String,
    },
    Id {
        type_name: String,
        left: String,
        right: String,
    },
}

#[derive(Debug, Clone)]
pub struct FiberBundle {
    pub total_space: &'static str,
    pub base_space: &'static str,
    pub fiber: &'static str,
    pub is_trivial: bool,
    pub obstruction: Option<&'static str>,
}

pub fn curry_howard_dictionary() -> Vec<CurryHowardPair> {
    vec![
        CurryHowardPair {
            type_name: "A -> B",
            logic_formula: "A => B (implication)",
            lambda_term: "lambda a:A. body : B",
        },
        CurryHowardPair {
            type_name: "A x B",
            logic_formula: "A AND B (conjunction)",
            lambda_term: "(a, b)",
        },
        CurryHowardPair {
            type_name: "A + B",
            logic_formula: "A OR B (disjunction)",
            lambda_term: "inl(a) | inr(b)",
        },
        CurryHowardPair {
            type_name: "bottom (empty type)",
            logic_formula: "bottom (falsum)",
            lambda_term: "absurd : bottom -> C",
        },
        CurryHowardPair {
            type_name: "(A -> B -> C) -> (A -> B) -> A -> C",
            logic_formula: "S combinator axiom (tautology)",
            lambda_term: "lambda f. lambda g. lambda a. f a (g a)",
        },
    ]
}

pub fn pi_type_examples() -> Vec<DepType> {
    vec![
        DepType::Pi {
            domain: "A".into(),
            codomain_family: "B (constant) -> function type A -> B".into(),
        },
        DepType::Pi {
            domain: "Nat".into(),
            codomain_family: "Vec(n) -> Vec(n+1)  [cons operation]".into(),
        },
        DepType::Sigma {
            base: "A".into(),
            fiber_family: "B (constant) -> product type A x B".into(),
        },
        DepType::Sigma {
            base: "Nat".into(),
            fiber_family: "IsPrime(n) -> Sigma(n:Nat).IsPrime(n) = {primes}".into(),
        },
        DepType::Id {
            type_name: "Nat".into(),
            left: "2 + 3".into(),
            right: "5".into(),
        },
    ]
}

pub fn transport_refl_is_identity() -> &'static str {
    "transport(refl_a) = id_{B(a)}. Proof: by J-elimination, \
     J(C, c, a, a, refl_a) = c(a), and c is chosen as id. QED"
}

pub fn transport_as_composition() -> &'static str {
    "For B(x) = Id_A(a, x) and p : Id(b, c): \
     transport(p)(q) = q . p : Id(a, c), where q : Id(a, b). \
     Path composition arises from transport. QED"
}

pub fn h_level_examples() -> Vec<(&'static str, HLevel)> {
    vec![
        ("Unit (1)", HLevel::Contractible),
        ("Empty (0)", HLevel::Proposition), // vacuously
        ("Bool", HLevel::Set),
        ("Nat", HLevel::Set),
        ("S^1 (circle)", HLevel::Groupoid),
        ("Type (universe)", HLevel::Higher(2)), // at least 2-groupoid
    ]
}

pub fn fiber_bundle_examples() -> Vec<FiberBundle> {
    vec![
        FiberBundle {
            total_space: "B x F",
            base_space: "B",
            fiber: "F",
            is_trivial: true,
            obstruction: None,
        },
        FiberBundle {
            total_space: "Mobius band",
            base_space: "S^1",
            fiber: "[0,1]",
            is_trivial: false,
            obstruction: Some("pi_1(S^1) acts non-trivially on fiber (orientation reversal)"),
        },
        FiberBundle {
            total_space: "TS^2",
            base_space: "S^2",
            fiber: "R^2",
            is_trivial: false,
            obstruction: Some("Hairy ball theorem: chi(S^2)=2!=0, no nonvanishing section"),
        },
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_curry_howard_dictionary() {
        let ch = curry_howard_dictionary();
        assert_eq!(ch.len(), 5);
        assert_eq!(ch[0].type_name, "A -> B");
        assert!(ch[0].logic_formula.contains("implication"));
    }

    #[test]
    fn test_h_levels() {
        let levels = h_level_examples();
        assert_eq!(levels[0].1, HLevel::Contractible, "Unit is contractible");
        assert_eq!(levels[3].1, HLevel::Set, "Nat is a set");
    }

    #[test]
    fn test_fiber_bundle_examples() {
        let bundles = fiber_bundle_examples();
        assert_eq!(bundles.len(), 3);
        assert!(bundles[0].is_trivial, "B x F is trivial");
        assert!(!bundles[1].is_trivial, "Mobius band is non-trivial");
        assert!(!bundles[2].is_trivial, "TS^2 is non-trivial (hairy ball)");
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__types_hott.rs
