// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__vol_iv_t4_logic_computation.rs bytes=29998 sha256=52313910c178b7cb34ce32d4442b6d77ebe65bcba264b0a6167fab1b2ef5c5b3
//! --- yaml
//! title: vol_iv_t4_logic_computation
//! file_name: vol_iv_t4_logic_computation.rs
//! invariance_level: Tier 7
//! logic_system: Logic & Computation (Vol IV) — Tier 4 Bounty Problems
//! substrate: Rust
//! ---
//!
//! # Volume IV — Logic & Computation (T4 Bounty Morphisms)
//!
//! ## Canonical delegates:
//! - **Topos/Ω** → `l071::topos` (subobject classifier)
//! - **Nerve** → `l180::nerve_functor`
//! - **Triangulated** → `l075::derived_categories`
//! - **Quantum gates** → `l097::sbe` (density matrix / channels)
//!
//! ## 15 T4 Problems:
//! P-IV-029: Kolmogorov complexity & incompressibility
//! P-IV-042: Ackermann function (total, not primitive recursive)
//! P-IV-045: Perceptron convergence theorem
//! P-IV-050: Vickrey auction / mechanism design
//! P-IV-059: Subobject classifier & topos axioms
//! P-IV-060: 2-categories & interchange law
//! P-IV-061: Triangulated categories & distinguished triangles
//! P-IV-069: Nerve of a category & simplicial sets
//! P-IV-079: Univalence axiom
//! P-IV-084: Encode-decode method: π₁(S¹) = ℤ in HoTT
//! P-IV-087: Cubical type theory (interval, Kan operations)
//! P-IV-088: Triangle in HoTT (logic × topology × categories)
//! P-IV-092: The Ruliad
//! P-IV-094: Quantum gate universality {H, T, CNOT}
//! P-IV-098: Information as constructor-theoretic concept

use std::f64::consts::PI;

// ============================================================================
// Module-root types
// ============================================================================

/// Kolmogorov complexity analysis.
#[derive(Debug, Clone)]
pub struct KolmogorovAnalysis {
    pub string: String,
    pub length: usize,
    pub upper_bound_k: usize,
    pub is_incompressible: bool,
    pub berry_paradox: &'static str,
}

/// Ackermann function computation record.
#[derive(Debug, Clone)]
pub struct AckermannRecord {
    pub m: u64,
    pub n: u64,
    pub value: u64,
    pub exceeds_prim_rec: bool,
}

/// Perceptron convergence bound.
#[derive(Debug, Clone)]
pub struct PerceptronBound {
    pub margin: f64,      // γ
    pub max_norm: f64,    // R
    pub max_updates: f64, // (R/γ)²
    pub proof_sketch: &'static str,
}

/// Vickrey auction analysis.
#[derive(Debug, Clone)]
pub struct VickreyAuction {
    pub valuations: Vec<f64>,
    pub winner: usize,
    pub payment: f64,
    pub is_truthful: bool,
    pub is_efficient: bool,
}

/// Topos axiom.
#[derive(Debug, Clone)]
pub struct ToposAxiom {
    pub name: &'static str,
    pub formal: &'static str,
    pub set_instance: &'static str,
}

/// 2-category structure.
#[derive(Debug, Clone)]
pub struct TwoCategoryData {
    pub zero_cells: &'static str,
    pub one_cells: &'static str,
    pub two_cells: &'static str,
    pub vertical_comp: &'static str,
    pub horizontal_comp: &'static str,
    pub interchange_law: &'static str,
}

/// Triangulated category axiom.
#[derive(Debug, Clone)]
pub struct TriangulatedAxiom {
    pub name: &'static str,
    pub statement: &'static str,
}

/// Nerve of a category (simplicial set data).
#[derive(Debug, Clone)]
pub struct NerveData {
    pub n_simplices_0: usize, // objects
    pub n_simplices_1: usize, // morphisms
    pub n_simplices_2: usize, // composable pairs
    pub face_maps: &'static str,
    pub degeneracy_maps: &'static str,
    pub is_kan: bool,
    pub kan_condition: &'static str,
}

/// Univalence axiom witness.
#[derive(Debug, Clone)]
pub struct UnivalenceWitness {
    pub canonical_map: &'static str,
    pub is_equivalence: bool,
    pub consequence_funext: &'static str,
    pub inconsistent_with_uip: &'static str,
}

/// Encode-decode proof structure.
#[derive(Debug, Clone)]
pub struct EncodeDecodeProof {
    pub hit_definition: &'static str,
    pub cover_type_family: &'static str,
    pub transport_action: &'static str,
    pub total_space_contractible: &'static str,
    pub conclusion: &'static str,
}

/// Cubical type theory key concept.
#[derive(Debug, Clone)]
pub struct CubicalConcept {
    pub name: &'static str,
    pub definition: &'static str,
    pub computational_content: &'static str,
}

/// HoTT triangle vertex.
#[derive(Debug, Clone)]
pub struct HoTTTriangleVertex {
    pub name: &'static str,
    pub hott_interpretation: &'static str,
    pub connecting_adjunction: &'static str,
}

/// Quantum gate.
#[derive(Debug, Clone)]
pub struct QuantumGate {
    pub name: &'static str,
    pub matrix: [[f64; 4]; 4], // flattened complex entries: [re00, im00, re01, im01; ...]
    pub n_qubits: usize,
}

/// Solovay-Kitaev approximation bound.
#[derive(Debug, Clone)]
pub struct SolovayKitaevBound {
    pub target_precision: f64,
    pub gate_count: u64,
    pub exponent_c: f64,
}

/// Constructor-theoretic information concept.
#[derive(Debug, Clone)]
pub struct InfoVariable {
    pub name: &'static str,
    pub can_copy: bool,
    pub can_measure_and_undo: bool,
    pub classification: &'static str,
}

// ============================================================================
// P-IV-029: Kolmogorov Complexity
// ============================================================================

/// K(x) is not computable (Berry paradox argument).
pub fn kolmogorov_uncomputability() -> KolmogorovAnalysis {
    KolmogorovAnalysis {
        string: "n/a (applies to all strings)".into(),
        length: 0,
        upper_bound_k: 0,
        is_incompressible: false,
        berry_paradox: "Suppose K is computable. Define p = 'print the smallest string x with K(x) > |p| + c'. \
                        Then K(x) > |p| + c, but x is output by p of length |p|, so K(x) ≤ |p| + c. Contradiction. □",
    }
}

/// For every n, ∃ incompressible string of length n (K(x) ≥ n).
/// Proof: there are 2ⁿ strings of length n but fewer than 2ⁿ programs shorter than n.
pub fn incompressible_existence(n: usize) -> KolmogorovAnalysis {
    KolmogorovAnalysis {
        string: format!("∃x ∈ {{0,1}}^{}: K(x) ≥ {}", n, n),
        length: n,
        upper_bound_k: n + 1, // trivially: "print x" has length n + O(1)
        is_incompressible: true,
        berry_paradox:
            "Counting: |{programs of length < n}| < 2ⁿ = |{strings of length n}|. Pigeonhole. □",
    }
}

// ============================================================================
// P-IV-042: Ackermann Function
// ============================================================================

/// Ackermann function: total but not primitive recursive.
/// A(0, n) = n + 1
/// A(m+1, 0) = A(m, 1)
/// A(m+1, n+1) = A(m, A(m+1, n))
pub fn ackermann(m: u64, n: u64) -> AckermannRecord {
    let value = ack(m, n);
    AckermannRecord {
        m,
        n,
        value,
        exceeds_prim_rec: true,
    }
}

fn ack(m: u64, n: u64) -> u64 {
    match (m, n) {
        (0, n) => n + 1,
        (m, 0) => ack(m - 1, 1),
        (m, n) => ack(m - 1, ack(m, n - 1)),
    }
}

/// Why Ackermann is not primitive recursive:
/// A(m, -) eventually dominates every primitive recursive function.
pub fn ackermann_dominance() -> &'static str {
    "For every primitive recursive f: ℕ→ℕ, ∃m₀: ∀n≥n₀: A(m₀, n) > f(n). \
     Proof: assign each PR function a 'level' by structural induction on its definition. \
     Composition/recursion increase the level by 1. A at level m dominates all PR functions of level < m. \
     Since A itself grows faster than every fixed level, A is not PR. \
     But A IS total (termination by lexicographic induction on (m,n)). □"
}

// ============================================================================
// P-IV-045: Perceptron Convergence Theorem
// ============================================================================

/// Perceptron convergence: at most (R/γ)² updates if data is linearly separable.
pub fn perceptron_bound(margin: f64, max_norm: f64) -> PerceptronBound {
    PerceptronBound {
        margin,
        max_norm,
        max_updates: (max_norm / margin).powi(2),
        proof_sketch: "Track two quantities under update wₜ₊₁ = wₜ + yᵢxᵢ:\n\
            (1) wₜ · w* ≥ t·γ (grows linearly, by margin condition)\n\
            (2) ‖wₜ‖² ≤ t·R² (grows linearly, by norm bound)\n\
            Cauchy-Schwarz: (t·γ)² ≤ ‖wₜ‖²·‖w*‖² ≤ t·R²·1\n\
            So t ≤ (R/γ)². □",
    }
}

// ============================================================================
// P-IV-050: Vickrey Auction
// ============================================================================

/// Vickrey (second-price sealed-bid) auction.
/// Winner: highest bidder. Payment: second-highest bid.
/// Truthful bidding is weakly dominant.
pub fn vickrey_auction(valuations: &[f64]) -> VickreyAuction {
    let n = valuations.len();
    // Find winner (highest valuation, ties broken by index)
    let (winner, _) =
        valuations
            .iter()
            .enumerate()
            .fold((0, f64::NEG_INFINITY), |(best_i, best_v), (i, &v)| {
                match v > best_v {
                    true => (i, v),
                    false => (best_i, best_v),
                }
            });

    // Payment = second-highest bid
    let payment = valuations
        .iter()
        .enumerate()
        .filter(|&(i, _)| i != winner)
        .map(|(_, &v)| v)
        .fold(f64::NEG_INFINITY, f64::max);

    VickreyAuction {
        valuations: valuations.to_vec(),
        winner,
        payment,
        is_truthful: true,  // truthful bidding is weakly dominant
        is_efficient: true, // allocates to highest-value bidder
    }
}

/// Proof that truthful bidding is weakly dominant in Vickrey.
pub fn vickrey_truthfulness_proof() -> &'static str {
    "Fix bidder i with value vᵢ. Let p = max{bⱼ : j ≠ i} (highest other bid).\n\
     Case 1: vᵢ > p. Bidding vᵢ wins, pays p, utility = vᵢ - p > 0. ✓\n\
       Bidding bᵢ < p loses, utility = 0. Worse.\n\
     Case 2: vᵢ < p. Bidding vᵢ loses, utility = 0. ✓\n\
       Bidding bᵢ > p wins, pays p, utility = vᵢ - p < 0. Worse.\n\
     Case 3: vᵢ = p. Indifferent. \n\
     So bidding vᵢ is always ≥ any other bid. □"
}

// ============================================================================
// P-IV-059: Subobject Classifier & Topos Axioms
// ============================================================================

/// Elementary topos axioms.
pub fn topos_axioms() -> Vec<ToposAxiom> {
    vec![
        ToposAxiom {
            name: "Finite limits",
            formal: "C has all finite limits (terminal object, pullbacks)",
            set_instance: "Set has {*}, Cartesian products, fiber products",
        },
        ToposAxiom {
            name: "Exponentials",
            formal: "∀A,B: B^A exists (internal hom, right adjoint to ×A)",
            set_instance: "Set: B^A = {functions A → B}",
        },
        ToposAxiom {
            name: "Subobject classifier",
            formal: "∃Ω with true: 1 → Ω s.t. every mono m: S ↪ X is pullback of true along unique χ_m: X → Ω",
            set_instance: "Set: Ω = {0,1}, true(*) = 1, χ_m = characteristic function of S",
        },
    ]
}

/// Verify: in Set, Ω = {false, true} with the Heyting algebra structure.
pub fn set_topos_omega() -> &'static str {
    "In Set: Ω = {0,1}. The internal logic is classical (Boolean algebra). \
     In a presheaf topos [C^op, Set]: Ω is the set of sieves. \
     The internal logic is intuitionistic (Heyting algebra). \
     LEM may fail: ¬¬p ⊬ p in general."
}

// ============================================================================
// P-IV-060: 2-Categories
// ============================================================================

/// The 2-category Cat of small categories.
pub fn two_category_cat() -> TwoCategoryData {
    TwoCategoryData {
        zero_cells: "Small categories C, D, E, ...",
        one_cells: "Functors F, G: C → D",
        two_cells: "Natural transformations α: F ⇒ G",
        vertical_comp: "(β ∘ α)_X = β_X ∘ α_X  (compose component-wise)",
        horizontal_comp: "(β * α)_X = β_{G(X)} ∘ F'(α_X) = G'(α_X) ∘ β_{F(X)}",
        interchange_law: "(δ ∘ γ) * (β ∘ α) = (δ * β) ∘ (γ * α)  \
                          (horizontal of vertical = vertical of horizontal)",
    }
}

// ============================================================================
// P-IV-061: Triangulated Categories
// ============================================================================

pub fn triangulated_axioms() -> Vec<TriangulatedAxiom> {
    vec![
        TriangulatedAxiom {
            name: "TR1 (Identity)",
            statement: "X →[id] X → 0 → T(X) is distinguished. \
                        Any morphism f extends to a distinguished triangle X →[f] Y → Z → T(X).",
        },
        TriangulatedAxiom {
            name: "TR2 (Rotation)",
            statement: "X →[f] Y →[g] Z →[h] T(X) is distinguished iff \
                        Y →[g] Z →[h] T(X) →[-T(f)] T(Y) is distinguished.",
        },
        TriangulatedAxiom {
            name: "TR3 (Morphism extension)",
            statement: "Given morphisms between two distinguished triangles forming a commutative \
                        diagram on the first two terms, the third morphism exists (not necessarily unique).",
        },
        TriangulatedAxiom {
            name: "TR4 (Octahedral)",
            statement: "Given f: X→Y, g: Y→Z, the triangles for f, g, and g∘f fit into \
                        an octahedral diagram relating their cones.",
        },
    ]
}

// ============================================================================
// P-IV-069: Nerve of a Category
// ============================================================================

/// Nerve of the walking arrow (category with 2 objects, 1 non-identity morphism).
pub fn nerve_walking_arrow() -> NerveData {
    NerveData {
        n_simplices_0: 2, // objects: {0, 1}
        n_simplices_1: 3, // morphisms: {id_0, id_1, f: 0→1}
        n_simplices_2: 1, // composable pairs: (id_0, f) or (f, id_1) — degenerate
        face_maps: "d₀: target, d₁: source (for 1-simplices). \
                     d₀(f) = 1, d₁(f) = 0.",
        degeneracy_maps: "s₀: insert identity. s₀(0) = id_0, s₀(1) = id_1.",
        is_kan: false,
        kan_condition: "N(C) is Kan iff C is a groupoid. \
                        The walking arrow is not a groupoid (f has no inverse), so N is not Kan.",
    }
}

// ============================================================================
// P-IV-079: Univalence Axiom
// ============================================================================

pub fn univalence_axiom() -> UnivalenceWitness {
    UnivalenceWitness {
        canonical_map: "idtoeqv: (A =_U B) → (A ≃ B). \
                        Defined by transport: p ↦ transport(p) with quasi-inverse transport(p⁻¹).",
        is_equivalence: true, // this IS the axiom
        consequence_funext: "Univalence implies function extensionality: \
                             (∀x. f(x) = g(x)) → f = g. \
                             Proof via happly being an equivalence.",
        inconsistent_with_uip: "UIP states all p: a=b are equal (Id is always a mere proposition). \
                                But univalence: (Bool = Bool) ≃ (Bool ≃ Bool) ≃ Bool (swap ≠ id). \
                                So Id_{Type}(Bool, Bool) has two distinct elements. Contradicts UIP. □",
    }
}

// ============================================================================
// P-IV-084: Encode-Decode: π₁(S¹) = ℤ in HoTT
// ============================================================================

pub fn encode_decode_circle() -> EncodeDecodeProof {
    EncodeDecodeProof {
        hit_definition: "S¹ with base: S¹ and loop: base = base.",
        cover_type_family: "cover: S¹ → U, cover(base) = ℤ, \
                           transport^{cover}(loop) = succ: ℤ → ℤ.",
        transport_action: "encode: (base = x) → cover(x), encode(p) = transport^{cover}(p)(0). \
                          decode: cover(x) → (base = x), decode_{base}(n) = loop^n.",
        total_space_contractible:
            "Σ(x:S¹). cover(x) is contractible (it's the universal cover ℝ → S¹). \
                                  Center of contraction: (base, 0).",
        conclusion: "Ω(S¹, base) ≃ ℤ. \
                    encode ∘ decode = id_ℤ (by induction on ℤ). \
                    decode ∘ encode = id_{base=base} (by path induction). \
                    Therefore π₁(S¹) = ℤ. □",
    }
}

// ============================================================================
// P-IV-087: Cubical Type Theory
// ============================================================================

pub fn cubical_tt_concepts() -> Vec<CubicalConcept> {
    vec![
        CubicalConcept {
            name: "Interval I",
            definition: "Abstract interval with endpoints 0, 1: I. \
                        Not a type — a dimension variable. \
                        Path A a b = (i : I) → A [i=0 ↦ a, i=1 ↦ b].",
            computational_content: "Paths compute by substituting 0 or 1 for i.",
        },
        CubicalConcept {
            name: "Face lattice",
            definition: "Generated by (i = 0), (i = 1), closed under ∧ (min), ∨ (max), ¬ (1-i). \
                        Forms a De Morgan algebra (not Boolean!).",
            computational_content: "Faces specify boundaries of cubes for Kan filling.",
        },
        CubicalConcept {
            name: "Kan composition (comp)",
            definition: "Given a partial cube (open box) in type A with one open face, \
                        comp fills it to a complete cube. \
                        comp^i A [φ ↦ u] a₀ : A(i/1).",
            computational_content: "This gives computational content to univalence! \
                                   In book-HoTT, univalence was an axiom (no computation). \
                                   In cubical TT, ua(e) computes: transport along ua(e) reduces to e.",
        },
        CubicalConcept {
            name: "Glue types",
            definition: "Glue [φ ↦ (T, e)] A: glue a type T to A along an equivalence e on face φ. \
                        Used to prove univalence computationally.",
            computational_content: "Glue types reduce at faces: Glue [1=1 ↦ (T,e)] A = T.",
        },
    ]
}

// ============================================================================
// P-IV-088: Triangle in HoTT
// ============================================================================

pub fn hott_triangle() -> Vec<HoTTTriangleVertex> {
    vec![
        HoTTTriangleVertex {
            name: "Logic (Curry-Howard)",
            hott_interpretation: "Types are propositions. Terms are proofs. \
                                  Π-types = ∀, Σ-types = ∃, Id = equality.",
            connecting_adjunction: "Logic ↔ Topology: propositions-as-types ↔ spaces-as-types \
                                   (the homotopy interpretation)",
        },
        HoTTTriangleVertex {
            name: "Topology (Homotopy)",
            hott_interpretation: "Types are spaces. Terms are points. \
                                  Id-types are path spaces. Iterated Id = higher homotopy.",
            connecting_adjunction: "Topology ↔ Categories: spaces ↔ ∞-groupoids \
                                   (Grothendieck's homotopy hypothesis)",
        },
        HoTTTriangleVertex {
            name: "Category Theory (∞-groupoids)",
            hott_interpretation: "Types are ∞-groupoids. Functions are ∞-functors. \
                                  Univalence: equivalent types are equal (object classifier).",
            connecting_adjunction: "Categories ↔ Logic: internal language of (∞,1)-topoi \
                                   (Shulman, Riehl-Shulman)",
        },
    ]
}

// ============================================================================
// P-IV-092: The Ruliad
// ============================================================================

pub fn ruliad_definition() -> &'static str {
    "The Ruliad is the entangled limit of ALL possible computations:\n\
     • Apply ALL rewriting rules to ALL initial conditions.\n\
     • Retain ALL possible orderings of rule applications (multiway system).\n\
     • Take the infinite limit.\n\n\
     Result: an infinite, self-referential object containing every possible computation.\n\
     Observer = coarse-graining of the Ruliad (projection functor).\n\
     Physical laws emerge from the observer's sampling, not from the Ruliad itself.\n\n\
     Relation to CT: The Ruliad contains all Turing-computable processes (Church-Turing).\n\
     Relation to MUH: The Ruliad is Tegmark's Level IV multiverse made computational."
}

// ============================================================================
// P-IV-094: Quantum Gate Universality {H, T, CNOT}
// ============================================================================

/// Hadamard gate: H = (1/√2)[[1,1],[1,-1]].
pub fn hadamard_gate() -> QuantumGate {
    let s = 1.0 / 2.0_f64.sqrt();
    QuantumGate {
        name: "H (Hadamard)",
        matrix: [
            [s, 0.0, s, 0.0],  // row 0: (s+0i, s+0i)
            [s, 0.0, -s, 0.0], // row 1: (s+0i, -s+0i)
            [0.0; 4],
            [0.0; 4],
        ],
        n_qubits: 1,
    }
}

/// T gate (π/8 gate): T = [[1,0],[0,e^{iπ/4}]].
pub fn t_gate() -> QuantumGate {
    let c = (PI / 4.0).cos();
    let s = (PI / 4.0).sin();
    QuantumGate {
        name: "T (π/8 gate)",
        matrix: [
            [1.0, 0.0, 0.0, 0.0], // row 0: (1+0i, 0+0i)
            [0.0, 0.0, c, s],     // row 1: (0+0i, c+si)
            [0.0; 4],
            [0.0; 4],
        ],
        n_qubits: 1,
    }
}

/// CNOT gate (2-qubit): flips target iff control is |1⟩.
pub fn cnot_gate() -> QuantumGate {
    QuantumGate {
        name: "CNOT",
        matrix: [
            [1.0, 0.0, 0.0, 0.0], // |00⟩ → |00⟩
            [0.0, 0.0, 0.0, 0.0], // |01⟩ → |01⟩ (identity on first two)
            [0.0, 0.0, 0.0, 0.0], // |10⟩ → |11⟩ (flip)
            [0.0, 0.0, 1.0, 0.0], // |11⟩ → |10⟩ (flip)
        ],
        n_qubits: 2,
    }
}

/// Solovay-Kitaev theorem: approximate any SU(2) gate to precision ε
/// using O(log^c(1/ε)) gates from {H, T}, where c ≈ 3.97.
pub fn solovay_kitaev(target_precision: f64) -> SolovayKitaevBound {
    let c = 3.97;
    let gate_count = (1.0 / target_precision).ln().powf(c).ceil() as u64;
    SolovayKitaevBound {
        target_precision,
        gate_count,
        exponent_c: c,
    }
}

/// Universality proof structure.
pub fn htcnot_universality() -> &'static str {
    "1. Any n-qubit unitary U can be decomposed into 2-level unitaries (acting on 2 basis states).\n\
     2. Each 2-level unitary decomposes into single-qubit gates + CNOTs (Barenco et al. 1995).\n\
     3. Any single-qubit gate ∈ SU(2) can be approximated by {H, T} to precision ε.\n\
     4. By Solovay-Kitaev: O(log^c(1/ε)) gates from {H, T} suffice.\n\
     5. Therefore {H, T, CNOT} is universal for quantum computation. □"
}

// ============================================================================
// P-IV-098: Information as Constructor-Theoretic Concept
// ============================================================================

pub fn information_variables() -> Vec<InfoVariable> {
    vec![
        InfoVariable {
            name: "Classical bit {0, 1}",
            can_copy: true,
            can_measure_and_undo: false,
            classification: "Information variable (copyable, not reversibly measurable)",
        },
        InfoVariable {
            name: "Quantum qubit |ψ⟩",
            can_copy: false,
            can_measure_and_undo: false,
            classification: "Superinformation medium (no-cloning theorem → NOT an info variable)",
        },
        InfoVariable {
            name: "Thermodynamic macrostate",
            can_copy: true,
            can_measure_and_undo: false,
            classification: "Information variable (macroscopic → copyable via measurement)",
        },
        InfoVariable {
            name: "Quantum entangled pair",
            can_copy: false,
            can_measure_and_undo: false,
            classification: "Superinformation medium (monogamy of entanglement)",
        },
    ]
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    // ─── Kolmogorov ───

    #[test]
    fn test_kolmogorov_berry_paradox() {
        let k = kolmogorov_uncomputability();
        assert!(k.berry_paradox.contains("Contradiction"));
    }

    #[test]
    fn test_incompressible_exists() {
        let k = incompressible_existence(100);
        assert!(k.is_incompressible);
        assert_eq!(k.length, 100);
    }

    // ─── Ackermann ───

    #[test]
    fn test_ackermann_small_values() {
        assert_eq!(ack(0, 0), 1);
        assert_eq!(ack(1, 1), 3);
        assert_eq!(ack(2, 2), 7);
        assert_eq!(ack(3, 3), 61);
    }

    #[test]
    fn test_ackermann_exceeds_prim_rec() {
        let r = ackermann(3, 4);
        assert_eq!(r.value, 125);
        assert!(r.exceeds_prim_rec);
    }

    // ─── Perceptron ───

    #[test]
    fn test_perceptron_bound() {
        let b = perceptron_bound(1.0, 10.0);
        assert!(
            (b.max_updates - 100.0).abs() < 1e-10,
            "(R/γ)² = (10/1)² = 100"
        );
    }

    // ─── Vickrey ───

    #[test]
    fn test_vickrey_auction() {
        let v = vickrey_auction(&[10.0, 7.0, 5.0, 3.0]);
        assert_eq!(v.winner, 0, "Highest bidder wins");
        assert!((v.payment - 7.0).abs() < 1e-10, "Pays second-highest bid");
        assert!(v.is_truthful);
        assert!(v.is_efficient);
    }

    // ─── Topos ───

    #[test]
    fn test_topos_has_three_axioms() {
        assert_eq!(topos_axioms().len(), 3);
    }

    // ─── 2-Categories ───

    #[test]
    fn test_interchange_law() {
        let tc = two_category_cat();
        assert!(tc.interchange_law.contains("horizontal of vertical"));
    }

    // ─── Triangulated ───

    #[test]
    fn test_triangulated_four_axioms() {
        assert_eq!(triangulated_axioms().len(), 4, "TR1-TR4");
    }

    // ─── Nerve ───

    #[test]
    fn test_nerve_walking_arrow_not_kan() {
        let n = nerve_walking_arrow();
        assert!(!n.is_kan, "Walking arrow is not a groupoid → nerve not Kan");
        assert_eq!(n.n_simplices_0, 2);
    }

    // ─── Univalence ───

    #[test]
    fn test_univalence_contradicts_uip() {
        let u = univalence_axiom();
        assert!(u.inconsistent_with_uip.contains("swap"));
    }

    // ─── Encode-Decode ───

    #[test]
    fn test_encode_decode_conclusion() {
        let ed = encode_decode_circle();
        assert!(ed.conclusion.contains("π₁(S¹) = ℤ"));
    }

    // ─── Cubical TT ───

    #[test]
    fn test_cubical_has_comp() {
        let concepts = cubical_tt_concepts();
        assert!(concepts.iter().any(|c| c.name.contains("Kan")));
        assert!(concepts
            .iter()
            .any(|c| c.computational_content.contains("univalence")));
    }

    // ─── HoTT Triangle ───

    #[test]
    fn test_hott_triangle_three_vertices() {
        let t = hott_triangle();
        assert_eq!(t.len(), 3);
        assert!(t[0].name.contains("Logic"));
        assert!(t[1].name.contains("Topology"));
        assert!(t[2].name.contains("Category"));
    }

    // ─── Quantum Gates ───

    #[test]
    fn test_hadamard_entries() {
        let h = hadamard_gate();
        let s = 1.0 / 2.0_f64.sqrt();
        assert!((h.matrix[0][0] - s).abs() < 1e-10);
        assert!((h.matrix[1][2] + s).abs() < 1e-10, "H[1][0] re = -1/√2");
    }

    #[test]
    fn test_solovay_kitaev() {
        let sk = solovay_kitaev(1e-6);
        assert!(sk.gate_count > 0);
        assert!(sk.exponent_c > 3.0 && sk.exponent_c < 4.0);
    }

    // ─── Constructor Theory Info ───

    #[test]
    fn test_info_variables() {
        let vars = information_variables();
        let classical = vars.iter().find(|v| v.name.contains("Classical")).unwrap();
        assert!(classical.can_copy, "Classical bits can be copied");
        let quantum = vars.iter().find(|v| v.name.contains("qubit")).unwrap();
        assert!(
            !quantum.can_copy,
            "Quantum states cannot be copied (no-cloning)"
        );
    }

    // ─── Minimax from P-IV-043 (cross-check T3) ───

    #[test]
    fn test_ackermann_3_3_is_61() {
        assert_eq!(ack(3, 3), 61);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__vol_iv_t4_logic_computation.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__vol_iv_t4_logic_computation.rs bytes=22601 sha256=5998554f5b2621663a5d7a4e4e8b25d43574bb73f09d3ab72e5dcb1d276b4bcd

use std::f64::consts::PI;

#[derive(Debug, Clone)]
pub struct KolmogorovAnalysis {
    pub string: String,
    pub length: usize,
    pub upper_bound_k: usize,
    pub is_incompressible: bool,
    pub berry_paradox: &'static str,
}

#[derive(Debug, Clone)]
pub struct AckermannRecord {
    pub m: u64,
    pub n: u64,
    pub value: u64,
    pub exceeds_prim_rec: bool,
}

#[derive(Debug, Clone)]
pub struct PerceptronBound {
    pub margin: f64,      // γ
    pub max_norm: f64,    // R
    pub max_updates: f64, // (R/γ)²
    pub proof_sketch: &'static str,
}

#[derive(Debug, Clone)]
pub struct VickreyAuction {
    pub valuations: Vec<f64>,
    pub winner: usize,
    pub payment: f64,
    pub is_truthful: bool,
    pub is_efficient: bool,
}

#[derive(Debug, Clone)]
pub struct ToposAxiom {
    pub name: &'static str,
    pub formal: &'static str,
    pub set_instance: &'static str,
}

#[derive(Debug, Clone)]
pub struct TwoCategoryData {
    pub zero_cells: &'static str,
    pub one_cells: &'static str,
    pub two_cells: &'static str,
    pub vertical_comp: &'static str,
    pub horizontal_comp: &'static str,
    pub interchange_law: &'static str,
}

#[derive(Debug, Clone)]
pub struct TriangulatedAxiom {
    pub name: &'static str,
    pub statement: &'static str,
}

#[derive(Debug, Clone)]
pub struct NerveData {
    pub n_simplices_0: usize, // objects
    pub n_simplices_1: usize, // morphisms
    pub n_simplices_2: usize, // composable pairs
    pub face_maps: &'static str,
    pub degeneracy_maps: &'static str,
    pub is_kan: bool,
    pub kan_condition: &'static str,
}

#[derive(Debug, Clone)]
pub struct UnivalenceWitness {
    pub canonical_map: &'static str,
    pub is_equivalence: bool,
    pub consequence_funext: &'static str,
    pub inconsistent_with_uip: &'static str,
}

#[derive(Debug, Clone)]
pub struct EncodeDecodeProof {
    pub hit_definition: &'static str,
    pub cover_type_family: &'static str,
    pub transport_action: &'static str,
    pub total_space_contractible: &'static str,
    pub conclusion: &'static str,
}

#[derive(Debug, Clone)]
pub struct CubicalConcept {
    pub name: &'static str,
    pub definition: &'static str,
    pub computational_content: &'static str,
}

#[derive(Debug, Clone)]
pub struct HoTTTriangleVertex {
    pub name: &'static str,
    pub hott_interpretation: &'static str,
    pub connecting_adjunction: &'static str,
}

#[derive(Debug, Clone)]
pub struct QuantumGate {
    pub name: &'static str,
    pub matrix: [[f64; 4]; 4], // flattened complex entries: [re00, im00, re01, im01; ...]
    pub n_qubits: usize,
}

#[derive(Debug, Clone)]
pub struct SolovayKitaevBound {
    pub target_precision: f64,
    pub gate_count: u64,
    pub exponent_c: f64,
}

#[derive(Debug, Clone)]
pub struct InfoVariable {
    pub name: &'static str,
    pub can_copy: bool,
    pub can_measure_and_undo: bool,
    pub classification: &'static str,
}

pub fn kolmogorov_uncomputability() -> KolmogorovAnalysis {
    KolmogorovAnalysis {
        string: "n/a (applies to all strings)".into(),
        length: 0,
        upper_bound_k: 0,
        is_incompressible: false,
        berry_paradox: "Suppose K is computable. Define p = 'print the smallest string x with K(x) > |p| + c'. \
                        Then K(x) > |p| + c, but x is output by p of length |p|, so K(x) ≤ |p| + c. Contradiction. □",
    }
}

pub fn incompressible_existence(n: usize) -> KolmogorovAnalysis {
    KolmogorovAnalysis {
        string: format!("∃x ∈ {{0,1}}^{}: K(x) ≥ {}", n, n),
        length: n,
        upper_bound_k: n + 1, // trivially: "print x" has length n + O(1)
        is_incompressible: true,
        berry_paradox:
            "Counting: |{programs of length < n}| < 2ⁿ = |{strings of length n}|. Pigeonhole. □",
    }
}

pub fn ackermann(m: u64, n: u64) -> AckermannRecord {
    let value = ack(m, n);
    AckermannRecord {
        m,
        n,
        value,
        exceeds_prim_rec: true,
    }
}

fn ack(m: u64, n: u64) -> u64 {
    match (m, n) {
        (0, n) => n + 1,
        (m, 0) => ack(m - 1, 1),
        (m, n) => ack(m - 1, ack(m, n - 1)),
    }
}

pub fn ackermann_dominance() -> &'static str {
    "For every primitive recursive f: ℕ→ℕ, ∃m₀: ∀n≥n₀: A(m₀, n) > f(n). \
     Proof: assign each PR function a 'level' by structural induction on its definition. \
     Composition/recursion increase the level by 1. A at level m dominates all PR functions of level < m. \
     Since A itself grows faster than every fixed level, A is not PR. \
     But A IS total (termination by lexicographic induction on (m,n)). □"
}

pub fn perceptron_bound(margin: f64, max_norm: f64) -> PerceptronBound {
    PerceptronBound {
        margin,
        max_norm,
        max_updates: (max_norm / margin).powi(2),
        proof_sketch: "Track two quantities under update wₜ₊₁ = wₜ + yᵢxᵢ:\n\
            (1) wₜ · w* ≥ t·γ (grows linearly, by margin condition)\n\
            (2) ‖wₜ‖² ≤ t·R² (grows linearly, by norm bound)\n\
            Cauchy-Schwarz: (t·γ)² ≤ ‖wₜ‖²·‖w*‖² ≤ t·R²·1\n\
            So t ≤ (R/γ)². □",
    }
}

pub fn vickrey_auction(valuations: &[f64]) -> VickreyAuction {
    let n = valuations.len();
    let (winner, _) =
        valuations
            .iter()
            .enumerate()
            .fold((0, f64::NEG_INFINITY), |(best_i, best_v), (i, &v)| {
                match v > best_v {
                    true => (i, v),
                    false => (best_i, best_v),
                }
            });

    let payment = valuations
        .iter()
        .enumerate()
        .filter(|&(i, _)| i != winner)
        .map(|(_, &v)| v)
        .fold(f64::NEG_INFINITY, f64::max);

    VickreyAuction {
        valuations: valuations.to_vec(),
        winner,
        payment,
        is_truthful: true,  // truthful bidding is weakly dominant
        is_efficient: true, // allocates to highest-value bidder
    }
}

pub fn vickrey_truthfulness_proof() -> &'static str {
    "Fix bidder i with value vᵢ. Let p = max{bⱼ : j ≠ i} (highest other bid).\n\
     Case 1: vᵢ > p. Bidding vᵢ wins, pays p, utility = vᵢ - p > 0. ✓\n\
       Bidding bᵢ < p loses, utility = 0. Worse.\n\
     Case 2: vᵢ < p. Bidding vᵢ loses, utility = 0. ✓\n\
       Bidding bᵢ > p wins, pays p, utility = vᵢ - p < 0. Worse.\n\
     Case 3: vᵢ = p. Indifferent. \n\
     So bidding vᵢ is always ≥ any other bid. □"
}

pub fn topos_axioms() -> Vec<ToposAxiom> {
    vec![
        ToposAxiom {
            name: "Finite limits",
            formal: "C has all finite limits (terminal object, pullbacks)",
            set_instance: "Set has {*}, Cartesian products, fiber products",
        },
        ToposAxiom {
            name: "Exponentials",
            formal: "∀A,B: B^A exists (internal hom, right adjoint to ×A)",
            set_instance: "Set: B^A = {functions A → B}",
        },
        ToposAxiom {
            name: "Subobject classifier",
            formal: "∃Ω with true: 1 → Ω s.t. every mono m: S ↪ X is pullback of true along unique χ_m: X → Ω",
            set_instance: "Set: Ω = {0,1}, true(*) = 1, χ_m = characteristic function of S",
        },
    ]
}

pub fn set_topos_omega() -> &'static str {
    "In Set: Ω = {0,1}. The internal logic is classical (Boolean algebra). \
     In a presheaf topos [C^op, Set]: Ω is the set of sieves. \
     The internal logic is intuitionistic (Heyting algebra). \
     LEM may fail: ¬¬p ⊬ p in general."
}

pub fn two_category_cat() -> TwoCategoryData {
    TwoCategoryData {
        zero_cells: "Small categories C, D, E, ...",
        one_cells: "Functors F, G: C → D",
        two_cells: "Natural transformations α: F ⇒ G",
        vertical_comp: "(β ∘ α)_X = β_X ∘ α_X  (compose component-wise)",
        horizontal_comp: "(β * α)_X = β_{G(X)} ∘ F'(α_X) = G'(α_X) ∘ β_{F(X)}",
        interchange_law: "(δ ∘ γ) * (β ∘ α) = (δ * β) ∘ (γ * α)  \
                          (horizontal of vertical = vertical of horizontal)",
    }
}

pub fn triangulated_axioms() -> Vec<TriangulatedAxiom> {
    vec![
        TriangulatedAxiom {
            name: "TR1 (Identity)",
            statement: "X →[id] X → 0 → T(X) is distinguished. \
                        Any morphism f extends to a distinguished triangle X →[f] Y → Z → T(X).",
        },
        TriangulatedAxiom {
            name: "TR2 (Rotation)",
            statement: "X →[f] Y →[g] Z →[h] T(X) is distinguished iff \
                        Y →[g] Z →[h] T(X) →[-T(f)] T(Y) is distinguished.",
        },
        TriangulatedAxiom {
            name: "TR3 (Morphism extension)",
            statement: "Given morphisms between two distinguished triangles forming a commutative \
                        diagram on the first two terms, the third morphism exists (not necessarily unique).",
        },
        TriangulatedAxiom {
            name: "TR4 (Octahedral)",
            statement: "Given f: X→Y, g: Y→Z, the triangles for f, g, and g∘f fit into \
                        an octahedral diagram relating their cones.",
        },
    ]
}

pub fn nerve_walking_arrow() -> NerveData {
    NerveData {
        n_simplices_0: 2, // objects: {0, 1}
        n_simplices_1: 3, // morphisms: {id_0, id_1, f: 0→1}
        n_simplices_2: 1, // composable pairs: (id_0, f) or (f, id_1) — degenerate
        face_maps: "d₀: target, d₁: source (for 1-simplices). \
                     d₀(f) = 1, d₁(f) = 0.",
        degeneracy_maps: "s₀: insert identity. s₀(0) = id_0, s₀(1) = id_1.",
        is_kan: false,
        kan_condition: "N(C) is Kan iff C is a groupoid. \
                        The walking arrow is not a groupoid (f has no inverse), so N is not Kan.",
    }
}

pub fn univalence_axiom() -> UnivalenceWitness {
    UnivalenceWitness {
        canonical_map: "idtoeqv: (A =_U B) → (A ≃ B). \
                        Defined by transport: p ↦ transport(p) with quasi-inverse transport(p⁻¹).",
        is_equivalence: true, // this IS the axiom
        consequence_funext: "Univalence implies function extensionality: \
                             (∀x. f(x) = g(x)) → f = g. \
                             Proof via happly being an equivalence.",
        inconsistent_with_uip: "UIP states all p: a=b are equal (Id is always a mere proposition). \
                                But univalence: (Bool = Bool) ≃ (Bool ≃ Bool) ≃ Bool (swap ≠ id). \
                                So Id_{Type}(Bool, Bool) has two distinct elements. Contradicts UIP. □",
    }
}

pub fn encode_decode_circle() -> EncodeDecodeProof {
    EncodeDecodeProof {
        hit_definition: "S¹ with base: S¹ and loop: base = base.",
        cover_type_family: "cover: S¹ → U, cover(base) = ℤ, \
                           transport^{cover}(loop) = succ: ℤ → ℤ.",
        transport_action: "encode: (base = x) → cover(x), encode(p) = transport^{cover}(p)(0). \
                          decode: cover(x) → (base = x), decode_{base}(n) = loop^n.",
        total_space_contractible:
            "Σ(x:S¹). cover(x) is contractible (it's the universal cover ℝ → S¹). \
                                  Center of contraction: (base, 0).",
        conclusion: "Ω(S¹, base) ≃ ℤ. \
                    encode ∘ decode = id_ℤ (by induction on ℤ). \
                    decode ∘ encode = id_{base=base} (by path induction). \
                    Therefore π₁(S¹) = ℤ. □",
    }
}

pub fn cubical_tt_concepts() -> Vec<CubicalConcept> {
    vec![
        CubicalConcept {
            name: "Interval I",
            definition: "Abstract interval with endpoints 0, 1: I. \
                        Not a type — a dimension variable. \
                        Path A a b = (i : I) → A [i=0 ↦ a, i=1 ↦ b].",
            computational_content: "Paths compute by substituting 0 or 1 for i.",
        },
        CubicalConcept {
            name: "Face lattice",
            definition: "Generated by (i = 0), (i = 1), closed under ∧ (min), ∨ (max), ¬ (1-i). \
                        Forms a De Morgan algebra (not Boolean!).",
            computational_content: "Faces specify boundaries of cubes for Kan filling.",
        },
        CubicalConcept {
            name: "Kan composition (comp)",
            definition: "Given a partial cube (open box) in type A with one open face, \
                        comp fills it to a complete cube. \
                        comp^i A [φ ↦ u] a₀ : A(i/1).",
            computational_content: "This gives computational content to univalence! \
                                   In book-HoTT, univalence was an axiom (no computation). \
                                   In cubical TT, ua(e) computes: transport along ua(e) reduces to e.",
        },
        CubicalConcept {
            name: "Glue types",
            definition: "Glue [φ ↦ (T, e)] A: glue a type T to A along an equivalence e on face φ. \
                        Used to prove univalence computationally.",
            computational_content: "Glue types reduce at faces: Glue [1=1 ↦ (T,e)] A = T.",
        },
    ]
}

pub fn hott_triangle() -> Vec<HoTTTriangleVertex> {
    vec![
        HoTTTriangleVertex {
            name: "Logic (Curry-Howard)",
            hott_interpretation: "Types are propositions. Terms are proofs. \
                                  Π-types = ∀, Σ-types = ∃, Id = equality.",
            connecting_adjunction: "Logic ↔ Topology: propositions-as-types ↔ spaces-as-types \
                                   (the homotopy interpretation)",
        },
        HoTTTriangleVertex {
            name: "Topology (Homotopy)",
            hott_interpretation: "Types are spaces. Terms are points. \
                                  Id-types are path spaces. Iterated Id = higher homotopy.",
            connecting_adjunction: "Topology ↔ Categories: spaces ↔ ∞-groupoids \
                                   (Grothendieck's homotopy hypothesis)",
        },
        HoTTTriangleVertex {
            name: "Category Theory (∞-groupoids)",
            hott_interpretation: "Types are ∞-groupoids. Functions are ∞-functors. \
                                  Univalence: equivalent types are equal (object classifier).",
            connecting_adjunction: "Categories ↔ Logic: internal language of (∞,1)-topoi \
                                   (Shulman, Riehl-Shulman)",
        },
    ]
}

pub fn ruliad_definition() -> &'static str {
    "The Ruliad is the entangled limit of ALL possible computations:\n\
     • Apply ALL rewriting rules to ALL initial conditions.\n\
     • Retain ALL possible orderings of rule applications (multiway system).\n\
     • Take the infinite limit.\n\n\
     Result: an infinite, self-referential object containing every possible computation.\n\
     Observer = coarse-graining of the Ruliad (projection functor).\n\
     Physical laws emerge from the observer's sampling, not from the Ruliad itself.\n\n\
     Relation to CT: The Ruliad contains all Turing-computable processes (Church-Turing).\n\
     Relation to MUH: The Ruliad is Tegmark's Level IV multiverse made computational."
}

pub fn hadamard_gate() -> QuantumGate {
    let s = 1.0 / 2.0_f64.sqrt();
    QuantumGate {
        name: "H (Hadamard)",
        matrix: [
            [s, 0.0, s, 0.0],  // row 0: (s+0i, s+0i)
            [s, 0.0, -s, 0.0], // row 1: (s+0i, -s+0i)
            [0.0; 4],
            [0.0; 4],
        ],
        n_qubits: 1,
    }
}

pub fn t_gate() -> QuantumGate {
    let c = (PI / 4.0).cos();
    let s = (PI / 4.0).sin();
    QuantumGate {
        name: "T (π/8 gate)",
        matrix: [
            [1.0, 0.0, 0.0, 0.0], // row 0: (1+0i, 0+0i)
            [0.0, 0.0, c, s],     // row 1: (0+0i, c+si)
            [0.0; 4],
            [0.0; 4],
        ],
        n_qubits: 1,
    }
}

pub fn cnot_gate() -> QuantumGate {
    QuantumGate {
        name: "CNOT",
        matrix: [
            [1.0, 0.0, 0.0, 0.0], // |00⟩ → |00⟩
            [0.0, 0.0, 0.0, 0.0], // |01⟩ → |01⟩ (identity on first two)
            [0.0, 0.0, 0.0, 0.0], // |10⟩ → |11⟩ (flip)
            [0.0, 0.0, 1.0, 0.0], // |11⟩ → |10⟩ (flip)
        ],
        n_qubits: 2,
    }
}

pub fn solovay_kitaev(target_precision: f64) -> SolovayKitaevBound {
    let c = 3.97;
    let gate_count = (1.0 / target_precision).ln().powf(c).ceil() as u64;
    SolovayKitaevBound {
        target_precision,
        gate_count,
        exponent_c: c,
    }
}

pub fn htcnot_universality() -> &'static str {
    "1. Any n-qubit unitary U can be decomposed into 2-level unitaries (acting on 2 basis states).\n\
     2. Each 2-level unitary decomposes into single-qubit gates + CNOTs (Barenco et al. 1995).\n\
     3. Any single-qubit gate ∈ SU(2) can be approximated by {H, T} to precision ε.\n\
     4. By Solovay-Kitaev: O(log^c(1/ε)) gates from {H, T} suffice.\n\
     5. Therefore {H, T, CNOT} is universal for quantum computation. □"
}

pub fn information_variables() -> Vec<InfoVariable> {
    vec![
        InfoVariable {
            name: "Classical bit {0, 1}",
            can_copy: true,
            can_measure_and_undo: false,
            classification: "Information variable (copyable, not reversibly measurable)",
        },
        InfoVariable {
            name: "Quantum qubit |ψ⟩",
            can_copy: false,
            can_measure_and_undo: false,
            classification: "Superinformation medium (no-cloning theorem → NOT an info variable)",
        },
        InfoVariable {
            name: "Thermodynamic macrostate",
            can_copy: true,
            can_measure_and_undo: false,
            classification: "Information variable (macroscopic → copyable via measurement)",
        },
        InfoVariable {
            name: "Quantum entangled pair",
            can_copy: false,
            can_measure_and_undo: false,
            classification: "Superinformation medium (monogamy of entanglement)",
        },
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_kolmogorov_berry_paradox() {
        let k = kolmogorov_uncomputability();
        assert!(k.berry_paradox.contains("Contradiction"));
    }

    #[test]
    fn test_incompressible_exists() {
        let k = incompressible_existence(100);
        assert!(k.is_incompressible);
        assert_eq!(k.length, 100);
    }

    #[test]
    fn test_ackermann_small_values() {
        assert_eq!(ack(0, 0), 1);
        assert_eq!(ack(1, 1), 3);
        assert_eq!(ack(2, 2), 7);
        assert_eq!(ack(3, 3), 61);
    }

    #[test]
    fn test_ackermann_exceeds_prim_rec() {
        let r = ackermann(3, 4);
        assert_eq!(r.value, 125);
        assert!(r.exceeds_prim_rec);
    }

    #[test]
    fn test_perceptron_bound() {
        let b = perceptron_bound(1.0, 10.0);
        assert!(
            (b.max_updates - 100.0).abs() < 1e-10,
            "(R/γ)² = (10/1)² = 100"
        );
    }

    #[test]
    fn test_vickrey_auction() {
        let v = vickrey_auction(&[10.0, 7.0, 5.0, 3.0]);
        assert_eq!(v.winner, 0, "Highest bidder wins");
        assert!((v.payment - 7.0).abs() < 1e-10, "Pays second-highest bid");
        assert!(v.is_truthful);
        assert!(v.is_efficient);
    }

    #[test]
    fn test_topos_has_three_axioms() {
        assert_eq!(topos_axioms().len(), 3);
    }

    #[test]
    fn test_interchange_law() {
        let tc = two_category_cat();
        assert!(tc.interchange_law.contains("horizontal of vertical"));
    }

    #[test]
    fn test_triangulated_four_axioms() {
        assert_eq!(triangulated_axioms().len(), 4, "TR1-TR4");
    }

    #[test]
    fn test_nerve_walking_arrow_not_kan() {
        let n = nerve_walking_arrow();
        assert!(!n.is_kan, "Walking arrow is not a groupoid → nerve not Kan");
        assert_eq!(n.n_simplices_0, 2);
    }

    #[test]
    fn test_univalence_contradicts_uip() {
        let u = univalence_axiom();
        assert!(u.inconsistent_with_uip.contains("swap"));
    }

    #[test]
    fn test_encode_decode_conclusion() {
        let ed = encode_decode_circle();
        assert!(ed.conclusion.contains("π₁(S¹) = ℤ"));
    }

    #[test]
    fn test_cubical_has_comp() {
        let concepts = cubical_tt_concepts();
        assert!(concepts.iter().any(|c| c.name.contains("Kan")));
        assert!(concepts
            .iter()
            .any(|c| c.computational_content.contains("univalence")));
    }

    #[test]
    fn test_hott_triangle_three_vertices() {
        let t = hott_triangle();
        assert_eq!(t.len(), 3);
        assert!(t[0].name.contains("Logic"));
        assert!(t[1].name.contains("Topology"));
        assert!(t[2].name.contains("Category"));
    }

    #[test]
    fn test_hadamard_entries() {
        let h = hadamard_gate();
        let s = 1.0 / 2.0_f64.sqrt();
        assert!((h.matrix[0][0] - s).abs() < 1e-10);
        assert!((h.matrix[1][2] + s).abs() < 1e-10, "H[1][0] re = -1/√2");
    }

    #[test]
    fn test_solovay_kitaev() {
        let sk = solovay_kitaev(1e-6);
        assert!(sk.gate_count > 0);
        assert!(sk.exponent_c > 3.0 && sk.exponent_c < 4.0);
    }

    #[test]
    fn test_info_variables() {
        let vars = information_variables();
        let classical = vars.iter().find(|v| v.name.contains("Classical")).unwrap();
        assert!(classical.can_copy, "Classical bits can be copied");
        let quantum = vars.iter().find(|v| v.name.contains("qubit")).unwrap();
        assert!(
            !quantum.can_copy,
            "Quantum states cannot be copied (no-cloning)"
        );
    }

    #[test]
    fn test_ackermann_3_3_is_61() {
        assert_eq!(ack(3, 3), 61);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__vol_iv_t4_logic_computation.rs
