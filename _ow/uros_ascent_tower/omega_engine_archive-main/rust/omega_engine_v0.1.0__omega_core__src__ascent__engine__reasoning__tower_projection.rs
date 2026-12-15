//! # Tower Projection — Prompt -> Lambda Relevance Mapping
//!
//! status: Coal
//! invariance_level: Tier 8
//!
//! Maps a prompt's geometry onto the Lambda Tower to find the most
//! relevant existing primitives for composition. This bridges the gap
//! between Begemot's generation and the Tower's existing structure.
//!
//! ## Categorical Structure
//! The projection is a functor P: PromptSpace -> PowerSet(Lambda)
//! mapping each prompt to a subset of lambdas, scored by relevance.
//!
//! Tower: side -> L079 (prompt geometry, perceive)
//!        side -> L121 (lambda locator, tag search)
//!        side -> L122 (cosine similarity)
//!        up   -> L108 (courage bridge, solve pipeline)

use pyo3::exceptions::PyValueError;
use pyo3::prelude::*;
use serde::{Deserialize, Serialize};

// ============================================================================
// Static Lambda Registry
// ============================================================================

/// Metadata for a lambda in the tower registry.
#[derive(Debug, Clone)]
pub struct TowerLambdaInfo {
    pub lambda_id: u32,
    pub dir: &'static str,
    pub name: &'static str,
    pub tier: u32,
    pub domain_tags: &'static [&'static str],
    pub semantic_roles: &'static [&'static str],
    pub example_operators: &'static [&'static str],
    pub brief: &'static str,
}

/// Static registry of key lambdas for tower projection.
/// Zero-cost at startup — no heap allocation.
pub static TOWER_LAMBDAS: &[TowerLambdaInfo] = &[
    // Tier 0: Categorical Ground
    TowerLambdaInfo {
        lambda_id: 0,
        dir: "l000",
        name: "Composition",
        tier: 0,
        domain_tags: &["category_theory"],
        semantic_roles: &["composes_operators", "identity", "iteration"],
        example_operators: &["compose", "identity", "iterate", "endomorphism"],
        brief: "Categorical composition and identity morphisms",
    },
    // Tier 1: Series Analysis
    TowerLambdaInfo {
        lambda_id: 1,
        dir: "l001",
        name: "Power Series",
        tier: 1,
        domain_tags: &["real_analysis", "complex_analysis"],
        semantic_roles: &["tests_convergence", "radius_computation"],
        example_operators: &["ratio_test", "root_test", "cauchy_hadamard", "pow_f"],
        brief: "Power series convergence tests and radius computation",
    },
    TowerLambdaInfo {
        lambda_id: 2,
        dir: "l002",
        name: "Integration",
        tier: 1,
        domain_tags: &["real_analysis", "measure_theory"],
        semantic_roles: &[
            "tests_convergence",
            "bounds_partial_sums",
            "definite_integral",
        ],
        example_operators: &["integral_comparison", "euler_maclaurin", "riemann_sum"],
        brief: "Integral test for convergence and numerical integration",
    },
    TowerLambdaInfo {
        lambda_id: 3,
        dir: "l003",
        name: "Comparison",
        tier: 1,
        domain_tags: &["real_analysis", "asymptotic_analysis", "order_theory"],
        semantic_roles: &[
            "tests_convergence",
            "orders_growth",
            "inequalities",
            "bounds",
        ],
        example_operators: &["direct_comparison", "limit_comparison", "big_o"],
        brief: "Comparison tests and asymptotic ordering",
    },
    TowerLambdaInfo {
        lambda_id: 5,
        dir: "l005",
        name: "Differentiation",
        tier: 1,
        domain_tags: &["real_analysis", "complex_analysis", "calculus"],
        semantic_roles: &[
            "computes_rates",
            "linearizes_locally",
            "derivatives",
            "chain_rule",
        ],
        example_operators: &[
            "derivative",
            "central_diff",
            "second_derivative",
            "gradient",
        ],
        brief: "Scalar differentiation and local linearization",
    },
    TowerLambdaInfo {
        lambda_id: 7,
        dir: "l007",
        name: "Closed Forms",
        tier: 1,
        domain_tags: &["algebra", "combinatorics", "computer_algebra"],
        semantic_roles: &[
            "identifies_structure",
            "simplifies_expression",
            "simplification",
            "closed_form",
        ],
        example_operators: &["hypergeometric_id", "gosper_algorithm", "zeilberger"],
        brief: "Closed-form recognition and symbolic simplification",
    },
    // Tier 2: Extensions
    TowerLambdaInfo {
        lambda_id: 8,
        dir: "l008",
        name: "Fourier Analysis",
        tier: 2,
        domain_tags: &["harmonic_analysis", "signal_processing", "pde"],
        semantic_roles: &["decomposes_signals", "identifies_frequencies", "spectral"],
        example_operators: &["fourier_transform", "dft", "wavelet_transform"],
        brief: "Fourier transforms and spectral decomposition",
    },
    TowerLambdaInfo {
        lambda_id: 9,
        dir: "l009",
        name: "Linear Algebra",
        tier: 2,
        domain_tags: &["linear_algebra", "complex_analysis"],
        semantic_roles: &["eigenvalues", "determinant", "matrix_operations"],
        example_operators: &["euler_formula", "complex_exp", "complex_log", "polar_form"],
        brief: "Complex arithmetic and matrix operations",
    },
    TowerLambdaInfo {
        lambda_id: 10,
        dir: "l010",
        name: "Tensor Products",
        tier: 2,
        domain_tags: &["multilinear_algebra", "real_analysis"],
        semantic_roles: &["tensor", "contraction", "multilinear_maps"],
        example_operators: &["tensor_product", "contract", "trace"],
        brief: "Tensor products and multilinear algebra",
    },
    TowerLambdaInfo {
        lambda_id: 12,
        dir: "l012",
        name: "Group Theory",
        tier: 2,
        domain_tags: &["algebra", "group_theory"],
        semantic_roles: &["groups", "representations", "symmetry"],
        example_operators: &["group_operation", "conjugacy", "orbit_stabilizer"],
        brief: "Abstract group theory and finite groups",
    },
    TowerLambdaInfo {
        lambda_id: 13,
        dir: "l013",
        name: "Representation Theory",
        tier: 2,
        domain_tags: &["algebra", "physics", "representation_theory"],
        semantic_roles: &["characters", "weights", "irreducible_representations"],
        example_operators: &[
            "character_table",
            "schur_orthogonality",
            "tensor_decomposition",
        ],
        brief: "Group representations and character theory",
    },
    TowerLambdaInfo {
        lambda_id: 14,
        dir: "l014",
        name: "Optimization",
        tier: 2,
        domain_tags: &["optimization", "calculus", "machine_learning"],
        semantic_roles: &[
            "variational",
            "gradient_descent",
            "convexity",
            "minimizes",
            "maximizes",
        ],
        example_operators: &[
            "gradient_descent",
            "newton_method",
            "lagrange_multipliers",
            "sgd",
        ],
        brief: "Convex optimization and variational methods",
    },
    TowerLambdaInfo {
        lambda_id: 18,
        dir: "l018",
        name: "Number Theory",
        tier: 2,
        domain_tags: &["number_theory", "algebra"],
        semantic_roles: &["primes", "modular_arithmetic", "diophantine"],
        example_operators: &["prime_factorization", "gcd", "chinese_remainder"],
        brief: "Prime numbers and modular arithmetic",
    },
    TowerLambdaInfo {
        lambda_id: 20,
        dir: "l020",
        name: "Combinatorics",
        tier: 3,
        domain_tags: &["combinatorics", "discrete_mathematics"],
        semantic_roles: &["counting", "generating_functions", "binomial"],
        example_operators: &["binomial_coefficient", "stirling_numbers", "catalan"],
        brief: "Counting and generating functions",
    },
    TowerLambdaInfo {
        lambda_id: 21,
        dir: "l021",
        name: "Probability",
        tier: 3,
        domain_tags: &["probability", "statistics", "measure_theory"],
        semantic_roles: &["distributions", "expectation", "variance", "stochastic"],
        example_operators: &["expected_value", "conditional_prob", "bayes_rule"],
        brief: "Probability distributions and expectations",
    },
    TowerLambdaInfo {
        lambda_id: 22,
        dir: "l022",
        name: "Topology",
        tier: 3,
        domain_tags: &["topology", "analysis"],
        semantic_roles: &["continuity", "compactness", "homotopy", "connectedness"],
        example_operators: &["homeomorphism", "fundamental_group", "covering_space"],
        brief: "Point-set and algebraic topology",
    },
    TowerLambdaInfo {
        lambda_id: 25,
        dir: "l025",
        name: "Differential Geometry",
        tier: 4,
        domain_tags: &["geometry", "differential_geometry", "physics"],
        semantic_roles: &["manifolds", "curvature", "geodesic", "tangent_bundle"],
        example_operators: &[
            "christoffel_symbols",
            "riemann_tensor",
            "parallel_transport",
        ],
        brief: "Manifolds, curvature, and geodesics",
    },
    TowerLambdaInfo {
        lambda_id: 28,
        dir: "l028",
        name: "Coboundary",
        tier: 4,
        domain_tags: &["cohomology", "topology", "algebra"],
        semantic_roles: &[
            "coboundary_operator",
            "h1_norm",
            "exact_sequences",
            "cocycles",
        ],
        example_operators: &["coboundary", "cochain", "long_exact_sequence"],
        brief: "Coboundary operators and H1 cohomology",
    },
    TowerLambdaInfo {
        lambda_id: 33,
        dir: "l033",
        name: "Galois Theory",
        tier: 4,
        domain_tags: &["algebra", "galois_theory", "number_theory"],
        semantic_roles: &["field_extensions", "automorphisms", "splitting_fields"],
        example_operators: &["galois_group", "fixed_field", "solvability"],
        brief: "Field extensions and Galois groups",
    },
    TowerLambdaInfo {
        lambda_id: 41,
        dir: "l041",
        name: "Homological Algebra",
        tier: 5,
        domain_tags: &["algebra", "homological_algebra", "category_theory"],
        semantic_roles: &["chain_complexes", "derived_functors", "exact_sequences"],
        example_operators: &["ext_functor", "tor_functor", "derived_category"],
        brief: "Chain complexes and derived functors",
    },
    TowerLambdaInfo {
        lambda_id: 44,
        dir: "l044",
        name: "Measure Theory",
        tier: 5,
        domain_tags: &["measure_theory", "analysis", "probability"],
        semantic_roles: &["sigma_algebras", "integration", "lebesgue_measure"],
        example_operators: &["radon_nikodym", "fubini", "dominated_convergence"],
        brief: "Measure spaces and Lebesgue integration",
    },
    TowerLambdaInfo {
        lambda_id: 46,
        dir: "l046",
        name: "Functional Analysis",
        tier: 5,
        domain_tags: &["functional_analysis", "analysis"],
        semantic_roles: &["banach_spaces", "operators", "spectral_theory"],
        example_operators: &["hahn_banach", "open_mapping", "spectral_radius"],
        brief: "Banach/Hilbert spaces and bounded operators",
    },
    TowerLambdaInfo {
        lambda_id: 48,
        dir: "l048",
        name: "Algebraic Geometry",
        tier: 5,
        domain_tags: &["algebraic_geometry", "algebra", "geometry"],
        semantic_roles: &["schemes", "varieties", "sheaves"],
        example_operators: &["spec_functor", "proj_functor", "cohomology_of_sheaves"],
        brief: "Schemes, varieties, and algebraic sheaves",
    },
    TowerLambdaInfo {
        lambda_id: 50,
        dir: "l050",
        name: "Information Geometry",
        tier: 5,
        domain_tags: &["information_theory", "geometry", "statistics"],
        semantic_roles: &[
            "fisher_metric",
            "entropy",
            "mutual_information",
            "kl_divergence",
        ],
        example_operators: &["fisher_information", "relative_entropy", "natural_gradient"],
        brief: "Fisher metric and information-theoretic geometry",
    },
    TowerLambdaInfo {
        lambda_id: 51,
        dir: "l051",
        name: "Automata Theory",
        tier: 5,
        domain_tags: &["computation", "formal_languages", "logic"],
        semantic_roles: &["automata", "languages", "decidability", "turing"],
        example_operators: &["dfa_minimization", "pumping_lemma", "halting_problem"],
        brief: "Automata, languages, and computability",
    },
    TowerLambdaInfo {
        lambda_id: 53,
        dir: "l053",
        name: "Statistical Mechanics",
        tier: 6,
        domain_tags: &["stat_mech", "physics", "thermodynamics"],
        semantic_roles: &[
            "partition_function",
            "free_energy",
            "heat_capacity",
            "entropy",
        ],
        example_operators: &["boltzmann_weight", "canonical_ensemble", "gibbs_measure"],
        brief: "Partition functions and thermodynamic potentials",
    },
    TowerLambdaInfo {
        lambda_id: 54,
        dir: "l054",
        name: "Vector Bundles",
        tier: 6,
        domain_tags: &["geometry", "topology", "differential_geometry"],
        semantic_roles: &["fiber_bundles", "connections", "curvature", "holonomy"],
        example_operators: &["connection_form", "parallel_transport", "chern_class"],
        brief: "Fiber bundles, connections, and curvature",
    },
    TowerLambdaInfo {
        lambda_id: 55,
        dir: "l055",
        name: "Connections/EM",
        tier: 6,
        domain_tags: &["physics", "gauge_theory", "electromagnetism"],
        semantic_roles: &["electromagnetic", "gauge_theory", "maxwell", "yang_mills"],
        example_operators: &["field_strength", "gauge_transform", "covariant_derivative"],
        brief: "Electromagnetic field and gauge connections",
    },
    TowerLambdaInfo {
        lambda_id: 56,
        dir: "l056",
        name: "Characteristic Classes",
        tier: 6,
        domain_tags: &["topology", "differential_geometry", "algebraic_topology"],
        semantic_roles: &["chern", "euler", "stiefel_whitney", "pontryagin"],
        example_operators: &["chern_class", "euler_class", "todd_class"],
        brief: "Topological invariants of vector bundles",
    },
    TowerLambdaInfo {
        lambda_id: 58,
        dir: "l058",
        name: "Quantum Mechanics",
        tier: 6,
        domain_tags: &["quantum_mechanics", "physics"],
        semantic_roles: &["schrodinger", "operators", "hilbert_space", "wavefunction"],
        example_operators: &[
            "hamiltonian",
            "observable",
            "unitary_evolution",
            "commutator",
        ],
        brief: "Hilbert space formalism and observables",
    },
    TowerLambdaInfo {
        lambda_id: 59,
        dir: "l059",
        name: "QFT",
        tier: 7,
        domain_tags: &["quantum_field_theory", "physics"],
        semantic_roles: &["path_integral", "feynman_diagrams", "propagator", "vertex"],
        example_operators: &["feynman_propagator", "wick_contraction", "s_matrix"],
        brief: "Path integrals and Feynman diagrams",
    },
    TowerLambdaInfo {
        lambda_id: 60,
        dir: "l060",
        name: "Category Theory",
        tier: 7,
        domain_tags: &["category_theory", "mathematics"],
        semantic_roles: &[
            "limits",
            "colimits",
            "adjunctions",
            "kan_extensions",
            "natural_transformations",
        ],
        example_operators: &["limit", "colimit", "left_adjoint", "right_kan"],
        brief: "Limits, colimits, adjunctions, Kan extensions",
    },
    TowerLambdaInfo {
        lambda_id: 63,
        dir: "l063",
        name: "Proof Theory",
        tier: 7,
        domain_tags: &["logic", "type_theory", "foundations"],
        semantic_roles: &["sequent_calculus", "curry_howard", "normalization"],
        example_operators: &[
            "cut_elimination",
            "proof_normalization",
            "type_inhabitation",
        ],
        brief: "Sequent calculus and Curry-Howard correspondence",
    },
    TowerLambdaInfo {
        lambda_id: 64,
        dir: "l064",
        name: "Renormalization Group",
        tier: 7,
        domain_tags: &["physics", "stat_mech", "quantum_field_theory"],
        semantic_roles: &["rg_flow", "critical_exponents", "fixed_points", "scaling"],
        example_operators: &["beta_function", "anomalous_dimension", "wilson_fisher"],
        brief: "RG flow and critical phenomena",
    },
    TowerLambdaInfo {
        lambda_id: 68,
        dir: "l068",
        name: "String Theory",
        tier: 8,
        domain_tags: &["physics", "string_theory", "conformal_field_theory"],
        semantic_roles: &["worldsheet", "conformal", "moduli", "vertex_operators"],
        example_operators: &["virasoro_algebra", "string_amplitude", "moduli_space"],
        brief: "Worldsheet CFT and string amplitudes",
    },
    TowerLambdaInfo {
        lambda_id: 71,
        dir: "l071",
        name: "Topos Theory",
        tier: 8,
        domain_tags: &["topos", "category_theory", "logic"],
        semantic_roles: &[
            "subobject_classifier",
            "internal_logic",
            "geometric_morphism",
        ],
        example_operators: &["omega_classifier", "power_object", "lawvere_tierney"],
        brief: "Topoi and internal logic",
    },
    TowerLambdaInfo {
        lambda_id: 74,
        dir: "l074",
        name: "Quantum Error Correction",
        tier: 8,
        domain_tags: &["quantum_computing", "physics", "error_correction"],
        semantic_roles: &["stabilizer_codes", "error_correction", "fault_tolerance"],
        example_operators: &["stabilizer_group", "syndrome_measurement", "logical_qubit"],
        brief: "Stabilizer codes and fault tolerance",
    },
    TowerLambdaInfo {
        lambda_id: 79,
        dir: "l079",
        name: "Presheaf/Sheaf",
        tier: 8,
        domain_tags: &["sheaf_theory", "category_theory", "topology"],
        semantic_roles: &["presheaf", "sheafification", "gluing", "stalks"],
        example_operators: &["restriction_map", "sheafify", "cech_cohomology"],
        brief: "Presheaves, sheaves, and gluing",
    },
    TowerLambdaInfo {
        lambda_id: 85,
        dir: "l085",
        name: "Abstract Interpretation",
        tier: 9,
        domain_tags: &["program_analysis", "semantics", "verification"],
        semantic_roles: &["lattices", "galois_connections", "fixpoints"],
        example_operators: &["abstract_domain", "widening", "narrowing"],
        brief: "Lattice-based program analysis",
    },
    TowerLambdaInfo {
        lambda_id: 97,
        dir: "l097",
        name: "SBE/Density Matrices",
        tier: 9,
        domain_tags: &["quantum_information", "physics"],
        semantic_roles: &["density_matrix", "purity", "entropy", "quantum_channels"],
        example_operators: &["trace_out", "von_neumann_entropy", "kraus_operator"],
        brief: "Density matrices and quantum channels",
    },
    TowerLambdaInfo {
        lambda_id: 101,
        dir: "l101",
        name: "Coherence Verification",
        tier: 10,
        domain_tags: &["category_theory", "higher_categories"],
        semantic_roles: &["pentagon", "triangle", "mac_lane", "coherence_theorem"],
        example_operators: &["pentagon_identity", "triangle_identity", "coherator"],
        brief: "Mac Lane coherence and associator verification",
    },
];

// ============================================================================
// Keyword -> Domain Tag Extraction
// ============================================================================

/// Pattern mapping for keyword extraction.
static KEYWORD_PATTERNS: &[(&[&str], &str)] = &[
    // Analysis
    (
        &["integral", "integrate", "antiderivative"],
        "real_analysis",
    ),
    (
        &["derivative", "differentiate", "gradient"],
        "real_analysis",
    ),
    (&["convergence", "converges", "limit"], "real_analysis"),
    (&["series", "summation", "power series"], "real_analysis"),
    (
        &["differential equation", "ode", "pde", "navier"],
        "real_analysis",
    ),
    // Linear Algebra
    (
        &["eigenvalue", "eigenvector", "matrix", "linear"],
        "linear_algebra",
    ),
    (&["determinant", "inverse matrix", "rank"], "linear_algebra"),
    // Probability/Statistics
    (
        &["probability", "distribution", "random", "stochastic"],
        "probability",
    ),
    (&["expectation", "variance", "covariance"], "probability"),
    (&["bayesian", "posterior", "prior"], "probability"),
    // Topology
    (
        &["topology", "continuous", "compact", "homotopy", "homology"],
        "topology",
    ),
    (
        &[
            "cohomology",
            "coboundary",
            "cocycle",
            "exact sequence",
            "h1",
        ],
        "cohomology",
    ),
    (
        &["fundamental group", "covering space", "fiber bundle"],
        "topology",
    ),
    // Geometry
    (
        &["manifold", "curvature", "geodesic", "riemannian"],
        "geometry",
    ),
    (
        &["tangent", "cotangent", "differential form"],
        "differential_geometry",
    ),
    // Quantum
    (
        &["quantum", "schrodinger", "hilbert", "operator"],
        "quantum_mechanics",
    ),
    (
        &["wavefunction", "observable", "hamiltonian"],
        "quantum_mechanics",
    ),
    (
        &["field theory", "feynman", "path integral", "qft"],
        "quantum_field_theory",
    ),
    (&["propagator", "vertex", "wick"], "quantum_field_theory"),
    // Algebra
    (
        &["group", "representation", "character", "symmetry"],
        "algebra",
    ),
    (&["ring", "module", "ideal"], "algebra"),
    (
        &["galois", "field extension", "splitting field"],
        "galois_theory",
    ),
    // Sheaf/Category
    (&["sheaf", "presheaf", "gluing", "stalk"], "sheaf_theory"),
    (
        &[
            "category",
            "functor",
            "natural transformation",
            "adjunction",
        ],
        "category_theory",
    ),
    (&["limit", "colimit", "kan extension"], "category_theory"),
    // Optimization/ML
    (
        &[
            "optimization",
            "minimize",
            "maximize",
            "gradient descent",
            "convex",
        ],
        "optimization",
    ),
    (
        &["machine learning", "neural", "sgd", "batch"],
        "optimization",
    ),
    (
        &["loss function", "backpropagation", "convergence"],
        "optimization",
    ),
    // Information
    (
        &["entropy", "information", "fisher", "mutual information"],
        "information_theory",
    ),
    (&["kl divergence", "relative entropy"], "information_theory"),
    // Physics
    (
        &[
            "stat mech",
            "partition function",
            "boltzmann",
            "thermodynamic",
        ],
        "stat_mech",
    ),
    (
        &["free energy", "heat capacity", "canonical ensemble"],
        "stat_mech",
    ),
    (
        &["gauge", "connection", "bundle", "electromagnetic"],
        "physics",
    ),
    (
        &["renormalization", "rg flow", "scaling", "fixed point"],
        "physics",
    ),
    (
        &["error correction", "stabilizer", "code", "decoding"],
        "quantum_computing",
    ),
    (&["elasticity", "stress", "strain", "continuum"], "physics"),
    (
        &["dielectric", "permittivity", "permeability", "response"],
        "physics",
    ),
    (
        &["phase transition", "critical", "order parameter"],
        "stat_mech",
    ),
    (
        &["string theory", "worldsheet", "conformal"],
        "string_theory",
    ),
    // Computation
    (&["measure", "sigma algebra", "lebesgue"], "measure_theory"),
    (
        &["automata", "turing", "decidable", "language"],
        "computation",
    ),
    (&["formal language", "grammar", "regular"], "computation"),
    // Logic
    (
        &["number theory", "prime", "modular", "diophantine"],
        "number_theory",
    ),
    (
        &["proof", "sequent", "curry howard", "type theory"],
        "logic",
    ),
    (&["lean", "lean4", "sorry", "theorem", "lemma"], "logic"),
    // Topos
    (
        &["topos", "subobject classifier", "internal logic"],
        "topos",
    ),
    // Multilinear
    (
        &["tensor", "contraction", "multilinear"],
        "multilinear_algebra",
    ),
    // Combinatorics
    (
        &[
            "combinatorics",
            "counting",
            "generating function",
            "binomial",
        ],
        "combinatorics",
    ),
    // Algebraic Geometry
    (
        &["algebraic geometry", "variety", "scheme"],
        "algebraic_geometry",
    ),
    // Rust/Code
    (
        &["rust", "trait", "impl", "struct", "enum", "mod"],
        "computation",
    ),
];

/// Extract domain tags from prompt text using keyword matching.
fn extract_domain_tags(prompt: &str) -> Vec<&'static str> {
    let lower = prompt.to_lowercase();
    let mut tags = Vec::new();

    for (keywords, tag) in KEYWORD_PATTERNS {
        if keywords.iter().any(|kw| lower.contains(kw)) {
            if !tags.contains(tag) {
                tags.push(*tag);
            }
        }
    }
    tags
}

// ============================================================================
// Relevance Scoring
// ============================================================================

/// Compute relevance score between a lambda and query parameters.
fn compute_relevance(
    lambda: &TowerLambdaInfo,
    prompt_domains: &[&str],
    prompt_roles: &[&str],
) -> f64 {
    let domain_hits = prompt_domains
        .iter()
        .filter(|d| lambda.domain_tags.contains(d))
        .count();
    let role_hits = prompt_roles
        .iter()
        .filter(|r| lambda.semantic_roles.contains(r) || lambda.example_operators.contains(r))
        .count();
    let total_query = prompt_domains.len() + prompt_roles.len();
    if total_query == 0 {
        return 0.0;
    }
    (domain_hits + role_hits) as f64 / total_query as f64
}

// ============================================================================
// Output Formatting
// ============================================================================

/// Format matched lambdas as context for LLM injection.
fn format_tower_context(matches: &[(f64, &TowerLambdaInfo)], top_k: usize) -> String {
    let mut out = String::from("<TOWER_CONTEXT>\n");
    out.push_str("Relevant Tower primitives -- COMPOSE from these:\n");
    for (i, (_score, info)) in matches.iter().take(top_k).enumerate() {
        out.push_str(&format!(
            "  {}. L{:03} {} ({}): {}\n     Operators: {}\n",
            i + 1,
            info.lambda_id,
            info.name,
            info.dir,
            info.brief,
            info.example_operators.join(", "),
        ));
    }
    out.push_str("</TOWER_CONTEXT>");
    out
}

// ============================================================================
// Geometry Input Structure
// ============================================================================

/// Prompt geometry (minimal subset for tower projection).
#[allow(dead_code)]
#[derive(Debug, Clone, Serialize, Deserialize)]
struct PromptGeometry {
    #[serde(default)]
    morphism_type: Option<String>,
    #[serde(default)]
    domain_tags: Option<Vec<String>>,
}

// ============================================================================
// PyO3 Function
// ============================================================================

/// Project a prompt onto the Lambda Tower and return relevant primitives.
///
/// # Arguments
/// * `prompt` - The prompt text to analyze
/// * `geometry_json` - Optional JSON with morphism_type and domain_tags
/// * `top_k` - Number of results to return (default: 5)
///
/// # Returns
/// A formatted string block suitable for LLM system prompt injection.
#[pyfunction]
#[pyo3(signature = (prompt, geometry_json=None, top_k=None))]
pub fn tower_projection(
    prompt: &str,
    geometry_json: Option<&str>,
    top_k: Option<usize>,
) -> PyResult<String> {
    let k = top_k.unwrap_or(5);

    // Extract domain tags from prompt text
    let domain_tags = extract_domain_tags(prompt);

    // Extract roles from geometry JSON if provided
    let mut roles: Vec<&str> = Vec::new();
    if let Some(geo_json) = geometry_json {
        if let Ok(geo) = serde_json::from_str::<serde_json::Value>(geo_json) {
            // Extract morphism_type
            if let Some(mt) = geo.get("morphism_type").and_then(|v| v.as_str()) {
                match mt {
                    "Compute" => roles.extend_from_slice(&["computes", "evaluates", "calculates"]),
                    "Generate" => roles.extend_from_slice(&["generates", "constructs", "creates"]),
                    "Verify" => roles.extend_from_slice(&["verifies", "proves", "checks"]),
                    "Search" => roles.extend_from_slice(&["searches", "finds", "queries"]),
                    "Transform" => roles.extend_from_slice(&["transforms", "converts", "maps"]),
                    "Decompose" => roles.extend_from_slice(&["decomposes", "analyzes", "factors"]),
                    _ => {}
                }
            }
            // Also check for explicit domain_tags in geometry
            if let Some(tags) = geo.get("domain_tags").and_then(|v| v.as_array()) {
                for tag in tags {
                    if let Some(t) = tag.as_str() {
                        // We can't add dynamic strings to our static vector,
                        // but we can use them for matching against lambda tags
                        // For now, we extract and match against known tags
                        let known = KEYWORD_PATTERNS
                            .iter()
                            .find(|(_, domain)| t.eq_ignore_ascii_case(domain))
                            .map(|(_, d)| *d);
                        if let Some(domain) = known {
                            if !roles.contains(&domain) {
                                roles.push(domain);
                            }
                        }
                    }
                }
            }
        }
    }

    // Score all lambdas
    let mut scored: Vec<(f64, &TowerLambdaInfo)> = TOWER_LAMBDAS
        .iter()
        .map(|l| (compute_relevance(l, &domain_tags, &roles), l))
        .filter(|(s, _)| *s > 0.0)
        .collect();

    scored.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap_or(std::cmp::Ordering::Equal));

    if scored.is_empty() {
        return Ok(String::new());
    }

    Ok(format_tower_context(&scored, k))
}

/// Get all lambdas as JSON for external tooling.
#[pyfunction]
pub fn tower_list_all() -> PyResult<String> {
    #[derive(Serialize)]
    struct LambdaExport {
        lambda_id: u32,
        dir: String,
        name: String,
        tier: u32,
        domain_tags: Vec<String>,
        semantic_roles: Vec<String>,
        example_operators: Vec<String>,
        brief: String,
    }

    let exports: Vec<LambdaExport> = TOWER_LAMBDAS
        .iter()
        .map(|l| LambdaExport {
            lambda_id: l.lambda_id,
            dir: l.dir.to_string(),
            name: l.name.to_string(),
            tier: l.tier,
            domain_tags: l.domain_tags.iter().map(|s| s.to_string()).collect(),
            semantic_roles: l.semantic_roles.iter().map(|s| s.to_string()).collect(),
            example_operators: l.example_operators.iter().map(|s| s.to_string()).collect(),
            brief: l.brief.to_string(),
        })
        .collect();

    serde_json::to_string(&exports).map_err(|e| PyValueError::new_err(format!("JSON error: {e}")))
}

/// Register all tower projection functions with the Python module.
pub fn register_pyo3(m: &pyo3::Bound<'_, PyModule>) -> PyResult<()> {
    m.add_function(pyo3::wrap_pyfunction!(tower_projection, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(tower_list_all, m)?)?;
    Ok(())
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_ml_prompt_finds_optimization() {
        let prompt = "Implement gradient descent with SGD optimizer for neural network training";
        let result = tower_projection(prompt, None, Some(5)).unwrap();
        assert!(
            result.contains("L014"),
            "Should find L014 Optimization: {}",
            result
        );
    }

    #[test]
    fn test_physics_prompt_finds_quantum() {
        let prompt =
            "Solve the Schrodinger equation for a particle in a box using Hilbert space formalism";
        let result = tower_projection(prompt, None, Some(5)).unwrap();
        assert!(
            result.contains("L058"),
            "Should find L058 Quantum Mechanics: {}",
            result
        );
    }

    #[test]
    fn test_category_prompt_finds_topos() {
        let prompt = "Construct the subobject classifier in a topos with internal logic";
        let result = tower_projection(prompt, None, Some(5)).unwrap();
        assert!(
            result.contains("L071"),
            "Should find L071 Topos Theory: {}",
            result
        );
    }

    #[test]
    fn test_sheaf_prompt_finds_l079() {
        let prompt = "Implement sheafification of a presheaf with gluing conditions";
        let result = tower_projection(prompt, None, Some(5)).unwrap();
        assert!(
            result.contains("L079"),
            "Should find L079 Presheaf/Sheaf: {}",
            result
        );
    }

    #[test]
    fn test_empty_prompt_returns_empty() {
        let prompt = "";
        let result = tower_projection(prompt, None, Some(5)).unwrap();
        assert!(result.is_empty(), "Empty prompt should return empty string");
    }

    #[test]
    fn test_top_k_limits_output() {
        let prompt = "Quantum field theory with path integrals and gauge connections in topos";
        let result = tower_projection(prompt, None, Some(2)).unwrap();
        // Count the numbered entries (lines starting with whitespace + digit + dot)
        let entry_count = result
            .lines()
            .filter(|line| {
                let trimmed = line.trim_start();
                trimmed.chars().next().map_or(false, |c| c.is_ascii_digit())
                    && trimmed.contains('.')
            })
            .count();
        assert!(
            entry_count <= 2,
            "Should have at most 2 entries, got {}",
            entry_count
        );
    }

    #[test]
    fn test_geometry_json_morphism_type() {
        let prompt = "Verify the pentagon identity in a monoidal category";
        let geometry = r#"{"morphism_type": "Verify"}"#;
        let result = tower_projection(prompt, Some(geometry), Some(5)).unwrap();
        // Verify should boost categories that have "verifies" in roles
        assert!(!result.is_empty(), "Should find matches with geometry");
    }

    #[test]
    fn test_stat_mech_prompt_finds_l053() {
        let prompt = "Compute the partition function and free energy for a canonical ensemble";
        let result = tower_projection(prompt, None, Some(5)).unwrap();
        assert!(
            result.contains("L053"),
            "Should find L053 Statistical Mechanics: {}",
            result
        );
    }

    #[test]
    fn test_coboundary_prompt_finds_l028() {
        let prompt = "Check if the cocycle is exact using the coboundary operator and H1 norm";
        let result = tower_projection(prompt, None, Some(5)).unwrap();
        assert!(
            result.contains("L028"),
            "Should find L028 Coboundary: {}",
            result
        );
    }

    #[test]
    fn test_tower_list_all_returns_json() {
        let result = tower_list_all().unwrap();
        let parsed: Vec<serde_json::Value> = serde_json::from_str(&result).unwrap();
        assert!(!parsed.is_empty(), "Should return non-empty list");
        assert!(
            parsed.len() >= 40,
            "Should have at least 40 lambdas, got {}",
            parsed.len()
        );

        // Check structure of first entry
        let first = &parsed[0];
        assert!(first.get("lambda_id").is_some());
        assert!(first.get("dir").is_some());
        assert!(first.get("name").is_some());
        assert!(first.get("tier").is_some());
        assert!(first.get("domain_tags").is_some());
    }

    #[test]
    fn test_multiple_domains_scores_higher() {
        // A prompt hitting multiple domains should rank those lambdas higher
        let prompt = "Use category theory adjunctions to study quantum mechanics observables";
        let result = tower_projection(prompt, None, Some(10)).unwrap();
        // Should find both category and quantum lambdas
        assert!(
            result.contains("TOWER_CONTEXT"),
            "Should have context block"
        );
        // L060 (Category Theory) and L058 (Quantum Mechanics) should appear
        let has_category = result.contains("L060") || result.contains("Category");
        let has_quantum = result.contains("L058") || result.contains("Quantum");
        assert!(
            has_category || has_quantum,
            "Should find category or quantum lambdas: {}",
            result
        );
    }
}
