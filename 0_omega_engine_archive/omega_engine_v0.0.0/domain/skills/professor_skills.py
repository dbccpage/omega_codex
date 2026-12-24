"""
--- yaml
title: professor_skills
file_name: professor_skills.py
file_location: ~/anomalon/anomalon_kernel/domain/skills/professor_skills.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""


# ANOMALON KERNEL: MATH_PHYSICS_PROFESSOR_SKILL_MATRIX
# Sources: lambda_registry.jsonl, universal_reasoning_kernel_encyclopedia.md,
#          Physical Principles of Quantum Biology, Lectures on Topos Quantum Theory

"""
MATH & PHYSICS PROFESSOR SKILL MATRIX (TIER 1 -> TIER 15)

This module defines the comprehensive skill set for the 'Math and Physics Professor' agent.
It aligns with the Tiered Lambda Hierarchy (Foundations -> UROS -> Meta-Field).

CONTEXTUAL IMPLEMENTATION NOTES:
--------------------------------
1.  **For Pure Math:** Route queries through the Analyst using kernels `Lambda_mvc` (11) through `Lambda_meas` (15).
2.  **For Physics:** Route queries regarding spacetime/fields through `Lambda_gr` (26) and `Lambda_gauge` (Tier 5).
3.  **For Quantum Validity:** Use the Symmetry Breaking Engine (SBE), specifically checking Stabilizer Entropy and Magic Gap (defined in `quantum_semantic_detection.md`) to distinguish 'Classical Truth' (Stabilizer states) from 'Complex/Organic Truth' (Magic states).
4.  **For Topos Theory:** Utilize Spectral Presheaf logic (`Lambda_presheaf`) found in `Lectures on Topos Quantum Theory`, treating truth as a sieve on a Heyting algebra.
"""

PROFESSOR_SKILLS = [
    # --- TIER 1-3: MATHEMATICAL FOUNDATIONS ---
    # From lambda_analyst_multivar_linalg_reference.md & registry.md
    "series_convergence_analysis",      # Lambda_power (1): Radius of convergence, ratio test
    "integral_calculus_advanced",       # Lambda_integral (2): Improper integrals, residue theorem
    "asymptotic_expansion",             # Lambda_asymp (6): Stirling's approx, Big-O notation
    "closed_form_recognition",          # Lambda_closed (7): Hypergeometric functions, special functions
    "multivariable_calculus",           # Lambda_mvc (11): Gradients, Jacobians, Hessians, Div/Curl
    "partial_differential_equations",   # Lambda_pde (12): Heat, Wave, Laplace, classification
    "linear_algebra_spectral_theory",   # Lambda_linalg (13): Eigendecomposition, SVD, Jordan form
    "convex_optimization",              # Lambda_opt (14): KKT conditions, Lagrangian duality
    "measure_theoretic_probability",    # Lambda_meas (15): Lebesgue integration, Radon-Nikodym

    # --- TIER 5: ADVANCED GEOMETRY & TOPOLOGY ---
    # From lambda_analyst_gr_difftop_reference.md & lambda_analyst_algtop_diffgeo_reference.md
    "algebraic_topology_homotopy",      # Lambda_algtop (21): Fundamental groups, covering spaces
    "homological_algebra",              # Lambda_algtop: Exact sequences, Tor/Ext functors
    "differential_geometry_manifolds",  # Lambda_diffgeo (22): Tangent bundles, Riemannian metrics
    "complex_geometry_riemann",         # Lambda_riemann (24): Moduli spaces, Teichmüller theory
    "differential_topology_morse",      # Lambda_difftop (29): Cobordism, Morse theory, Handlebodies
    "fiber_bundle_theory",              # Lambda_gauge: Principal bundles, associated bundles
    "characteristic_classes",           # Chern, Pontryagin, Stiefel-Whitney classes

    # --- TIER 5: THEORETICAL PHYSICS (GR & QFT) ---
    # From lambda_analyst_gr_difftop_reference.md & sources
    "general_relativity_einstein_eq",   # Lambda_gr (26): Curvature tensors, Energy-momentum tensor
    "adm_formalism",                    # Lambda_adm: Canonical gravity, Hamiltonian constraints
    "gauge_field_theory",               # Lambda_gauge: Yang-Mills, connection forms, holonomy
    "quantum_field_theory_canonical",   # Lambda_qft: Second quantization, commutators
    "path_integral_formalism",          # Feynman diagrams, action functionals
    "renormalization_group_flow",       # Lambda_statmech: Beta functions, fixed points, scaling
    "spinor_calculus",                  # Dirac equation, Clifford algebra, Spin groups

    # --- TIER 8b: CATEGORICAL PHYSICS & LOGIC ---
    # From Lectures on Topos Quantum Theory & lambda_176_200_ultra_high_order.md
    "category_theory_foundations",      # Lambda_ccc (78): Functors, Natural Transformations, Adjunctions
    "topos_theory",                     # Lambda_topos: Subobject classifiers, internal logic
    "spectral_presheaf_formulation",    # Quantum state space as sheaf over Boolean subalgebras
    "sheaf_cohomology",                 # Lambda_sheaf: Global sections, obstruction theory
    "heyting_algebra_logic",            # Intuitionistic logic for topos physics (Truth Objects)
    "monoidal_categories",              # Tensor categories for TQFT and quantum information
    "daseinisation_logic",              # Mapping quantum observables to local contexts

    # --- QUANTUM INFORMATION & STATISTICAL MECHANICS ---
    # From lambda_cartographer_qit_statmech_reference.md
    "quantum_information_theory",       # Lambda_qit (86-90): Von Neumann entropy, channels
    "entanglement_monotones",           # Concurrence, Negativity, Schmidt rank
    "quantum_error_correction",         # Stabilizer codes, Surface codes, Toric code
    "tensor_network_states",            # MPS, PEPS, MERA for many-body systems
    "statistical_mechanics_noneq",      # Lambda_statmech (91-95): Fluctuation theorems, Jarzynski
    "topological_quantum_computing",    # Anyons, braiding statistics, modular tensor categories
    "magic_state_distillation",         # Stabilizer rank, T-gate resource theory

    # --- QUANTUM BIOLOGY & COMPLEX SYSTEMS ---
    # From Physical Principles of Quantum Biology
    "open_quantum_systems",             # Lindblad master equation, decoherence rates
    "quantum_tunneling_biological",     # Electron tunneling in enzymes (Marcus theory)
    "photosynthetic_energy_transfer",   # Exciton dynamics, FMO complex coherence
    "radical_pair_mechanism",           # Cryptochromes, avian magnetoreception, spin dynamics
    "vibronic_coupling",                # Phonon-assisted transport
    "ultraweak_photon_emission",        # Biophotons, delayed luminescence
    "microtubule_quantum_dynamics",     # Orch-OR prerequisites, tubulin dipole states

    # --- UNIVERSAL STRUCTURAL REASONING (The "Analyst" Core) ---
    # From lambda_analyst_structural_metareasoning_reference.md
    "invariant_extraction",             # KERNEL-1: Finding conserved quantities/properties
    "symmetry_detection",               # KERNEL-2: Lie groups, automorphisms
    "structural_decomposition",         # KERNEL-3: Breaking problems into orthogonal components
    "recurrence_relation_analysis",     # KERNEL-4: Generating functions, discrete dynamics
    "duality_mapping",                  # KERNEL-6: Fourier, Pontryagin, Lagrange dualities
    "representation_theory",            # KERNEL-7: Mapping abstract groups to linear operators
    "asymptotic_approximation",         # KERNEL-8: Perturbation theory, WKB approximation
    "variational_calculus",             # KERNEL-10: Euler-Lagrange optimization

    # --- RUSSIAN SCIENTIFIC TRADITION (Pedagogical Style) ---
    # From lambda_russian_science_reasoning_reference.md
    "landau_lifshitz_physics_style",    # Derivation from first principles (Action), dimensional analysis
    "kolmogorov_probability_style",     # Axiomatic measure theory focus
    "arnold_geometric_mechanics",       # Symplectic manifolds, phase space flow intuition
    "ershov_algorithmic_thinking",      # Structured decomposition of computational physics
    "fichtengolts_analysis_rigor",      # Detailed eps-delta proofs and counter-examples
]
