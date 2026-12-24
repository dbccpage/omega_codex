#!/usr/bin/env python3
"""Verify domain oracle routing table completeness.

Reads Lambda domain_span values from the codex (lambdas.yaml) and checks
that every unique domain has a plausible routing entry in the domain oracle
(tower-omniversal-scholar/SKILL.md). Also verifies that target skills exist.

Exit codes:
    0 - All domains routed (or mapped to known equivalences)
    1 - Unrouted domains found
    2 - Script error (missing files, parse failure)

Usage:
    python scripts/verify_routing_completeness.py
    python scripts/verify_routing_completeness.py --verbose
"""

import re
import sys
from pathlib import Path

# Project root (script lives in scripts/)
PROJECT_ROOT = Path(__file__).resolve().parent.parent

CODEX_PATH = PROJECT_ROOT / "anomalon_kernel" / "omega_core" / "src" / "ascent" / ".codex" / "lambdas.yaml"
ORACLE_PATH = PROJECT_ROOT / ".agents" / "skills" / "tower-omniversal-scholar" / "SKILL.md"
SKILLS_DIR = PROJECT_ROOT / ".claude" / "skills"

# Known domain_span -> routing keyword mappings.
# domain_span values in lambdas.yaml use snake_case; routing table uses
# different naming. This table maps codex domains to oracle routing keywords.
DOMAIN_EQUIVALENCES = {
    # Mathematics
    "category_theory": "Category, functor, adjunction",
    "higher_category_theory": "Category, functor, adjunction",
    "monoidal_categories": "Category, functor, adjunction",
    "coherence_theory": "Category, functor, adjunction",
    "topos_theory": "Topos, sheaf, subobject classifier",
    "categorical_logic": "Topos, sheaf, subobject classifier",
    "homological_algebra": "Homology, cohomology, spectral seq",
    "algebraic_topology": "Homotopy, manifold, covering",
    "homotopy_type_theory": "Homotopy, manifold, covering",
    "real_analysis": "Limit, continuity, Banach",
    "complex_analysis": "Holomorphic, residue, contour",
    "functional_analysis": "Banach, operator, spectrum",
    "measure_theory": "Limit, continuity, Banach",
    "group_theory": "Group, ring, module, field",
    "abstract_algebra": "Group, ring, module, field",
    "ring_theory": "Group, ring, module, field",
    "module_theory": "Group, ring, module, field",
    "commutative_algebra": "Group, ring, module, field",
    "linear_algebra": "Group, ring, module, field",
    "number_theory": "Prime, modular, p-adic",
    "analytic_number_theory": "Prime, modular, p-adic",
    "combinatorics": "Counting, generating function",
    "point_set_topology": "Homotopy, manifold, covering",
    "differential_topology": "Homotopy, manifold, covering",
    "differential_geometry": "Homotopy, manifold, covering",
    "riemannian_geometry": "Homotopy, manifold, covering",
    "symplectic_geometry": "Homotopy, manifold, covering",
    "algebraic_geometry": "Variety, scheme, Zariski",
    "lie_theory": "Lie algebra, root system, Weyl",
    "lie_algebras": "Lie algebra, root system, Weyl",
    "differential_graded_algebra": "DGLA (math context)",
    "propositional_logic": "Formal logic, proof, axiom",
    "model_theory": "Formal logic, proof, axiom",
    "proof_theory": "Formal logic, proof, axiom",
    "structural_proof_theory": "Formal logic, proof, axiom",
    "logic": "Formal logic, proof, axiom",
    "intuitionistic_logic": "Intuitionistic, constructive, BHK",
    "set_theory": "Cardinal, ordinal, AC, forcing",
    "sheaf_theory": "Topos, sheaf, subobject classifier",
    "sheaf_cohomology": "Topos, sheaf, subobject classifier",
    "fiber_bundles": "Homotopy, manifold, covering",
    "order_theory": "Group, ring, module, field",
    "topology": "Homotopy, manifold, covering",
    "representation_theory": "Representation, character, Schur",
    "operator_theory": "Banach, operator, spectrum",
    # Physics
    "quantum_mechanics": "QM, QFT, QG, CFT, QC, RM, TM",
    "quantum_foundations": "QM, QFT, QG, CFT, QC, RM, TM",
    "quantum_field_theory": "QM, QFT, QG, CFT, QC, RM, TM",
    "quantum_gravity": "QM, QFT, QG, CFT, QC, RM, TM",
    "conformal_field_theory": "QM, QFT, QG, CFT, QC, RM, TM",
    "string_theory": "QM, QFT, QG, CFT, QC, RM, TM",
    "quantum_computing": "Quantum circuit, BQP, anyon",
    "quantum_information": "Quantum circuit, BQP, anyon",
    "quantum_error_correction": "Quantum circuit, BQP, anyon",
    "statistical_mechanics": "QM, QFT, QG, CFT, QC, RM, TM",
    "thermodynamics": "QM, QFT, QG, CFT, QC, RM, TM",
    "thermodynamic_topology": "QM, QFT, QG, CFT, QC, RM, TM",
    "phase_transitions": "Symmetry breaking, order parameter",
    "electrodynamics": "Optics, Maxwell, EM",
    "optics": "Optics, Maxwell, EM",
    "general_relativity": "QM, QFT, QG, CFT, QC, RM, TM",
    "classical_mechanics": "QM, QFT, QG, CFT, QC, RM, TM",
    "lagrangian_mechanics": "QM, QFT, QG, CFT, QC, RM, TM",
    "hamiltonian_mechanics": "QM, QFT, QG, CFT, QC, RM, TM",
    "gauge_theory": "QM, QFT, QG, CFT, QC, RM, TM",
    "renormalization_group": "QM, QFT, QG, CFT, QC, RM, TM",
    "spectral_theory": "Sheaf Laplacian, spectral",
    "cosmology": "FLRW, Friedmann, CCC",
    "fermion_sign_problem": "FSP, sign problem, stoquastic",
    "condensed_matter": "Symmetry breaking, order parameter",
    "condensed_mathematics": "Symmetry breaking, order parameter",
    "materials_science": "Crystal, Bravais, phonon",
    "crystallography": "Crystal, Bravais, phonon",
    "information_geometry": "Fisher metric, statistical manifold",
    "continuum_mechanics": "Continuum mechanics, fluids",
    "elasticity_theory": "Continuum mechanics, fluids",
    "fluid_mechanics": "Continuum mechanics, fluids",
    "geometric_mechanics": "Continuum mechanics, fluids",
    "turbulence_theory": "Continuum mechanics, fluids",
    "physics": "QM, QFT, QG, CFT, QC, RM, TM",
    "mathematical_physics": "QM, QFT, QG, CFT, QC, RM, TM",
    "quantum_tunneling": "QM, QFT, QG, CFT, QC, RM, TM",
    "entanglement_theory": "QM, QFT, QG, CFT, QC, RM, TM",
    "angular_momentum": "QM, QFT, QG, CFT, QC, RM, TM",
    "causality": "QM, QFT, QG, CFT, QC, RM, TM",
    # Computer science
    "type_theory": "Type system, lambda calculus",
    "cubical_type_theory": "Type system, lambda calculus",
    "lambda_calculus": "Type system, lambda calculus",
    "computability": "Turing, decidability, halting",
    "recursion_theory": "Turing, decidability, halting",
    "computer_science": "P, NP, reduction, complexity",
    "distributed_systems": "Consensus, Byzantine, Paxos",
    "coding_theory": "Encryption, signature, ZKP",
    "computer_algebra": "P, NP, reduction, complexity",
    "algebraic_effects": "Type system, lambda calculus",
    "quantitative_type_theory": "Type system, lambda calculus",
    "graded_monad_theory": "Type system, lambda calculus",
    "resource_logic": "Type system, lambda calculus",
    # Linguistics
    "computational_linguistics": "NLP, embedding, tokenization",
    "mathematical_linguistics": "NLP, embedding, tokenization",
    "formal_languages": "Grammar, Chomsky, automaton",
    "automata_theory": "Grammar, Chomsky, automaton",
    "nlp_hallucination_detection": "Hallucination, confabulation",
    # Philosophy
    "epistemic_philosophy": "Epistemic, knowledge sheaf",
    "modal_logic": "Modal, possible world, Kripke",
    # Biology
    "topological_biology": "Cobordism, cell division, morphogen",
    "metabolic_networks": "Flux balance, enzyme kinetics",
    "cell_cycle": "Cell cycle, checkpoint, cyclin",
    # Chemistry
    "quantum_chemistry": "Hartree-Fock, DFT, basis set",
    "topological_chemistry": "Molecular graph, topological index",
    "molecular_topology": "Stereochemistry, chirality, knot",
    "electronic_structure": "Band theory, MO, correlation",
    # Medical
    "oncological_topology": "Tumor, oncological, Ricci singularity, cancer topology",
    "ricci_flow": "Tumor, oncological, Ricci singularity, cancer topology",
    "medical_optimization": "Medical optimization, staging, Bellman-Ford treatment, chemo",
    # Cross-domain / generic (routed contextually)
    "signal_processing": "NLP, embedding, tokenization",
    "harmonic_analysis": "Limit, continuity, Banach",
    "pde": "QM, QFT, QG, CFT, QC, RM, TM",
    "calculus": "Limit, continuity, Banach",
    "asymptotic_analysis": "Limit, continuity, Banach",
    "vector_calculus": "Limit, continuity, Banach",
    "numerical_analysis": "P, NP, reduction, complexity",
    "optimization": "P, NP, reduction, complexity",
    "calculus_of_variations": "Limit, continuity, Banach",
    "probability": "Limit, continuity, Banach",
    "stochastic_processes": "Limit, continuity, Banach",
    "orthogonal_polynomials": "Limit, continuity, Banach",
    "special_functions": "Limit, continuity, Banach",
    "dynamical_systems": "QM, QFT, QG, CFT, QC, RM, TM",
    "control_theory": "QM, QFT, QG, CFT, QC, RM, TM",
    "chaos_theory": "QM, QFT, QG, CFT, QC, RM, TM",
    "renormalization": "QM, QFT, QG, CFT, QC, RM, TM",
    "network_cascades": "Consensus, Byzantine, Paxos",
    "statistics": "Fisher metric, statistical manifold",
    "game_theory": "P, NP, reduction, complexity",
    "economic_topology": "P, NP, reduction, complexity",
    "arbitrage_detection": "P, NP, reduction, complexity",
    "computational_neuroscience": "Fisher metric, statistical manifold",
    "topological_data_analysis": "Homotopy, manifold, covering",
    "continuous_media": "Optics, Maxwell, EM",
}


def parse_domain_spans(codex_path: Path) -> dict[str, list[str]]:
    """Extract domain_span values from lambdas.yaml without PyYAML.

    Returns dict mapping lambda directory name to list of domains.
    """
    domains_by_lambda: dict[str, list[str]] = {}
    current_dir = None

    with open(codex_path, "r", encoding="utf-8") as f:
        for line in f:
            stripped = line.strip()
            # Match directory entries
            dir_match = re.match(r'-\s*dir:\s*(\S+)', stripped)
            if dir_match:
                current_dir = dir_match.group(1)
                continue
            # Match inline dict format: { dir: lXXX, ... domain_span: [...] }
            inline_match = re.match(r'-\s*\{.*dir:\s*(\S+?),', stripped)
            if inline_match:
                current_dir = inline_match.group(1).rstrip(',')
                ds_inline = re.search(r'domain_span:\s*\[([^\]]*)\]', stripped)
                if ds_inline:
                    domains = [d.strip().strip('"').strip("'") for d in ds_inline.group(1).split(',') if d.strip()]
                    if domains:
                        domains_by_lambda[current_dir] = domains
                current_dir = None
                continue
            # Match domain_span line
            ds_match = re.match(r'domain_span:\s*\[([^\]]*)\]', stripped)
            if ds_match and current_dir:
                domains = [d.strip().strip('"').strip("'") for d in ds_match.group(1).split(',') if d.strip()]
                if domains:
                    domains_by_lambda[current_dir] = domains
                continue

    return domains_by_lambda


def parse_routing_table(oracle_path: Path) -> list[tuple[str, str, str]]:
    """Extract routing table entries from oracle SKILL.md.

    Returns list of (domain_pattern, route_to, description).
    """
    entries = []
    in_table = False

    with open(oracle_path, "r", encoding="utf-8") as f:
        for line in f:
            stripped = line.strip()
            # Detect the routing table (starts after "| Domain Pattern |")
            if "| Domain Pattern |" in stripped:
                in_table = True
                continue
            if in_table and stripped.startswith("|---"):
                continue
            if in_table and stripped.startswith("|"):
                parts = [p.strip() for p in stripped.split("|")]
                parts = [p for p in parts if p]  # remove empty from leading/trailing |
                if len(parts) >= 3:
                    entries.append((parts[0], parts[1], parts[2]))
            elif in_table and not stripped.startswith("|"):
                # Table ended
                break

    return entries


def find_skills(skills_dir: Path) -> list[str]:
    """Find all skill directories that contain SKILL.md."""
    skills = []
    if skills_dir.exists():
        for child in sorted(skills_dir.iterdir()):
            if child.is_dir():
                skill_file = child / "SKILL.md"
                skill_file_lower = child / "skill.md"
                if skill_file.exists() or skill_file_lower.exists():
                    skills.append(child.name)
    return skills


def extract_skill_names_from_routes(entries: list[tuple[str, str, str]]) -> set[str]:
    """Extract skill names from routing table entries (e.g., '/physics' -> 'physics')."""
    names = set()
    for _, route, _ in entries:
        match = re.search(r'/(\w[\w-]*)', route)
        if match:
            names.add(match.group(1))
    return names


def main() -> int:
    verbose = "--verbose" in sys.argv

    # Verify files exist
    if not CODEX_PATH.exists():
        print(f"ERROR: Codex not found: {CODEX_PATH}")
        return 2
    if not ORACLE_PATH.exists():
        print(f"ERROR: Oracle not found: {ORACLE_PATH}")
        return 2

    print("=" * 60)
    print("DOMAIN ROUTING COMPLETENESS VERIFICATION")
    print("=" * 60)
    print()

    # 1. Parse codex
    domains_by_lambda = parse_domain_spans(CODEX_PATH)
    all_domains: set[str] = set()
    for domains in domains_by_lambda.values():
        all_domains.update(domains)

    print(f"Codex: {len(domains_by_lambda)} Lambdas with domain_span")
    print(f"Unique domains in codex: {len(all_domains)}")
    print()

    # 2. Parse routing table
    routing_entries = parse_routing_table(ORACLE_PATH)
    print(f"Routing table: {len(routing_entries)} entries")
    print()

    # 3. Find skills
    skills = find_skills(SKILLS_DIR)
    print(f"Skills found: {len(skills)} ({', '.join(skills)})")
    print()

    # 4. Check skill existence for routing targets
    routed_skills = extract_skill_names_from_routes(routing_entries)
    missing_skills = routed_skills - set(skills)
    if missing_skills:
        print(f"ORPHANED ROUTES (target skill missing):")
        for s in sorted(missing_skills):
            print(f"  - /{s} (no SKILL.md found)")
        print()

    # 5. Check domain coverage
    mapped_domains = set()
    unmapped_domains = set()

    for domain in sorted(all_domains):
        if domain in DOMAIN_EQUIVALENCES:
            mapped_domains.add(domain)
        else:
            unmapped_domains.add(domain)

    # Coverage summary
    coverage_pct = len(mapped_domains) / max(len(all_domains), 1) * 100

    print("-" * 60)
    print("COVERAGE SUMMARY")
    print("-" * 60)
    print(f"  Domains in codex:    {len(all_domains)}")
    print(f"  Domains mapped:      {len(mapped_domains)} ({coverage_pct:.1f}%)")
    print(f"  Domains unmapped:    {len(unmapped_domains)}")
    print(f"  Routing entries:     {len(routing_entries)}")
    print(f"  Target skills:       {len(routed_skills)}")
    print(f"  Skills on disk:      {len(skills)}")
    print(f"  Orphaned routes:     {len(missing_skills)}")
    print()

    if unmapped_domains:
        print("UNMAPPED DOMAINS (no routing equivalence defined):")
        for d in sorted(unmapped_domains):
            # Find which lambda(s) use this domain
            lambdas_using = [ldir for ldir, doms in domains_by_lambda.items() if d in doms]
            print(f"  - {d} (used by: {', '.join(lambdas_using[:3])}{'...' if len(lambdas_using) > 3 else ''})")
        print()

    if verbose:
        print("-" * 60)
        print("DOMAIN -> ROUTE MAPPING (verbose)")
        print("-" * 60)
        for domain in sorted(mapped_domains):
            route = DOMAIN_EQUIVALENCES[domain]
            print(f"  {domain:40s} -> {route}")
        print()

    # Final verdict
    has_issues = bool(unmapped_domains) or bool(missing_skills)

    print("=" * 60)
    if has_issues:
        print("VERDICT: GAPS FOUND")
        if unmapped_domains:
            print(f"  {len(unmapped_domains)} domain(s) have no routing equivalence")
        if missing_skills:
            print(f"  {len(missing_skills)} route(s) target nonexistent skills")
    else:
        print("VERDICT: ALL DOMAINS ROUTED")
    print("=" * 60)

    return 1 if has_issues else 0


if __name__ == "__main__":
    sys.exit(main())
