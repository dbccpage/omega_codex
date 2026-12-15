"""
--- yaml
title: domain_taxonomy
file_name: domain_taxonomy.py
file_location: ~/anomalon/anomalon_kernel/domain/domain_taxonomy.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Domain Taxonomy & Content Routing

Keyword-based domain detection for pedagogical content. Identifies which expert domain
(physics, mathematics, etc.) content belongs to, enabling automated routing to the
appropriate verification skill and agent (physics-prof, math-prof, etc.).

Scores domains by keyword frequency and assigns confidence levels.
Handles multi-domain content with explicit cross-domain flagging.

Tier: Domain (pre-pipeline)
"""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from typing import DefaultDict
from collections import defaultdict
import re

__all__ = [
    "ExpertDomain",
    "DomainAssignment",
    "DomainTaxonomy",
    "detect_domains",
]


class ExpertDomain(str, Enum):
    """Expert domains for content routing."""

    # Physics domains
    QUANTUM_MECHANICS = "quantum_mechanics"
    QUANTUM_FIELD_THEORY = "quantum_field_theory"
    QUANTUM_GRAVITY = "quantum_gravity"
    CONFORMAL_FIELD_THEORY = "conformal_field_theory"
    QUANTUM_COMPUTING = "quantum_computing"
    RELATIVITY = "relativity"
    THERMODYNAMICS = "thermodynamics"

    # Mathematics domains
    CATEGORY_THEORY = "category_theory"
    TOPOS_THEORY = "topos_theory"
    HOMOLOGICAL_ALGEBRA = "homological_algebra"
    FORMAL_LOGIC = "formal_logic"
    REAL_ANALYSIS = "real_analysis"
    ABSTRACT_ALGEBRA = "abstract_algebra"
    ALGEBRAIC_TOPOLOGY = "algebraic_topology"
    DISCRETE_MATHEMATICS = "discrete_mathematics"
    COMPUTATIONAL_METHODS = "computational_methods"

    # Cross-domain
    MATHEMATICAL_PHYSICS = "mathematical_physics"
    FOUNDATIONAL_MATHEMATICS = "foundational_mathematics"


@dataclass
class DomainAssignment:
    """Result of domain detection for a piece of content."""

    primary_domain: ExpertDomain
    """Primary domain (highest confidence)."""

    all_domains: dict[ExpertDomain, float] = field(default_factory=dict)
    """All detected domains with confidence scores [0.0, 1.0]."""

    is_multidomain: bool = False
    """True if multiple domains detected with significant confidence."""

    cross_domain_flags: list[str] = field(default_factory=list)
    """Warnings about cross-domain interactions or tension."""

    keywords_matched: dict[ExpertDomain, list[str]] = field(default_factory=dict)
    """Keywords that triggered each domain detection."""

    def __repr__(self) -> str:
        """Formatted representation."""
        conf = self.all_domains.get(self.primary_domain, 0.0)
        return (
            f"DomainAssignment(primary={self.primary_domain}, "
            f"confidence={conf:.2f}, multidomain={self.is_multidomain})"
        )


class DomainTaxonomy:
    """
    Keyword-based taxonomy for detecting expert domains in content.

    Maintains lexicons per domain; scores content against all domains
    to enable automatic routing to verification skills.
    """

    def __init__(self) -> None:
        """Initialize domain lexicons."""
        self._lexicons = self._build_lexicons()

    @staticmethod
    def _build_lexicons() -> dict[ExpertDomain, set[str]]:
        """Build keyword lexicons per domain."""
        return {
            # Quantum Mechanics
            ExpertDomain.QUANTUM_MECHANICS: {
                "schrödinger",
                "hamiltonian",
                "eigenvalue",
                "eigenstate",
                "measurement",
                "collapse",
                "superposition",
                "entanglement",
                "bell",
                "epr",
                "decoherence",
                "hilbert space",
                "operator",
                "observable",
                "commutator",
                "anticommutator",
                "pauli matrices",
                "spinor",
                "dirac",
                "wavefunction",
                "probability amplitude",
                "expectation value",
                "uncertainty principle",
                "quantization",
                "canonical quantization",
                "pilot wave",
                "many-worlds",
                "born rule",
            },
            # Quantum Field Theory
            ExpertDomain.QUANTUM_FIELD_THEORY: {
                "lagrangian",
                "hamiltonian density",
                "feynman diagram",
                "propagator",
                "vertex",
                "coupling constant",
                "renormalization",
                "divergence",
                "counterterm",
                "fock space",
                "creation operator",
                "annihilation operator",
                "gauge invariance",
                "yang-mills",
                "qcd",
                "standard model",
                "higgs",
                "electroweak",
                "asymptotic freedom",
                "running coupling",
                "beta function",
                "anomaly",
                "ward identity",
                "green's function",
                "perturbation theory",
                "loop integral",
            },
            # Quantum Gravity
            ExpertDomain.QUANTUM_GRAVITY: {
                "spacetime",
                "einstein equation",
                "metric tensor",
                "curvature",
                "riemann tensor",
                "ricci tensor",
                "scalar curvature",
                "geodesic",
                "black hole",
                "event horizon",
                "singularity",
                "hawking radiation",
                "information paradox",
                "loop quantum gravity",
                "spin network",
                "string theory",
                "worldsheet",
                "adscft",
                "holography",
                "holographic principle",
                "area quantization",
                "wheeler-dewitt",
                "semiclassical gravity",
                "graviton",
                "planck scale",
            },
            # Conformal Field Theory
            ExpertDomain.CONFORMAL_FIELD_THEORY: {
                "conformal invariance",
                "conformal dimension",
                "scaling dimension",
                "central charge",
                "virasoro",
                "operator product expansion",
                "opc",
                "three-point function",
                "crossing equation",
                "bootstrap",
                "primary field",
                "descendant",
                "highest-weight",
                "unitarity bound",
                "modular invariance",
                "ising",
                "critical phenomena",
                "phase transition",
                "correlation function",
            },
            # Quantum Computing
            ExpertDomain.QUANTUM_COMPUTING: {
                "qubit",
                "quantum gate",
                "unitary",
                "quantum circuit",
                "quantum algorithm",
                "shor",
                "grover",
                "qaoa",
                "vqe",
                "quantum error correction",
                "surface code",
                "topological",
                "anyons",
                "braiding",
                "quantum simulation",
                "bell pair",
                "ghz state",
                "w state",
                "entanglement entropy",
                "quantum mutual information",
                "fidelity",
                "fault tolerance",
                "logical qubit",
            },
            # Relativity
            ExpertDomain.RELATIVITY: {
                "special relativity",
                "general relativity",
                "lorentz invariance",
                "covariance",
                "timelike",
                "spacelike",
                "null",
                "light cone",
                "proper time",
                "4-vector",
                "minkowski",
                "riemannian geometry",
                "gravitational wave",
                "ligo",
                "metric signature",
                "christoffel symbol",
                "geodesic equation",
            },
            # Thermodynamics
            ExpertDomain.THERMODYNAMICS: {
                "entropy",
                "temperature",
                "free energy",
                "partition function",
                "phase transition",
                "critical point",
                "symmetry breaking",
                "equilibrium",
                "reversible",
                "irreversible",
                "boltzmann",
                "gibbs",
                "microcanonical",
                "canonical ensemble",
                "grand-canonical",
                "chemical potential",
                "first law",
                "second law",
            },
            # Category Theory
            ExpertDomain.CATEGORY_THEORY: {
                "category",
                "functor",
                "natural transformation",
                "adjoint",
                "adjunction",
                "universal property",
                "morphism",
                "composition",
                "identity",
                "yoneda lemma",
                "yoneda embedding",
                "limit",
                "colimit",
                "pullback",
                "pushout",
                "product",
                "coproduct",
                "functor category",
                "equivalence",
                "skeletal",
                "abelian category",
                "derived category",
            },
            # Topos Theory
            ExpertDomain.TOPOS_THEORY: {
                "topos",
                "elementary topos",
                "grothendieck topos",
                "cartesian closed",
                "subobject classifier",
                "power object",
                "sheaf",
                "presheaf",
                "grothendieck topology",
                "coverage",
                "descent",
                "glueing",
                "internal language",
                "internal logic",
                "geometric morphism",
                "intuitionistic logic",
                "constructive",
            },
            # Homological Algebra
            ExpertDomain.HOMOLOGICAL_ALGEBRA: {
                "homology",
                "cohomology",
                "chain complex",
                "exact sequence",
                "short exact",
                "long exact",
                "derived functor",
                "ext functor",
                "tor functor",
                "spectral sequence",
                "universal coefficient theorem",
                "homological dimension",
                "projective resolution",
                "injective resolution",
                "quasi-isomorphism",
                "derived equivalence",
                "homological mirror symmetry",
                "persistent homology",
            },
            # Formal Logic
            ExpertDomain.FORMAL_LOGIC: {
                "predicate calculus",
                "propositional logic",
                "quantifier",
                "inference rule",
                "proof",
                "theorem",
                "axiom",
                "model",
                "soundness",
                "completeness",
                "consistency",
                "gödel",
                "constructive",
                "intuitionistic",
                "classical logic",
                "type theory",
                "dependent type",
                "homotopy type theory",
                "univalence",
                "proof assistant",
            },
            # Real Analysis
            ExpertDomain.REAL_ANALYSIS: {
                "limit",
                "continuity",
                "differentiable",
                "derivative",
                "integral",
                "lebesgue",
                "measure",
                "convergence",
                "uniform convergence",
                "pointwise convergence",
                "sequence",
                "series",
                "norm",
                "metric",
                "complete",
                "compact",
                "connected",
                "cauchy",
            },
            # Abstract Algebra
            ExpertDomain.ABSTRACT_ALGEBRA: {
                "group",
                "ring",
                "field",
                "module",
                "vector space",
                "ideal",
                "polynomial",
                "extension",
                "galois theory",
                "representation theory",
                "character",
                "tensor product",
                "homomorphism",
                "isomorphism",
                "subgroup",
                "quotient",
                "direct sum",
                "semisimple",
            },
            # Algebraic Topology
            ExpertDomain.ALGEBRAIC_TOPOLOGY: {
                "fundamental group",
                "homotopy",
                "homotopy group",
                "covering space",
                "universal cover",
                "manifold",
                "simplicial",
                "cw complex",
                "cellular",
                "singular homology",
                "stokes theorem",
                "de rham cohomology",
                "differential form",
                "morse theory",
                "critical point",
                "gradient flow",
            },
            # Discrete Mathematics
            ExpertDomain.DISCRETE_MATHEMATICS: {
                "graph",
                "tree",
                "combinatorics",
                "binomial",
                "permutation",
                "symmetry",
                "boolean algebra",
                "lattice",
                "generating function",
                "recurrence",
                "algorithm",
                "complexity",
                "big-o",
                "dynamic programming",
            },
            # Computational Methods
            ExpertDomain.COMPUTATIONAL_METHODS: {
                "algorithm",
                "complexity class",
                "recursion",
                "computability",
                "turing machine",
                "halting problem",
                "proof assistant",
                "formalization",
                "mechanized proof",
                "verification",
                "approximation",
                "numerical",
                "finite element",
                "convergence analysis",
            },
        }

    def detect_domains(self, content: str) -> DomainAssignment:
        """
        Detect expert domains in content.

        Args:
            content: Text to analyze (lesson section, proof, derivation, etc.)

        Returns:
            DomainAssignment with primary domain, confidence scores, and flags.
        """
        # Normalize content
        normalized = content.lower()
        normalized = re.sub(r"[^\w\s]", " ", normalized)  # Remove punctuation
        tokens = normalized.split()
        token_set = set(tokens)

        # Score each domain
        scores: DefaultDict[ExpertDomain, float] = defaultdict(float)
        matched_keywords: dict[ExpertDomain, list[str]] = defaultdict(list)

        for domain, lexicon in self._lexicons.items():
            for keyword in lexicon:
                # Multi-word keywords: check in token sequence
                if " " in keyword:
                    keyword_tokens = keyword.split()
                    # Simple sliding window check
                    if any(
                        tokens[i : i + len(keyword_tokens)] == keyword_tokens
                        for i in range(len(tokens) - len(keyword_tokens) + 1)
                    ):
                        scores[domain] += 1.0
                        matched_keywords[domain].append(keyword)
                else:
                    # Single-word keyword: fast set lookup
                    if keyword in token_set:
                        scores[domain] += 1.0
                        matched_keywords[domain].append(keyword)

        # Normalize scores by content length (avoid bias toward longer content)
        content_len = max(len(tokens), 1)
        for domain in scores:
            scores[domain] /= content_len

        if not scores:
            # No domain detected; default to mathematical physics
            return DomainAssignment(
                primary_domain=ExpertDomain.MATHEMATICAL_PHYSICS,
                all_domains={ExpertDomain.MATHEMATICAL_PHYSICS: 0.0},
                is_multidomain=False,
                keywords_matched={},
            )

        # Find primary domain
        primary = max(scores, key=scores.get)
        confidence = scores[primary]

        # Detect multidomain (multiple significant domains)
        significant_domains = {d: s for d, s in scores.items() if s >= 0.1}
        is_multidomain = len(significant_domains) > 1

        # Flag cross-domain issues
        cross_flags = self._detect_cross_domain_conflicts(
            significant_domains, matched_keywords
        )

        return DomainAssignment(
            primary_domain=primary,
            all_domains=dict(scores),
            is_multidomain=is_multidomain,
            cross_domain_flags=cross_flags,
            keywords_matched={
                d: matched_keywords[d] for d in significant_domains
            },
        )

    @staticmethod
    def _detect_cross_domain_conflicts(
        domains: dict[ExpertDomain, float],
        keywords: dict[ExpertDomain, list[str]],
    ) -> list[str]:
        """
        Morphism: (Domains x Keywords) -> [Flags]
        Laws: Commutative on domain order; Idempotent.
        """
        flags = []
        THRESHOLD = 0.1  # Significant domain threshold

        # If both physics and math are high, note the cross-domain nature
        physics_domains = {
            ExpertDomain.QUANTUM_MECHANICS,
            ExpertDomain.QUANTUM_FIELD_THEORY,
            ExpertDomain.QUANTUM_GRAVITY,
            ExpertDomain.CONFORMAL_FIELD_THEORY,
            ExpertDomain.QUANTUM_COMPUTING,
            ExpertDomain.RELATIVITY,
            ExpertDomain.THERMODYNAMICS,
        }
        math_domains = {
            ExpertDomain.CATEGORY_THEORY,
            ExpertDomain.TOPOS_THEORY,
            ExpertDomain.HOMOLOGICAL_ALGEBRA,
            ExpertDomain.FORMAL_LOGIC,
            ExpertDomain.REAL_ANALYSIS,
            ExpertDomain.ABSTRACT_ALGEBRA,
            ExpertDomain.ALGEBRAIC_TOPOLOGY,
            ExpertDomain.DISCRETE_MATHEMATICS,
            ExpertDomain.COMPUTATIONAL_METHODS,
        }

        physics_present = any(d in domains for d in physics_domains)
        math_present = any(d in domains for d in math_domains)

        if physics_present and math_present:
            flags.append(
                "Cross-domain detected: physics + mathematics. "
                "Coordinate physics-prof and math-prof for verification."
            )

        # Quantum + CFT: special case (both high-level)
        if (
            domains.get(ExpertDomain.QUANTUM_COMPUTING, 0.0) > THRESHOLD
            and domains.get(ExpertDomain.CONFORMAL_FIELD_THEORY, 0.0) > THRESHOLD
        ):
            flags.append(
                "QC + CFT detected: ensure topological QC and anyonic braiding are compatible."
            )

        # QG + QFT: fundamental junction
        if (
            domains.get(ExpertDomain.QUANTUM_GRAVITY, 0.0) > THRESHOLD
            and domains.get(ExpertDomain.QUANTUM_FIELD_THEORY, 0.0) > THRESHOLD
        ):
            flags.append(
                "QG + QFT boundary detected: verify renormalization in curved spacetime."
            )

        return flags


# Module-level instance
_default_taxonomy = DomainTaxonomy()


def detect_domains(content: str) -> DomainAssignment:
    """
    Morphism: Content -> DomainAssignment
    Laws: Deterministic classification based on keyword frequency.
    
    Convenience function using default taxonomy.
    """
    return _default_taxonomy.detect_domains(content)
