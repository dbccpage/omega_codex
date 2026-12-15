"""
--- yaml
title: lexicon
file_name: lexicon.py
file_location: ~/anomalon/anomalon_kernel/domain/lexicon.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
THE LEXICON (Ubiquitous Language)

This module defines the Ubiquitous Language of the Anomalon Domain.
Every term here must have a precise, isomorphic mapping to the Rust Core.

Skills, families, constraints, and meta are views over morphisms.
Lexicon defines: SkillFamily (morphism tag), InvariantType (constraints
evaluated in verify() → Ω), SovereignRole (tier/role tag).
"""

from enum import Enum, auto

class SkillFamily(str, Enum):
    """
    LEVEL 2: SKILL FAMILIES (The Contexts).
    Groupings by Invariant.
    """
    EDUCATION = "education"             # Pedagogy, Curriculum, Student Learning
    INFRASTRUCTURE = "infrastructure"   # Database, Docker, Git, CI/CD
    COGNITION = "cognition"             # Thinking, Research, RAG, Physics, Mathematics
    GOVERNANCE = "governance"           # Sprint Management, Agile Rituals, Rules
    DEVELOPMENT = "development"         # Coding, Frameworks (React, FastAPI), Compilation
    VERIFICATION = "verification"       # Testing, Review, Linting, Debugging
    META = "meta"                       # Self-modification, Recursive Logic

class InvariantType(str, Enum):
    """
    LEVEL 4: CONSTRAINTS & INVARIANTS.
    The Laws of Physics for the Agent System.
    """
    ECONOMIC_FITNESS = "economic_fitness"   # Revenue > Cost (Thermodynamic Check)
    DIAMOND_HARDNESS = "diamond_hardness"   # Determinism > Probabilistic (Rust Verification)
    USAGE_DENSITY = "usage_density"         # Frequency of Use (Evolutionary Selection)
    RECURSIVE_DEPTH = "recursive_depth"     # Stack Depth Limit (Rule 009)
    SHEAF_CONDITION = "sheaf_condition"     # Global Consistency (Hole Detection)

class SovereignRole(str, Enum):
    """
    The Roles in the Sovereign Architecture.
    """
    ARCHITECT = "architect"         # High-level Design (Tier 0)
    MONKEY = "monkey"               # Generator / Noise (Tier 3)
    JESTER = "jester"               # Adversary (Tier 2)
    SENTINEL = "sentinel"           # Compressor / Guard (Tier 1)
    CARTOGRAPHER = "cartographer"   # Mapper (Tier 2)
    TEACHER = "teacher"             # Pedagogue (Tier 2)
    DEMIURGE = "demiurge"           # Creator / Meta-Agent (Tier 0)
