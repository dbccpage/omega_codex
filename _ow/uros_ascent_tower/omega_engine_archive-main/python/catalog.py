"""
--- yaml
title: catalog
file_name: catalog.py
file_location: ~/anomalon/anomalon_kernel/domain/capabilities/catalog.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
THE CATALOG (Map of the Territory)

This module maps the legacy `.claude/skills` hierarchy (folders) to the
new Domain-Driven Design (Families and Meta-Levels).

Skills, skill families, constraints, and meta skills are all morphisms:
the catalog is morphism metadata (family, is_meta, invariants); the
implementation is the morphism (to_term, verify, call, harden).
See: .canon/skill_service_interface.md § Morphism unification.
"""

from typing import Dict, List, NamedTuple
from anomalon_kernel.domain.lexicon import SkillFamily, InvariantType

class SkillEntry(NamedTuple):
    family: SkillFamily
    is_meta: bool = False
    invariants: List[InvariantType] = []
    
# Mapping legacy folder names to Domain Families
SKILL_CATALOG: Dict[str, SkillEntry] = {
    # -----------------------------------------------------------------------
    # LEVEL 1: META-SKILLS (The Governance)
    # -----------------------------------------------------------------------
    "autoskill":            SkillEntry(SkillFamily.META, is_meta=True, invariants=[InvariantType.RECURSIVE_DEPTH]),
    "improve-autoskill":    SkillEntry(SkillFamily.META, is_meta=True),
    "verification-loop":    SkillEntry(SkillFamily.META, is_meta=True),
    "monkey":               SkillEntry(SkillFamily.META, is_meta=True), # Generator
    "jester":               SkillEntry(SkillFamily.META, is_meta=True), # Adversary
    "sentinel":             SkillEntry(SkillFamily.META, is_meta=True), # Compressor
    "omega-engine":         SkillEntry(SkillFamily.META, is_meta=True), # The Core Engine (or Cognition?)
    "green":                SkillEntry(SkillFamily.META, is_meta=True), # Evolution/Synthesis
    
    # -----------------------------------------------------------------------
    # LEVEL 2: SKILL FAMILIES (The Contexts)
    # -----------------------------------------------------------------------
    
    # EDUCATION FAMILY
    "education-engine":     SkillEntry(SkillFamily.EDUCATION),
    "student-learning":     SkillEntry(SkillFamily.EDUCATION),
    "pedagogy-improvement": SkillEntry(SkillFamily.EDUCATION),
    "domain-expert-template": SkillEntry(SkillFamily.EDUCATION), # Teaching?

    # INFRASTRUCTURE FAMILY
    "database-config":      SkillEntry(SkillFamily.INFRASTRUCTURE),
    "postgresql":           SkillEntry(SkillFamily.INFRASTRUCTURE),
    "alembic-migration":    SkillEntry(SkillFamily.INFRASTRUCTURE),
    "github":               SkillEntry(SkillFamily.INFRASTRUCTURE),
    "ci-cd":                SkillEntry(SkillFamily.INFRASTRUCTURE),
    "commands-reference":   SkillEntry(SkillFamily.INFRASTRUCTURE),
    
    # COGNITION FAMILY
    "mathematics":          SkillEntry(SkillFamily.COGNITION),
    "physics":              SkillEntry(SkillFamily.COGNITION),
    "cartographer":         SkillEntry(SkillFamily.COGNITION),
    "hella":                SkillEntry(SkillFamily.COGNITION), # HellaSwag/Reasoning?
    
    # GOVERNANCE FAMILY
    "sprint-execution":     SkillEntry(SkillFamily.GOVERNANCE),
    "sprint-planning":      SkillEntry(SkillFamily.GOVERNANCE),
    "sprint-retrospective": SkillEntry(SkillFamily.GOVERNANCE),
    "sprint-review":        SkillEntry(SkillFamily.GOVERNANCE),
    "master":               SkillEntry(SkillFamily.GOVERNANCE), # Master/Margarita context?
    "margarita":            SkillEntry(SkillFamily.GOVERNANCE),
    "woland":               SkillEntry(SkillFamily.GOVERNANCE),
    "koroviev":             SkillEntry(SkillFamily.GOVERNANCE),
    "behemoth":             SkillEntry(SkillFamily.GOVERNANCE), # The Retinue could comprise a family
    "retinue":              SkillEntry(SkillFamily.GOVERNANCE),
    "procurators":          SkillEntry(SkillFamily.GOVERNANCE),
    "yeshua":               SkillEntry(SkillFamily.GOVERNANCE),
    
    # DEVELOPMENT FAMILY
    "react":                SkillEntry(SkillFamily.DEVELOPMENT),
    "fastapi":              SkillEntry(SkillFamily.DEVELOPMENT),
    "pydantic-models":      SkillEntry(SkillFamily.DEVELOPMENT),
    "rust-catkit":          SkillEntry(SkillFamily.DEVELOPMENT),
    "compile-saga":         SkillEntry(SkillFamily.DEVELOPMENT),
    "anomalon-kernel-patterns": SkillEntry(SkillFamily.DEVELOPMENT),
    
    # VERIFICATION FAMILY
    "run-tests":            SkillEntry(SkillFamily.VERIFICATION, invariants=[InvariantType.DIAMOND_HARDNESS]),
    "write-unit-tests":     SkillEntry(SkillFamily.VERIFICATION),
    "debug":                SkillEntry(SkillFamily.VERIFICATION),
    "lint":                 SkillEntry(SkillFamily.VERIFICATION),
    "systematic-debugging": SkillEntry(SkillFamily.VERIFICATION),
    "code-review":          SkillEntry(SkillFamily.VERIFICATION),
    "review-agents":        SkillEntry(SkillFamily.VERIFICATION),
    "review-skills":        SkillEntry(SkillFamily.VERIFICATION),
    "anomalon-kernel-testing": SkillEntry(SkillFamily.VERIFICATION),
    
    # UNCATEGORIZED / SHARED
    "_shared":              SkillEntry(SkillFamily.INFRASTRUCTURE),
    "_templates":           SkillEntry(SkillFamily.INFRASTRUCTURE),
}
