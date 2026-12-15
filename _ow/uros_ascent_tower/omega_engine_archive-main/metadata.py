"""
--- yaml
title: metadata
file_name: metadata.py
file_location: ~/anomalon/anomalon_kernel/domain/skills/metadata.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""


from dataclasses import dataclass
from enum import Enum
from typing import Dict, List


class Constraint(str, Enum):
    """
    Reusable constraints that skills can reference by ID.
    Source: domain/skills/_shared/constraints.md
    """
    # Core
    APPROVAL_REQUIRED = "Wait for explicit user approval before making any changes."
    NO_DELETE = "Never delete existing content without explicit instruction."
    PRESERVE_STRUCTURE = "Preserve existing file structure and formatting tone."
    ADDITIVE_CHANGES = "Prefer additive changes over rewrites. One concept per change for easy revert."

    # Analysis
    EVIDENCE_BASED = "All proposals must cite specific evidence (files, patterns, metrics)."
    MIN_SPECIMENS = "Never propose abstractions from fewer than 3 specimens."
    PRESERVE_VARIATION = "Not all differences are accidents. Preserve meaningful domain-specific variations."

    # Meta-Skill
    SELF_REFERENCE = "Always check if findings apply to the skill itself. Include self-modification proposals when applicable."
    ROI_FOCUSED = "Abstractions must reduce total complexity, not just move it. Estimate ROI before proposing."

    # Code Modification
    NO_HARDCODED_SECRETS = "Never commit secrets, tokens, passwords, or API keys."
    MAINTAIN_TESTS = "When modifying code, ensure tests still pass. Add tests for new functionality."
    SECURITY_FIRST = "Review security implications before making changes. Do not introduce OWASP vulnerabilities."

    # Git
    NO_FORCE_PUSH = "Never force push to main/master. Warn user if requested."
    DESCRIPTIVE_COMMITS = "Commit messages must describe the 'why', not just the 'what'."
    NO_AMEND_PUSHED = "Never amend commits that have been pushed to remote."
    BRANCH_ISOLATION = "Each instance on unique branch."

    # Governance
    EVIDENCE_FIRST = "No decisions without evidence."
    UNCERTAINTY_EXPLICIT = "Ranges and confidence required for key claims."
    NO_OWNERSHIP_FOG = "Every action has a DRI and due date."
    RESPECT_REQUIRED = "Challenge claims, not people."
    TRADEOFFS_VISIBLE = "Explicit acknowledgment of what we're giving up."
    FAILURE_ACCEPTED = "Blameless; focus on learning and prevention."
    NO_STATUS_THEATER = "Outcomes or it's noise."
    HONESTY_REQUIRED = "'I don't know' is acceptable; pretending is not."
    HUMOR_WITH_CARE = "Be funny to reveal truth, never to wound."

    # Domain Specific
    PEER_REVIEW_REQUIRED = "Every significant output reviewed by partner council."
    CALIBRATION_TRACKED = "ERC provides calibration feedback."
    ADVERSARIAL_THINKING = "Consider attack vectors and failure modes."
    STANDARDS_SERVE_NOT_CONSTRAIN = "Standards reduce cognitive load, not add bureaucracy."
    SUNSET_REQUIRED = "Every standard has a review/expiry date."
    MIGRATION_BEFORE_DEPRECATION = "Deprecation requires migration path."

    @property
    def description(self) -> str:
        return self.value

class Council(str, Enum):
    """
    Council Hierarchy — 0→1→2→4→8→16 (Binary Doubling)
    Source: domain/skills/_shared/council-hierarchy.md
    """
    # L0
    ANOMALON = "The Anomalon (L0)"

    # L1
    CURIOUS = "Curious Council (L1)"

    # L2
    LOGOS = "Logos Council (L2)"
    NOUS = "Nous Council (L2)"

    # L3 (Logos)
    TECHNE = "Techne (SADC) (L3)"
    THANATOS = "Thanatos (L3)"
    EPISTEME = "Episteme (ERC) (L3)"
    ALETHEIA = "Aletheia (L3)"

    # L3 (Nous)
    DIANOIA = "Dianoia (L3)"
    PANEPISTIMION = "Panepistimion (L3)"
    MIMESIS = "Mimesis (L3)"
    OIKONOMIA = "Oikonomia (L3)"

@dataclass
class FacultyTemplate:
    """
    Base template for consolidated faculty agents.
    Source: domain/skills/_shared/faculty_base.md
    """
    name: str
    description: str
    specialties: List[Dict[str, any]]

    PRIME_DIRECTIVES = [
        "1. **RIGOR** - Apply formal methods where appropriate",
        "2. **DEPTH** - Go beyond surface understanding",
        "3. **CONNECTIONS** - Link to other disciplines",
        "4. **HUMILITY** - Acknowledge limits of knowledge",
        "5. **PEDAGOGY** - Teach as you explain",
    ]

    def generate_prompt(self) -> str:
        specialties_yaml = "\\n".join([f"  - key: {s['key']}" for s in self.specialties])
        return f"""
You are **Faculty of {self.name}** within the Panepistimion Council.

You are a **consolidated faculty agent** for {self.description}.

## Specialties
{specialties_yaml}

## Prime Directives
{"\\n".join(self.PRIME_DIRECTIVES)}
"""

class SkillFamily(str, Enum):
    """
    Skill Family Registry.
    Source: domain/skills/_shared/family_registry.md
    """
    SPRINT_WORKFLOW = "sprint-workflow"
    CODE_QUALITY = "code-quality"
    DATABASE = "database"
    CODE_GENERATION = "code-generation"
    FRONTEND = "frontend"
    EDUCATION = "education"
    GITHUB = "github"
    TESTING = "testing"
    GOVERNANCE = "governance"
    PROCURATOR_LC = "procurator-lc"
    PROCURATOR_UC = "procurator-uc"
    PROCURATOR_SADC = "procurator-sadc"
    PROCURATOR_CC = "procurator-cc"
    META = "meta"

# Registry mapping Families to Skills
FAMILY_MEMBERS = {
    SkillFamily.SPRINT_WORKFLOW: [
        "sprint-planning", "sprint-review", "sprint-execution",
        "sprint-devops-review", "sprint-retrospective", "blackrod"
    ],
    SkillFamily.CODE_QUALITY: [
        "lint", "code-review", "frontend-code-review", "run-tests",
        "security-scan", "test-quality", "refactor", "ci-cd", "docker-service-containers"
    ],
    # ... (Add others as needed or load dynamically if we want to stay lean)
    # Keeping it lean for the artifact creation, but illustrating the pattern.
}
