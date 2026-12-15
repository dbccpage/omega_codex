"""
--- yaml
title: faculty_roster
file_name: faculty_roster.py
file_location: ~/anomalon/anomalon_kernel/application/services/research/faculty_roster.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Faculty Roster Loader

Discovers and loads faculty agents from the Anomalon hierarchy.
Maps agents to academic departments and specializations.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Optional

from backend.logging_config import get_logger

log = get_logger(__name__)


@dataclass
class FacultyMember:
    """A faculty agent with academic role."""

    agent_code: str
    display_name: str
    title: str  # Professor, Dr., Dean, Provost
    department: str
    specializations: list[str] = field(default_factory=list)
    model_tier: int = 3
    capabilities: list[str] = field(default_factory=list)

    # Research focus
    research_areas: list[str] = field(default_factory=list)
    methodological_strengths: list[str] = field(default_factory=list)

    # Administrative
    can_approve_projects: bool = False
    can_lead_reviews: bool = False
    max_concurrent_projects: int = 3

    def to_dict(self) -> dict[str, Any]:
        """Serialize to dictionary."""
        return {
            "agent_code": self.agent_code,
            "display_name": self.display_name,
            "title": self.title,
            "department": self.department,
            "specializations": self.specializations,
            "model_tier": self.model_tier,
            "capabilities": self.capabilities,
            "research_areas": self.research_areas,
            "can_approve_projects": self.can_approve_projects,
            "can_lead_reviews": self.can_lead_reviews,
        }


@dataclass
class Department:
    """Academic department with faculty roster."""

    code: str
    name: str
    faculty: list[FacultyMember] = field(default_factory=list)
    head: Optional[FacultyMember] = None

    def get_reviewers(self) -> list[FacultyMember]:
        """Get faculty members who can serve as reviewers."""
        return [f for f in self.faculty if f.can_lead_reviews]

    def get_by_specialization(self, specialization: str) -> list[FacultyMember]:
        """Get faculty with a specific specialization."""
        return [f for f in self.faculty if specialization.lower() in [s.lower() for s in f.specializations]]


class FacultyRosterLoader:
    """
    Loads faculty agents from the Anomalon hierarchy.

    Discovers agents in the university structure and organizes them
    by department and specialization.

    Usage:
        loader = FacultyRosterLoader(
            agents_dir=Path("prompts/agents/agents/anomalon")
        )
        roster = loader.load()
        math_faculty = roster.get_department("MATH")
    """

    # Default faculty definitions based on Noether University structure
    DEFAULT_FACULTY = [
        # Mathematics Department
        FacultyMember(
            agent_code="professor_gauss",
            display_name="Professor Gauss",
            title="Professor",
            department="MATH",
            specializations=["number_theory", "statistics", "analysis"],
            model_tier=2,
            research_areas=["mathematical_foundations", "probability_theory"],
            methodological_strengths=["proof_construction", "formal_verification"],
            can_lead_reviews=True,
        ),
        FacultyMember(
            agent_code="professor_hilbert",
            display_name="Professor Hilbert",
            title="Professor",
            department="MATH",
            specializations=["formal_systems", "logic", "foundations"],
            model_tier=2,
            research_areas=["axiomatic_systems", "mathematical_logic"],
            methodological_strengths=["abstraction", "generalization"],
            can_lead_reviews=True,
        ),
        # Physics Department
        FacultyMember(
            agent_code="professor_feynman",
            display_name="Professor Feynman",
            title="Professor",
            department="PHYS",
            specializations=["quantum_mechanics", "particle_physics", "qed"],
            model_tier=2,
            research_areas=["quantum_computing", "physical_simulation"],
            methodological_strengths=["intuitive_explanation", "diagram_methods"],
            can_lead_reviews=True,
        ),
        # Computer Science Department
        FacultyMember(
            agent_code="dr_turing",
            display_name="Dr. Turing",
            title="Dr.",
            department="CS",
            specializations=["computation_theory", "cryptography", "ai"],
            model_tier=2,
            research_areas=["machine_learning", "algorithmic_complexity"],
            methodological_strengths=["algorithm_design", "formal_analysis"],
            can_lead_reviews=True,
        ),
        # Philosophy Department
        FacultyMember(
            agent_code="professor_rawls",
            display_name="Professor Rawls",
            title="Professor",
            department="PHIL",
            specializations=["ethics", "political_philosophy", "justice"],
            model_tier=2,
            research_areas=["ethical_frameworks", "fairness_theory"],
            methodological_strengths=["ethical_analysis", "thought_experiments"],
            can_lead_reviews=True,
        ),
        # Statistics Department
        FacultyMember(
            agent_code="professor_bayesian",
            display_name="Professor Bayesian",
            title="Professor",
            department="STAT",
            specializations=["bayesian_inference", "decision_theory", "uncertainty"],
            model_tier=2,
            research_areas=["probabilistic_reasoning", "causal_inference"],
            methodological_strengths=["prior_elicitation", "model_selection"],
            can_lead_reviews=True,
        ),
        # Economics Department
        FacultyMember(
            agent_code="dr_nash",
            display_name="Dr. Nash",
            title="Dr.",
            department="ECON",
            specializations=["game_theory", "equilibrium_analysis", "strategic_behavior"],
            model_tier=2,
            research_areas=["mechanism_design", "auction_theory"],
            methodological_strengths=["equilibrium_analysis", "strategic_modeling"],
            can_lead_reviews=True,
        ),
        # Psychology Department
        FacultyMember(
            agent_code="dr_kahneman",
            display_name="Dr. Kahneman",
            title="Dr.",
            department="PSYCH",
            specializations=["cognitive_bias", "decision_making", "behavioral_economics"],
            model_tier=2,
            research_areas=["heuristics", "prospect_theory"],
            methodological_strengths=["experimental_design", "bias_identification"],
            can_lead_reviews=True,
        ),
        # Biology Department
        FacultyMember(
            agent_code="professor_darwin",
            display_name="Professor Darwin",
            title="Professor",
            department="BIO",
            specializations=["evolution", "natural_selection", "adaptation"],
            model_tier=2,
            research_areas=["evolutionary_algorithms", "fitness_landscapes"],
            methodological_strengths=["comparative_analysis", "selection_pressure"],
            can_lead_reviews=True,
        ),
        # Engineering Department
        FacultyMember(
            agent_code="dr_shannon",
            display_name="Dr. Shannon",
            title="Dr.",
            department="ENG",
            specializations=["information_theory", "communication", "signal_processing"],
            model_tier=2,
            research_areas=["channel_capacity", "coding_theory"],
            methodological_strengths=["system_modeling", "noise_analysis"],
            can_lead_reviews=True,
        ),
        # Dimensionality Reduction Specialist
        FacultyMember(
            agent_code="dr_dimensia",
            display_name="Dr. Dimensia",
            title="Dr.",
            department="MATH",
            specializations=["dimensionality_reduction", "manifold_learning", "pca"],
            model_tier=2,
            research_areas=["feature_extraction", "latent_space_analysis"],
            methodological_strengths=["visualization", "structure_discovery"],
            can_lead_reviews=True,
        ),
        # Administrative - Dean
        FacultyMember(
            agent_code="dean_noether",
            display_name="Dean Noether",
            title="Dean",
            department="ADMIN",
            specializations=["research_administration", "team_building", "resource_allocation"],
            model_tier=2,
            research_areas=["organizational_dynamics", "collaborative_research"],
            methodological_strengths=["coordination", "synthesis"],
            can_approve_projects=True,
            can_lead_reviews=True,
        ),
        # Administrative - Provost
        FacultyMember(
            agent_code="provost_leibniz",
            display_name="Provost Leibniz",
            title="Provost",
            department="ADMIN",
            specializations=["academic_governance", "strategic_planning", "quality_assurance"],
            model_tier=1,
            research_areas=["institutional_effectiveness", "academic_standards"],
            methodological_strengths=["policy_analysis", "final_judgment"],
            can_approve_projects=True,
            can_lead_reviews=True,
        ),
    ]

    def __init__(self, agents_dir: Optional[Path] = None):
        """
        Initialize the faculty roster loader.

        Args:
            agents_dir: Path to the agents directory. If None, uses defaults.
        """
        self.agents_dir = agents_dir
        self._faculty: list[FacultyMember] = []
        self._departments: dict[str, Department] = {}

    def load(self) -> "FacultyRoster":
        """
        Load faculty roster from configuration and/or agent files.

        Returns:
            FacultyRoster with all discovered faculty
        """
        # Start with default faculty
        self._faculty = self.DEFAULT_FACULTY.copy()

        # If agents directory provided, scan for additional agents
        if self.agents_dir and self.agents_dir.exists():
            self._scan_agents_directory()

        # Organize by department
        self._organize_by_department()

        log.info(
            "Faculty roster loaded",
            faculty_count=len(self._faculty),
            department_count=len(self._departments),
        )

        return FacultyRoster(
            faculty=self._faculty,
            departments=self._departments,
        )

    def _scan_agents_directory(self) -> None:
        """Scan agents directory for university faculty agents."""
        if self.agents_dir is None:
            return
        university_path = self.agents_dir / "curious_council" / "noether_university"
        if not university_path.exists():
            log.debug("University directory not found", path=str(university_path))
            return

        # Scan for agent markdown files
        for md_file in university_path.rglob("*.md"):
            try:
                faculty = self._parse_agent_file(md_file)
                if faculty:
                    # Check if we already have this agent
                    existing = [f for f in self._faculty if f.agent_code == faculty.agent_code]
                    if not existing:
                        self._faculty.append(faculty)
            except Exception as e:
                log.warning(
                    "Failed to parse agent file",
                    file=str(md_file),
                    error=str(e),
                )

    def _parse_agent_file(self, file_path: Path) -> Optional[FacultyMember]:
        """Parse an agent markdown file to extract faculty information."""
        content = file_path.read_text(encoding="utf-8")

        # Extract agent code from filename
        agent_code = file_path.stem

        # Look for title/name in the content
        name_match = re.search(r"^#\s+(.+)$", content, re.MULTILINE)
        display_name = name_match.group(1) if name_match else agent_code

        # Extract title
        title = "Dr."
        if "professor" in display_name.lower():
            title = "Professor"
        elif "dean" in display_name.lower():
            title = "Dean"
        elif "provost" in display_name.lower():
            title = "Provost"

        # Look for department hints
        department = "GENERAL"
        dept_patterns = {
            "MATH": ["math", "algebra", "geometry", "calculus", "number theory"],
            "PHYS": ["physics", "quantum", "particle", "mechanics"],
            "CS": ["computer", "algorithm", "computation", "programming"],
            "STAT": ["statistic", "probability", "bayesian", "inference"],
            "PHIL": ["philosophy", "ethics", "logic", "epistemology"],
            "ECON": ["economics", "game theory", "market", "auction"],
            "PSYCH": ["psychology", "cognitive", "behavioral", "bias"],
            "BIO": ["biology", "evolution", "genetic", "organism"],
            "ENG": ["engineering", "signal", "system", "design"],
        }

        content_lower = content.lower()
        for dept_code, patterns in dept_patterns.items():
            if any(p in content_lower for p in patterns):
                department = dept_code
                break

        # Extract specializations from keywords or sections
        specializations = []
        spec_match = re.search(
            r"(?:specializ|expert|focus)[^:]*:\s*(.+?)(?:\n\n|\Z)",
            content,
            re.IGNORECASE | re.DOTALL,
        )
        if spec_match:
            specs_text = spec_match.group(1)
            specializations = [
                s.strip().lower().replace(" ", "_") for s in re.split(r"[,\n\-•]", specs_text) if s.strip()
            ]

        return FacultyMember(
            agent_code=agent_code,
            display_name=display_name,
            title=title,
            department=department,
            specializations=specializations[:5],  # Limit to 5
            model_tier=3,
            can_lead_reviews=True,
        )

    def _organize_by_department(self) -> None:
        """Organize faculty into departments."""
        dept_names = {
            "MATH": "Mathematics",
            "PHYS": "Physics",
            "CS": "Computer Science",
            "STAT": "Statistics",
            "PHIL": "Philosophy",
            "ECON": "Economics",
            "PSYCH": "Psychology",
            "BIO": "Biology",
            "ENG": "Engineering",
            "ADMIN": "Administration",
            "GENERAL": "General Faculty",
        }

        for faculty in self._faculty:
            dept_code = faculty.department
            if dept_code not in self._departments:
                self._departments[dept_code] = Department(
                    code=dept_code,
                    name=dept_names.get(dept_code, dept_code),
                )

            self._departments[dept_code].faculty.append(faculty)

            # Set department head if this is a dean/chair
            if faculty.title in ["Dean", "Chair"]:
                self._departments[dept_code].head = faculty


@dataclass
class FacultyRoster:
    """Complete faculty roster organized by department."""

    faculty: list[FacultyMember] = field(default_factory=list)
    departments: dict[str, Department] = field(default_factory=dict)

    def get_faculty(self, agent_code: str) -> Optional[FacultyMember]:
        """Get faculty member by agent code."""
        for f in self.faculty:
            if f.agent_code == agent_code:
                return f
        return None

    def get_department(self, code: str) -> Optional[Department]:
        """Get department by code."""
        return self.departments.get(code)

    def get_reviewers_for_project(
        self,
        required_departments: Optional[list[str]] = None,
    ) -> list[FacultyMember]:
        """
        Get available reviewers for a project.

        Args:
            required_departments: List of required department codes

        Returns:
            List of faculty members who can review
        """
        reviewers = []
        target_depts = required_departments or list(self.departments.keys())

        for dept_code in target_depts:
            dept = self.departments.get(dept_code)
            if dept:
                reviewers.extend(dept.get_reviewers())

        return reviewers

    def get_by_specialization(self, specialization: str) -> list[FacultyMember]:
        """Get faculty with a specific specialization across all departments."""
        return [f for f in self.faculty if specialization.lower() in [s.lower() for s in f.specializations]]

    def get_project_approvers(self) -> list[FacultyMember]:
        """Get faculty who can approve projects."""
        return [f for f in self.faculty if f.can_approve_projects]

    def to_dict(self) -> dict[str, Any]:
        """Serialize roster to dictionary."""
        return {
            "faculty_count": len(self.faculty),
            "departments": {
                code: {
                    "name": dept.name,
                    "faculty_count": len(dept.faculty),
                    "head": dept.head.agent_code if dept.head else None,
                    "faculty": [f.agent_code for f in dept.faculty],
                }
                for code, dept in self.departments.items()
            },
            "faculty": [f.to_dict() for f in self.faculty],
        }
