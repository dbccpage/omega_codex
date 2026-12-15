"""
--- yaml
title: phases
file_name: phases.py
file_location: ~/anomalon/anomalon_kernel/application/services/research/phases.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""
Research Phase Definitions

Defines the phases for research orchestration workflows:
- ResearchConstructionPhase: Building a research project
- ResearchExecutionPhase: Executing research work
- PeerReviewPhase: Managing peer review process
"""

from enum import Enum


class ResearchConstructionPhase(Enum):
    """
    Phases for constructing a research project.

    Maps to Sprint Construction phases:
    - PROPOSAL_TRIAGE ~ STORY_GROOMING (initial assessment)
    - LITERATURE_SCOPING ~ REQUIREMENTS_ANALYSIS (gathering context)
    - METHODOLOGY_DESIGN ~ ARCHITECTURE_DESIGN (planning approach)
    - TEAM_ASSEMBLY ~ TASK_BREAKDOWN (resource allocation)
    - RESOURCE_PLANNING ~ SPRINT_PLANNING (logistics)
    - ETHICS_REVIEW ~ SECURITY_REVIEW (compliance)
    - CHARTER_APPROVAL ~ SPRINT_APPROVAL (final approval)
    """

    PROPOSAL_TRIAGE = "proposal_triage"
    LITERATURE_SCOPING = "literature_scoping"
    METHODOLOGY_DESIGN = "methodology_design"
    TEAM_ASSEMBLY = "team_assembly"
    RESOURCE_PLANNING = "resource_planning"
    ETHICS_REVIEW = "ethics_review"
    CHARTER_APPROVAL = "charter_approval"


class ResearchExecutionPhase(Enum):
    """
    Phases for executing research work.

    These represent the core research lifecycle:
    - LITERATURE_REVIEW: Comprehensive literature analysis
    - METHODOLOGY: Detailed method development
    - DATA_COLLECTION: Gathering data/running experiments
    - ANALYSIS: Processing and analyzing results
    - WRITING: Manuscript preparation
    - PEER_REVIEW: External/internal review (sub-orchestrator)
    - PUBLICATION: Journal submission and revision
    - DISSEMINATION: Conference presentations, public outreach
    """

    LITERATURE_REVIEW = "literature_review"
    METHODOLOGY = "methodology"
    DATA_COLLECTION = "data_collection"
    ANALYSIS = "analysis"
    WRITING = "writing"
    PEER_REVIEW = "peer_review"
    PUBLICATION = "publication"
    DISSEMINATION = "dissemination"


class PeerReviewPhase(Enum):
    """
    Phases for the peer review sub-process.

    Manages multi-department parallel review:
    - REVIEW_PLANNING: Assign departments and reviewers
    - DEPARTMENT_REVIEW: 9 parallel department reviews
    - SYNTHESIS: Aggregate feedback from all departments
    - AUTHOR_RESPONSE: Authors address reviewer comments
    - REVISION: Incorporate changes
    - FINAL_APPROVAL: Final sign-off
    """

    REVIEW_PLANNING = "review_planning"
    DEPARTMENT_REVIEW = "department_review"
    SYNTHESIS = "synthesis"
    AUTHOR_RESPONSE = "author_response"
    REVISION = "revision"
    FINAL_APPROVAL = "final_approval"


# Phase ordering for linear progression
CONSTRUCTION_PHASE_ORDER = [
    ResearchConstructionPhase.PROPOSAL_TRIAGE,
    ResearchConstructionPhase.LITERATURE_SCOPING,
    ResearchConstructionPhase.METHODOLOGY_DESIGN,
    ResearchConstructionPhase.TEAM_ASSEMBLY,
    ResearchConstructionPhase.RESOURCE_PLANNING,
    ResearchConstructionPhase.ETHICS_REVIEW,
    ResearchConstructionPhase.CHARTER_APPROVAL,
]

EXECUTION_PHASE_ORDER = [
    ResearchExecutionPhase.LITERATURE_REVIEW,
    ResearchExecutionPhase.METHODOLOGY,
    ResearchExecutionPhase.DATA_COLLECTION,
    ResearchExecutionPhase.ANALYSIS,
    ResearchExecutionPhase.WRITING,
    ResearchExecutionPhase.PEER_REVIEW,
    ResearchExecutionPhase.PUBLICATION,
    ResearchExecutionPhase.DISSEMINATION,
]

PEER_REVIEW_PHASE_ORDER = [
    PeerReviewPhase.REVIEW_PLANNING,
    PeerReviewPhase.DEPARTMENT_REVIEW,
    PeerReviewPhase.SYNTHESIS,
    PeerReviewPhase.AUTHOR_RESPONSE,
    PeerReviewPhase.REVISION,
    PeerReviewPhase.FINAL_APPROVAL,
]


# Department codes for peer review
UNIVERSITY_DEPARTMENTS = [
    "MATH",  # Mathematics
    "PHYS",  # Physics
    "CS",  # Computer Science
    "PHIL",  # Philosophy
    "STAT",  # Statistics
    "ECON",  # Economics
    "PSYCH",  # Psychology
    "BIO",  # Biology
    "ENG",  # Engineering
]
