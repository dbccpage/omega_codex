"""
Research Orchestration Module

Provides orchestration infrastructure for university research projects:
- ResearchConstructionOrchestrator: Builds research projects through 7 phases
- PeerReviewOrchestrator: Manages multi-department peer review workflows
- FacultyRosterLoader: Discovers and assigns faculty agents
- ResearchService: High-level lifecycle management

Uses the cognitive_warfare database for all research data.
Mirrors the Sprint Construction Orchestrator for academic workflows.
"""

from anomalon_kernel.application.services.research.construction import (
    CONSTRUCTION_PHASE_CONFIGS,
    ResearchConstructionOrchestrator,
    ResearchConstructionState,
)
from anomalon_kernel.application.services.research.db import (
    Base,
    get_db,
    get_research_engine,
    get_research_session,
    init_research_db,
)
from anomalon_kernel.application.services.research.faculty_roster import (
    Department,
    FacultyMember,
    FacultyRoster,
    FacultyRosterLoader,
)
from anomalon_kernel.application.services.research.models import (
    DepartmentReview,
    PeerReview,
    ResearchArtifact,
    ResearchIssue,
    ResearchPhase,
    ResearchProject,
)
from anomalon_kernel.application.services.research.peer_review import (
    DepartmentReviewResult,
    PeerReviewOrchestrator,
    PeerReviewState,
)
from anomalon_kernel.application.services.research.phases import (
    CONSTRUCTION_PHASE_ORDER,
    EXECUTION_PHASE_ORDER,
    PEER_REVIEW_PHASE_ORDER,
    UNIVERSITY_DEPARTMENTS,
    PeerReviewPhase,
    ResearchConstructionPhase,
    ResearchExecutionPhase,
)
from anomalon_kernel.application.services.research.service import ResearchService

__all__ = [
    # Database
    "Base",
    "get_db",
    "get_research_session",
    "get_research_engine",
    "init_research_db",
    # Models
    "ResearchProject",
    "ResearchPhase",
    "PeerReview",
    "DepartmentReview",
    "ResearchIssue",
    "ResearchArtifact",
    # Phase enums
    "ResearchConstructionPhase",
    "ResearchExecutionPhase",
    "PeerReviewPhase",
    # Phase ordering
    "CONSTRUCTION_PHASE_ORDER",
    "EXECUTION_PHASE_ORDER",
    "PEER_REVIEW_PHASE_ORDER",
    "UNIVERSITY_DEPARTMENTS",
    # Construction
    "ResearchConstructionOrchestrator",
    "ResearchConstructionState",
    "CONSTRUCTION_PHASE_CONFIGS",
    # Peer Review
    "PeerReviewOrchestrator",
    "PeerReviewState",
    "DepartmentReviewResult",
    # Faculty
    "FacultyRosterLoader",
    "FacultyRoster",
    "FacultyMember",
    "Department",
    # Service
    "ResearchService",
]
