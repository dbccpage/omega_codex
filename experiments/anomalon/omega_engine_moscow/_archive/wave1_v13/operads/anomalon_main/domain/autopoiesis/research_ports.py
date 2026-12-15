"""Protocols and ports for research harnesses.

AuthorityEffect: None.
"""

from __future__ import annotations

from .research_evaluation_port import ResearchEvaluationPort
from .research_proposal_port import ResearchProposalPort
from .research_workspace_port import ResearchWorkspacePort

__all__ = [
    "ResearchEvaluationPort",
    "ResearchWorkspacePort",
    "ResearchProposalPort",
]
