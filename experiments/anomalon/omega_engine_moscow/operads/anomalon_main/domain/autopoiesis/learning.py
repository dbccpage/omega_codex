from __future__ import annotations

"""Evidence-bound learning contracts. AuthorityEffect: None."""
import hashlib
import json
from contextlib import AbstractContextManager
from dataclasses import asdict, dataclass
from typing import Iterable, Protocol, Sequence
from .ports import ArtifactLocation, HarvestVaultPort
from .learning_support import canonical
from .learning_support import digest
from .learning_support import artifact_text_digest
from .learning_support import LEARNER_VERSION
from .learning_support import KINDS
from .learning_support import OUTCOMES
from .evidence_source import EvidenceSource
from .learning_episode_v1 import LearningEpisodeV1
from .parent_budget import ParentBudget
from .caller_context import CallerContext
from .learning_blocked import LearningBlocked
from .file_change import FileChange
from .learning_candidate import LearningCandidate
from .evaluation_case import EvaluationCase
from .evaluation_observation import EvaluationObservation
from .proposer_port import ProposerPort
from .evaluation_port import EvaluationPort
from .publisher_port import PublisherPort
from .reviewed_lesson import ReviewedLesson
from .learning_session_port import LearningSessionPort
from .learning_store_port import LearningStorePort
from .learning_workspace_port import LearningWorkspacePort
from .learning_common import validate_candidate_path

