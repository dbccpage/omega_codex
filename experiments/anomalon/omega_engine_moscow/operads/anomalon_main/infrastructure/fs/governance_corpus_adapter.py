from __future__ import annotations

"""Filesystem snapshot of the seven governance corpora. Canon host only."""
import hashlib
from pathlib import Path
from omega_engine_operating_system.adapters.intelligence_custody.ic_routing import intelligence_path
from ...application.governance_digest.textops import sha256_text
from ...application.ports.governance_corpus_port import GovernanceCorpusPort
from ...domain.governance_digest.records import (
    REQUIRED_FRONTMATTER,
    GovernanceCorpus,
    IndexedFile,
    PatternDoc,
    TextDoc,
)
from .governance_corpus_adapter_support import _PATTERN_NAMES
from .governance_corpus_adapter_support import _READ_SUFFIXES
from .governance_corpus_adapter_support import _LESSON_OR_AUDIT
from .governance_corpus_adapter_support import _read
from .governance_corpus_adapter_support import _hash_file
from .governance_corpus_adapter_support import _frontmatter
from .governance_corpus_adapter_support import _detection
from .governance_corpus_adapter_support import _applicability
from .fs_governance_corpus_adapter import FsGovernanceCorpusAdapter
from .fs_text_store import FsTextStore
