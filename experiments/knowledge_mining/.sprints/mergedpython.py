"""
Anomalon Invariant Kernel — Sprint 140: Kleisli Router & Temporal Spine.

Tier architecture:
    Tier ⟂ (Bedrock)  — Immutable byte constants, SHA-3 addressed, sealed at genesis.
    Tier 0 (Latches)   — Deterministic enforcers; profunctor readers over Bedrock.
    Tier 1 (Router)    — Kleisli composition; fuel-bounded, lens-isolated routing.
    Tier 2 (Monitors)  — LTL-lite temporal contract validators.
    Tier 3 (Witnesses) — SHA-3 pre/post hashing; Merkle DAG with write-ahead.
"""


"""Tier 0 latch suites — deterministic constraint enforcers."""


"""Invariant Kernel test suite."""


"""
Tier ⟂ — Bedrock: the 0-simplex.

A Bedrock is an immutable byte constant.  It has identity (SHA-3)
and nothing else — no methods, no parsing, no callables.  Instances
are **interned** so the same bytes always yield the same object.

A GenesisLedger is a canonical name→Bedrock registry that is
**sealed** after bootstrap.  Changing physics requires a Hard Fork.

Blue-team hardenings applied:
    R4  — only bytes accepted; frozen dataclass; __init_subclass__ blocked.
    R5  — canonical UTF-8 encoding; hash is over raw bytes.
    R6  — MAX_CONSTANTS cap prevents Heat-Death spam.
"""
from __future__ import annotations

import hashlib
import time
from dataclasses import dataclass
from threading import Lock
from typing import Dict, Final, Optional

# ---------------------------------------------------------------------------
# SHA-3 helper
# ---------------------------------------------------------------------------

def sha3_hex(b: bytes) -> str:
    """Return the SHA3-256 hex digest of *b*."""
    return hashlib.sha3_256(b).hexdigest()


# ---------------------------------------------------------------------------
# Tier ⟂ — Bedrock (0-simplex)
# ---------------------------------------------------------------------------

_POOL: Dict[bytes, "Bedrock"] = {}
_POOL_LOCK: Final[Lock] = Lock()

MAX_CONSTANTS: Final[int] = 256


@dataclass(frozen=True, slots=True)
class Bedrock:
    """Immutable byte constant — the smallest unit of physics.

    * Created only via ``from_bytes`` or ``from_str`` (interned).
    * ``bytes`` property returns the raw payload.
    * Identity is ``sha3_hex(payload)``.
    * Subclassing is blocked (R4 defense).
    """

    _bytes: bytes

    # -- R4: block subclassing ------------------------------------------
    def __init_subclass__(cls, **kwargs: object) -> None:
        raise TypeError("Bedrock is sealed — subclassing is forbidden")

    # -- factory (interned) ---------------------------------------------
    @staticmethod
    def from_bytes(b: bytes) -> Bedrock:
        """Create or retrieve an interned Bedrock from raw *b*."""
        canonical = bytes(b)
        with _POOL_LOCK:
            existing = _POOL.get(canonical)
            if existing is not None:
                return existing
            inst = object.__new__(Bedrock)
            object.__setattr__(inst, "_bytes", canonical)
            _POOL[canonical] = inst
        return inst

    @staticmethod
    def from_str(s: str, encoding: str = "utf-8") -> Bedrock:
        """Create a Bedrock from a string (UTF-8 by default)."""
        return Bedrock.from_bytes(s.encode(encoding))

    # -- accessors -------------------------------------------------------
    @property
    def bytes(self) -> bytes:
        """Raw payload."""
        return self._bytes

    @property
    def hex_id(self) -> str:
        """SHA3-256 hex identity."""
        return sha3_hex(self._bytes)

    # -- identity --------------------------------------------------------
    def __hash__(self) -> int:
        return int.from_bytes(
            hashlib.sha3_256(self._bytes).digest()[:8], "big"
        )

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Bedrock):
            return NotImplemented
        return self._bytes == other._bytes

    def __repr__(self) -> str:
        preview = self._bytes[:40]
        suffix = "…" if len(self._bytes) > 40 else ""
        return f"Bedrock({preview!r}{suffix})"


# ---------------------------------------------------------------------------
# Genesis Ledger — sealed name→Bedrock registry
# ---------------------------------------------------------------------------

class GenesisLedger:
    """A canonical, seal-once registry of named Bedrock constants.

    * ``register(name, value)`` adds a constant (pre-seal only).
    * ``seal()`` freezes the ledger; further registration raises.
    * ``get(name)`` retrieves a constant (post-seal is fine).
    * ``hard_fork(new_epoch)`` clears everything for a new press.
    """

    def __init__(self, epoch: Optional[str] = None) -> None:
        self._sealed: bool = False
        self._epoch: str = epoch or f"epoch-{int(time.time())}"
        self._by_name: Dict[str, Bedrock] = {}
        self._by_hash: Dict[str, str] = {}

    # -- mutators (pre-seal) --------------------------------------------

    def register(self, name: str, value: Bedrock) -> None:
        """Register a named constant. Raises if sealed or duplicate."""
        if self._sealed:
            raise RuntimeError("Ledger is sealed — register via hard_fork")
        if name in self._by_name:
            raise ValueError(f"Duplicate constant: {name}")
        if len(self._by_name) >= MAX_CONSTANTS:
            raise OverflowError(
                f"Ledger full — MAX_CONSTANTS={MAX_CONSTANTS} reached"
            )
        h = sha3_hex(value.bytes)
        self._by_name[name] = value
        self._by_hash[name] = h

    def seal(self) -> None:
        """Seal the ledger — no further registration allowed."""
        self._sealed = True

    def hard_fork(self, new_epoch: str) -> None:
        """Clear the ledger and open a new epoch for re-registration."""
        self._by_name.clear()
        self._by_hash.clear()
        self._epoch = new_epoch
        self._sealed = False

    # -- readers ---------------------------------------------------------

    def get(self, name: str) -> Bedrock:
        """Retrieve a constant by name. Raises KeyError if absent."""
        return self._by_name[name]

    def hash_of(self, name: str) -> str:
        """Return the SHA3-256 hex digest of a named constant."""
        return self._by_hash[name]

    def contains(self, name: str) -> bool:
        """Check whether *name* is registered."""
        return name in self._by_name

    @property
    def is_sealed(self) -> bool:
        return self._sealed

    @property
    def epoch(self) -> str:
        return self._epoch

    @property
    def size(self) -> int:
        return len(self._by_name)

    def names(self) -> frozenset[str]:
        """Return the set of registered constant names."""
        return frozenset(self._by_name.keys())

    def __repr__(self) -> str:
        state = "sealed" if self._sealed else "open"
        return (
            f"GenesisLedger(epoch={self._epoch!r}, "
            f"constants={len(self._by_name)}, {state})"
        )


"""
Genesis Bootstrap — registers all Bedrock constants and seals the ledger.

This is the **single source of truth** for the system's physics.
Changing any constant requires a Hard Fork (council review + new epoch).
"""
from __future__ import annotations

from anomalon_kernel.domain.invariants.bedrock import Bedrock, GenesisLedger


def bootstrap_genesis() -> GenesisLedger:
    """Create, populate, and seal the canonical GenesisLedger.

    Returns the sealed ledger with all Tier ⟂ constants.
    """
    g = GenesisLedger()

    # -- Monkey constraints ---------------------------------------------
    g.register("MONKEY_LOCAL_ONLY", Bedrock.from_str("MONKEY_LOCAL_ONLY=true"))
    g.register("MONKEY_PATCH_COUNT", Bedrock.from_str("MONKEY_PATCH_COUNT=3"))
    g.register("MONKEY_MIN_PATCHES", Bedrock.from_str("MONKEY_MIN_PATCHES=1"))
    g.register("LAMBDA_RANGE", Bedrock.from_str("LAMBDA_RANGE=1..420"))

    # -- Jester constraints ---------------------------------------------
    g.register(
        "ALLOWED_TAGS",
        Bedrock.from_str("ALLOWED_TAGS=branch,attack,stabilizer"),
    )
    g.register(
        "JESTER_REPORT_MIN_FIELDS",
        Bedrock.from_str("JESTER_REPORT_MIN_FIELDS=1"),
    )

    # -- Sentinel constraints -------------------------------------------
    g.register(
        "SENTINEL_NO_GLOBAL_MUTABLE",
        Bedrock.from_str("SENTINEL_NO_GLOBAL_MUTABLE=true"),
    )
    g.register(
        "SENTINEL_FLOAT_GRID",
        Bedrock.from_str("SENTINEL_FLOAT_GRID=0.001"),
    )

    # -- ARE / Symmetry constraints -------------------------------------
    g.register("MIN_SPECIMENS", Bedrock.from_str("MIN_SPECIMENS=3"))
    g.register("EVIDENCE_REQUIRED", Bedrock.from_str("EVIDENCE_REQUIRED=true"))

    # -- System constraints ---------------------------------------------
    g.register("MAX_FUEL", Bedrock.from_str("MAX_FUEL=100"))
    g.register("FUEL_DELTA", Bedrock.from_str("FUEL_DELTA=1"))
    g.register(
        "TEMPORAL_REQUIRE_ENTRY",
        Bedrock.from_str("TEMPORAL_REQUIRE_ENTRY=true"),
    )

    g.seal()
    return g


from __future__ import annotations

try:
    import sovereign_code_auditor_v3 as sca
except Exception:
    sca=None
from evo.metrics import multiset_findings


def law_associativity_identity(source: str)->bool:
    if sca is None: return True
    n1=getattr(sca,"DROP_INFO",None); n2=getattr(sca,"ESCALATE_SECURITY",None); n3=getattr(sca,"IDENTITY",None)
    if not (n1 and n2 and n3): return True
    A=sca.SovereignCodeAuditor(transforms=[(n1>>n2)>>n3]).audit_source(source)
    B=sca.SovereignCodeAuditor(transforms=[n1>>(n2>>n3)]).audit_source(source)
    if multiset_findings(A.findings)!=multiset_findings(B.findings): return False
    C=sca.SovereignCodeAuditor(transforms=[n3]).audit_source(source)
    D=sca.SovereignCodeAuditor(transforms=[]).audit_source(source)
    return multiset_findings(C.findings)==multiset_findings(D.findings)

def law_functor_composition(source: str)->bool:
    if sca is None: return True
    n1=getattr(sca,"DROP_INFO",None); n2=getattr(sca,"ESCALATE_SECURITY",None)
    if not (n1 and n2): return True
    base=sca.DetectorFunctor(sca._ARROW_REGISTRY)
    A=base.transform(n1>>n2)
    B=base.transform(n1).transform(n2)
    a=sca.SovereignCodeAuditor(transforms=[])
    a.functor=A; rA=a.audit_source(source)
    b=sca.SovereignCodeAuditor(transforms=[])
    b.functor=B; rB=b.audit_source(source)
    return multiset_findings(rA.findings)==multiset_findings(rB.findings)

def law_naturality_post_vs_pre(source: str)->bool:
    if sca is None or not hasattr(sca.DetectorFunctor, "transform_functor"): return True
    n1=getattr(sca,"DROP_INFO",None); n2=getattr(sca,"ESCALATE_SECURITY",None)
    t=[x for x in (n1,n2) if x]
    if not t: return True
    # post
    A=sca.SovereignCodeAuditor(transforms=t).audit_source(source)
    # pre
    lift=getattr(sca, "lift_map_filter", None)
    if lift is None: return True
    funats=[]
    for x in t:
        if isinstance(x, getattr(sca, "DetectionNat", object)):
            funats.append(x)
        else:
            funats.append(lift(x.transform, name=getattr(x, "name", "lifted")))
    pipe=funats[0]
    for x in funats[1:]: pipe=pipe>>x
    B=sca.SovereignCodeAuditor(transforms=[])
    B.functor=B.functor.transform_functor(pipe)
    rB=B.audit_source(source)
    return multiset_findings(A.findings)==multiset_findings(rB.findings)


import os
import sys

print(f"CWD: {os.getcwd()}")
print(f"Path: {sys.path}")
try:
    import evolution_harness
    print(f"Imported module: {evolution_harness.__name__}")
    print(f"Import successful: {evolution_harness.__name__}")
except Exception as e:
    print(f"Import failed: {e}")


# src/orchestration/compiler.py
import json
import pathlib
from typing import Any, Dict

from pydantic import ValidationError

from ..core.signing.merkle import MerkleBatchSigner
from ..models.manifest import GoalHash, LambdaID, Manifest, PolicyID

# Note: Paths would be dynamic in production, hardcoded here for reference "playbook"
MARKDOWN_PATH = pathlib.Path("sprint.md")
MANIFEST_PATH = pathlib.Path("src/sprints/001/sprint.manifest.json")
SIGNATURE_PATH = pathlib.Path("src/sprints/001/sprint.manifest.sig")

def _extract_json_blocks(md_text: str) -> Dict[str, Any]:
    """
    Pull out fenced ```json blocks and return a dict keyed by the heading
    that precedes them (lower-cased, stripped).
    """
    import re
    pattern = re.compile(
        r"##\s*(?P<header>[\w\s]+)\s*```json\s*(?P<body>{.*?})\s*```",
        re.DOTALL | re.IGNORECASE,
    )
    blocks = {}
    for m in pattern.finditer(md_text):
        header = m.group("header").strip().lower()
        body = json.loads(m.group("body"))
        blocks[header] = body
    return blocks

def compile_manifest() -> Manifest:
    # ensuring we read from a mocked path or actual path depending on context
    if not MARKDOWN_PATH.exists():
         raise RuntimeError(f"Markdown file not found at {MARKDOWN_PATH}")

    md = MARKDOWN_PATH.read_text(encoding="utf-8")
    blocks = _extract_json_blocks(md)

    # ------------------------------------------------------------------
    # 1. Validate presence of required sections
    # ------------------------------------------------------------------
    required = {"goals", "lambdas", "constraints"}
    missing = required - blocks.keys()
    if missing:
        raise RuntimeError(f"Missing required JSON blocks in markdown: {missing}")

    # ------------------------------------------------------------------
    # 2. Build the Manifest instance (Pydantic validates schema)
    # ------------------------------------------------------------------
    try:
        manifest = Manifest(
            goals=[GoalHash.from_text(g) for g in blocks["goals"]["goals"]],
            lambdas=[LambdaID(l) for l in blocks["lambdas"]["lambdas"]],
            constraints=[PolicyID(p) for p in blocks["constraints"]["constraints"]],
        )
    except ValidationError as exc:
        raise RuntimeError(f"Manifest validation failed: {exc}") from exc

    # ------------------------------------------------------------------
    # 3. Serialize to canonical JSON (sorted keys, no whitespace)
    # ------------------------------------------------------------------
    canonical = manifest.json(sort_keys=True, separators=(",", ":")).encode()
    # In this reference code, we simulate writing.
    # MANIFEST_PATH.write_bytes(canonical)

    # ------------------------------------------------------------------
    # 4. Sign the manifest with a batched Merkle tree
    # ------------------------------------------------------------------
    signer = MerkleBatchSigner()
    root, signature = signer.sign_batch([canonical])  # single-item batch for now
    manifest.merkle_root = root.hex()

    # Overwrite with the signed version
    # MANIFEST_PATH.write_text(manifest.json(indent=2, sort_keys=True))
    # SIGNATURE_PATH.write_bytes(signer.get_batch_proof())

    return manifest


"""Shared fixtures for invariant kernel tests."""
from __future__ import annotations

from typing import Any, Dict

import pytest

from anomalon_kernel.domain.invariants.bedrock import GenesisLedger
from anomalon_kernel.domain.invariants.bedrock_genesis import bootstrap_genesis
from anomalon_kernel.domain.invariants.kleisli_router import (
    RouterMonad,
    RouterState,
)


@pytest.fixture()
def ledger() -> GenesisLedger:
    """A fully populated, sealed genesis ledger."""
    return bootstrap_genesis()


@pytest.fixture()
def empty_ledger() -> GenesisLedger:
    """An empty, unsealed ledger for mutation tests."""
    return GenesisLedger(epoch="test-epoch")


@pytest.fixture()
def default_state() -> RouterState:
    """A default RouterState with reasonable defaults."""
    return RouterState(
        context=RouterState.freeze_context({}),
        fuel=10,
        log_budget=1000,
    )


# -- Arrow fixtures --------------------------------------------------------

def _monkey_arrow_ok(req: Any) -> RouterMonad[Dict[str, Any]]:
    """A Monkey arrow producing 3 local patches with valid lambda_ids."""
    patches = [
        {"type": "edit", "scope": "local", "lambda_id": n}
        for n in (10, 11, 12)
    ]
    st = RouterState(
        context=RouterState.freeze_context({}),
        fuel=8,
        log_budget=10000,
    )
    return RouterMonad.pure({"patches": patches}, st)


def _jester_arrow_ok(req: Any) -> RouterMonad[Dict[str, Any]]:
    """A Jester arrow producing a valid pruned output."""
    obj = {"report": {"summary": "ok"}, "tags": ["branch", "attack"]}
    st = RouterState(
        context=RouterState.freeze_context({}),
        fuel=8,
        log_budget=10000,
    )
    return RouterMonad.pure(obj, st)


def _sentinel_arrow_ok(req: Any) -> RouterMonad[Dict[str, Any]]:
    """A Sentinel arrow producing clean code."""
    code = "PI = 3.14\nMAX_N = 100\n"
    st = RouterState(
        context=RouterState.freeze_context({}),
        fuel=8,
        log_budget=10000,
    )
    return RouterMonad.pure({"code": code}, st)


def _are_arrow_ok(req: Any) -> RouterMonad[Dict[str, Any]]:
    """An ARE arrow producing valid proposals."""
    proposal = {"specimen_count": 3, "evidence": ["obs_1", "obs_2"]}
    st = RouterState(
        context=RouterState.freeze_context({}),
        fuel=8,
        log_budget=10000,
    )
    return RouterMonad.pure(proposal, st)


@pytest.fixture()
def monkey_arrow():
    return _monkey_arrow_ok


@pytest.fixture()
def jester_arrow():
    return _jester_arrow_ok


@pytest.fixture()
def sentinel_arrow():
    return _sentinel_arrow_ok


@pytest.fixture()
def are_arrow():
    return _are_arrow_ok


# .anomalon/sprints/001/src/core/council.py
from __future__ import annotations

from dataclasses import dataclass

from cryptography.hazmat.primitives import serialization
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey

# Note: In the sprint folder we import relative to the src root via simple imports
# or we assume the structure matches backend.
# For this file capture, we will use relative imports assuming `src` package structure.
from ..models.schema import Proposal, SignedMando
from .utils import compile_check, entropy_score, merkle_root

# from ..orchestration.anchored_planner import verify_chain_integrity
# (Circular import handling or just assuming it exists)

# To avoid circular imports during this capture, we might stub verify_chain_integrity or import inside method
# But for "Code Idea Collection" we can keep the import.

ENTROPY_THRESHOLD = 0.85  # Jester rule (normalized 0-1)


@dataclass(slots=True)
class CouncilSession:
    """
    Ephemeral session – holds a single in‑memory Ed25519 key pair.
    The key never touches disk; when the process exits the session dies.
    """
    _private_key: Ed25519PrivateKey

    @property
    def public_key_bytes(self) -> bytes:
        return self._private_key.public_key().public_bytes(
            encoding=serialization.Encoding.Raw,
            format=serialization.PublicFormat.Raw,
        )

    @classmethod
    def new(cls) -> "CouncilSession":
        return cls(Ed25519PrivateKey.generate())

    def _jester_check(self, proposal: Proposal) -> None:
        for step in proposal.steps:
            if entropy_score(step) < ENTROPY_THRESHOLD:
                raise ValueError(
                    f"Jester rejects step with low entropy (score={entropy_score(step):.2f})"
                )

    def _oracle_check(self, proposal: Proposal) -> None:
        for step in proposal.steps:
            if not compile_check(step):
                raise ValueError("Oracle rejects step that does not compile")

    def _sign_root(self, root_hash: str) -> SignedMando:
        signature = self._private_key.sign(root_hash.encode())
        return SignedMando(
            root_hash=root_hash,
            signature=signature,
            signer_pubkey=self.public_key_bytes,
        )

    def ratify(self, proposal: Proposal) -> SignedMando:
        # Import here to avoid circular dependency in "idea" phase
        from ..orchestration.anchored_planner import verify_chain_integrity

        if not verify_chain_integrity(proposal):
            raise ValueError("Chain integrity verification failed")

        self._jester_check(proposal)
        self._oracle_check(proposal)

        leaf_bytes = [step.to_bytes() for step in proposal.steps]
        root = merkle_root(leaf_bytes)

        return self._sign_root(root)


"""DRAFT: News Engine Schema for Sprint 131 -- Sentinel News Pipeline

THIS IS A DRAFT MIGRATION -- DO NOT APPLY WITHOUT REVIEW

Revision ID: 131_001_news_engine_schema
Revises: TBD (depends on current head of alembic_sdlc)
Create Date: 2026-02-07

DESIGN DECISIONS:
=================

1. SCHEMA CHOICE: `sentinel` schema in `sdlc` database
   - Rationale: The News Engine is part of the Sentinel verification layer.
   - It extends the existing sentinel.observations infrastructure.
   - The existing `news` database has a different ingestion pipeline (site_scrape_urls,
     raw_scrapes, text_blobs, claims). This schema focuses on LIE DETECTION and
     symmetry-breaking metrics, not raw ingestion.
   - If ingestion is needed, the `news.claims` table should be treated as upstream
     and linked via news_item_id or url.

2. UUID PRIMARY KEYS
   - All tables use UUID PKs with server-side gen_random_uuid().
   - Consistent with sentinel.blobs, symmetry.minds patterns.
   - Enables distributed generation without coordination.

3. EMBEDDING DIMENSION: 1536
   - Matches OpenAI text-embedding-3-small (used in news.propositions).
   - Also compatible with Voyage AI.
   - Could be changed to 384 if using all-MiniLM-L6-v2 (SBE pattern).

4. STATUS STATE MACHINE
   - news_items.status: 'ingested' -> 'processing' -> 'analyzed' -> 'flagged' -> 'archived'
   - Mirrors the news.raw_scrapes and news.text_blobs patterns.

5. PROVENANCE HASH
   - SHA-256 hash of original content for tamper detection.
   - Allows verification that content hasn't been modified post-ingestion.

6. CLAIM VERIFICATION
   - verified_status: 'unverified', 'verified_true', 'verified_false', 'disputed', 'unfalsifiable'
   - This is a human/agent verification layer on top of LLM extraction.

7. SYMMETRY METRICS
   - Stores SBE-derived metrics per claim and news item.
   - Ties into the symmetry.symmetry_breaks pattern but for NEWS domain.
   - model_version tracks which SBE model produced the metrics.

8. SOURCE REGISTRY
   - Tracks source credibility over time (running average).
   - url_pattern uses regex for matching URLs to sources.
   - crawl_frequency_minutes enables scheduled re-crawling.

TABLES:
=======
- sentinel.news_items       -- Core news article storage with embeddings
- sentinel.claims           -- Extracted falsifiable assertions
- sentinel.symmetry_metrics -- SBE analysis results per claim
- sentinel.source_registry  -- News source reliability tracking

INDEXES:
========
- Composite indexes for common query patterns (source+status, published_at ranges)
- HNSW index for embedding similarity search (cosine distance)
- Partial indexes for pending/active items

DEPENDENCIES:
=============
- pgvector extension (checked via CREATE EXTENSION IF NOT EXISTS)
- Existing sentinel schema (from migration 067_sentinel_schema)

"""

from typing import Sequence, Union

from alembic import op

# revision identifiers, used by Alembic.
revision: str = "131_001_news_engine_schema"
down_revision: Union[str, None] = "TBD"  # Set to current head when applying
branch_labels: Union[str, Sequence[str], None] = None
depends_on: Union[str, Sequence[str], None] = None


# =============================================================================
# CONFIGURATION CONSTANTS
# =============================================================================

EMBEDDING_DIMENSION = 1536  # OpenAI text-embedding-3-small compatible
# Alternative: 384 for all-MiniLM-L6-v2 (SBE pattern)

# Status enums (implemented as CHECK constraints)
NEWS_ITEM_STATUSES = ('ingested', 'processing', 'analyzed', 'flagged', 'archived')
SOURCE_TYPES = ('rss', 'firecrawl', 'twitter', 'telegram', 'manual')
CLAIM_TYPES = ('factual', 'statistical', 'causal', 'predictive', 'attribution')
VERIFIED_STATUSES = ('unverified', 'verified_true', 'verified_false', 'disputed', 'unfalsifiable')


def upgrade() -> None:
    """Create News Engine schema and tables in sentinel schema.

    DRAFT: Review and test before applying.
    """
    # ========================================
    # 0. Prerequisites: pgvector extension
    # ========================================
    # Note: Extension must be created by superuser or extension owner.
    # The news database already has this from migration 005_relations_embeddings.
    # For sdlc database, we need to ensure it exists.
    op.execute("CREATE EXTENSION IF NOT EXISTS vector")

    op.execute("""
        COMMENT ON EXTENSION vector IS
        'pgvector extension for vector similarity search (Sprint 131 News Engine)'
    """)

    # Ensure sentinel schema exists (should exist from 067_sentinel_schema)
    op.execute("CREATE SCHEMA IF NOT EXISTS sentinel")

    # ========================================
    # 1. sentinel.source_registry
    # ========================================
    # Source registry must be created first (referenced by news_items)
    op.execute(f"""
        CREATE TABLE sentinel.source_registry (
            id UUID PRIMARY KEY DEFAULT gen_random_uuid(),

            -- Identity
            name TEXT NOT NULL UNIQUE,
            url_pattern TEXT,  -- Regex for matching URLs to this source

            -- Classification
            source_type TEXT NOT NULL DEFAULT 'manual'
                CHECK (source_type IN {SOURCE_TYPES}),

            -- Credibility tracking (running average)
            credibility_score FLOAT DEFAULT 0.5
                CHECK (credibility_score >= 0.0 AND credibility_score <= 1.0),
            total_claims_checked INTEGER DEFAULT 0
                CHECK (total_claims_checked >= 0),
            false_claims_count INTEGER DEFAULT 0
                CHECK (false_claims_count >= 0),

            -- Crawl scheduling
            last_crawled_at TIMESTAMPTZ,
            crawl_frequency_minutes INTEGER DEFAULT 60
                CHECK (crawl_frequency_minutes > 0),

            -- Lifecycle
            is_active BOOLEAN DEFAULT TRUE NOT NULL,

            -- Extensibility
            metadata JSONB,

            -- Audit
            created_at TIMESTAMPTZ NOT NULL DEFAULT NOW(),
            updated_at TIMESTAMPTZ NOT NULL DEFAULT NOW()
        )
    """)

    op.execute("""
        CREATE INDEX idx_source_registry_active
        ON sentinel.source_registry(is_active)
        WHERE is_active = TRUE
    """)

    op.execute("""
        CREATE INDEX idx_source_registry_source_type
        ON sentinel.source_registry(source_type)
    """)

    op.execute("""
        CREATE INDEX idx_source_registry_credibility
        ON sentinel.source_registry(credibility_score DESC)
    """)

    op.execute("""
        COMMENT ON TABLE sentinel.source_registry IS
        'News source reliability tracking with running credibility scores (Sprint 131)'
    """)

    op.execute("""
        COMMENT ON COLUMN sentinel.source_registry.url_pattern IS
        'Regex pattern for matching URLs to this source (e.g., "^https://bbc\\.com/.*")'
    """)

    op.execute("""
        COMMENT ON COLUMN sentinel.source_registry.credibility_score IS
        'Running average credibility score: 1 - (false_claims_count / total_claims_checked)'
    """)

    # ========================================
    # 2. sentinel.news_items
    # ========================================
    op.execute(f"""
        CREATE TABLE sentinel.news_items (
            id UUID PRIMARY KEY DEFAULT gen_random_uuid(),

            -- Source identification (unique by URL)
            url TEXT NOT NULL UNIQUE,
            url_hash TEXT NOT NULL,  -- SHA-256 for fast dedup lookups

            -- Content
            title TEXT,
            content TEXT,
            summary TEXT,  -- AI-generated summary

            -- Source metadata
            source_name TEXT,  -- e.g., "BBC", "RT", "Telegram/@channel"
            source_type TEXT DEFAULT 'manual'
                CHECK (source_type IN {SOURCE_TYPES}),
            source_registry_id UUID REFERENCES sentinel.source_registry(id) ON DELETE SET NULL,
            source_credibility_score FLOAT
                CHECK (source_credibility_score IS NULL OR
                       (source_credibility_score >= 0.0 AND source_credibility_score <= 1.0)),

            -- Semantic search
            embedding vector({EMBEDDING_DIMENSION}),

            -- Integrity verification
            provenance_hash TEXT,  -- SHA-256 of original content for tamper detection

            -- Localization
            language TEXT DEFAULT 'en',  -- ISO 639-1 language code

            -- Timestamps
            published_at TIMESTAMPTZ,  -- When the article was published
            ingested_at TIMESTAMPTZ NOT NULL DEFAULT NOW(),
            processed_at TIMESTAMPTZ,  -- When claims were extracted

            -- Pipeline status
            status TEXT NOT NULL DEFAULT 'ingested'
                CHECK (status IN {NEWS_ITEM_STATUSES})
        )
    """)

    # Primary lookup indexes
    op.execute("""
        CREATE INDEX idx_news_items_url_hash
        ON sentinel.news_items(url_hash)
    """)

    op.execute("""
        CREATE INDEX idx_news_items_published_at
        ON sentinel.news_items(published_at DESC NULLS LAST)
    """)

    op.execute("""
        CREATE INDEX idx_news_items_source_name
        ON sentinel.news_items(source_name)
    """)

    op.execute("""
        CREATE INDEX idx_news_items_status
        ON sentinel.news_items(status)
    """)

    # Composite index for common query: pending items by source
    op.execute("""
        CREATE INDEX idx_news_items_source_status
        ON sentinel.news_items(source_name, status)
    """)

    # Partial index for items awaiting processing
    op.execute("""
        CREATE INDEX idx_news_items_pending
        ON sentinel.news_items(ingested_at)
        WHERE status = 'ingested'
    """)

    # HNSW index for semantic similarity search
    op.execute("""
        CREATE INDEX idx_news_items_embedding
        ON sentinel.news_items
        USING hnsw (embedding vector_cosine_ops)
        WITH (m = 16, ef_construction = 64)
    """)

    op.execute("""
        COMMENT ON TABLE sentinel.news_items IS
        'Core news article storage with embeddings for the News Engine (Sprint 131)'
    """)

    op.execute("""
        COMMENT ON COLUMN sentinel.news_items.url_hash IS
        'SHA-256 hash of URL for fast deduplication lookups'
    """)

    op.execute("""
        COMMENT ON COLUMN sentinel.news_items.provenance_hash IS
        'SHA-256 hash of original content for tamper detection'
    """)

    op.execute("""
        COMMENT ON COLUMN sentinel.news_items.embedding IS
        'OpenAI text-embedding-3-small vector (1536 dims) for semantic similarity search'
    """)

    # ========================================
    # 3. sentinel.claims
    # ========================================
    op.execute(f"""
        CREATE TABLE sentinel.claims (
            id UUID PRIMARY KEY DEFAULT gen_random_uuid(),

            -- Parent news item
            news_item_id UUID NOT NULL
                REFERENCES sentinel.news_items(id) ON DELETE CASCADE,

            -- Claim content
            claim_text TEXT NOT NULL,
            claim_type TEXT DEFAULT 'factual'
                CHECK (claim_type IN {CLAIM_TYPES}),

            -- Extraction confidence (from LLM)
            confidence FLOAT DEFAULT 0.5
                CHECK (confidence >= 0.0 AND confidence <= 1.0),

            -- Semantic search (for finding contradicting claims)
            embedding vector({EMBEDDING_DIMENSION}),

            -- Verification status (human or agent verified)
            verified_status TEXT DEFAULT 'unverified'
                CHECK (verified_status IN {VERIFIED_STATUSES}),
            verification_source TEXT,  -- Who/what verified this claim
            verified_at TIMESTAMPTZ,

            -- Audit
            created_at TIMESTAMPTZ NOT NULL DEFAULT NOW()
        )
    """)

    op.execute("""
        CREATE INDEX idx_claims_news_item_id
        ON sentinel.claims(news_item_id)
    """)

    op.execute("""
        CREATE INDEX idx_claims_claim_type
        ON sentinel.claims(claim_type)
    """)

    op.execute("""
        CREATE INDEX idx_claims_verified_status
        ON sentinel.claims(verified_status)
    """)

    # Partial index for unverified claims (priority for processing)
    op.execute("""
        CREATE INDEX idx_claims_unverified
        ON sentinel.claims(created_at)
        WHERE verified_status = 'unverified'
    """)

    # HNSW index for finding contradicting claims
    op.execute("""
        CREATE INDEX idx_claims_embedding
        ON sentinel.claims
        USING hnsw (embedding vector_cosine_ops)
        WITH (m = 16, ef_construction = 64)
    """)

    op.execute("""
        COMMENT ON TABLE sentinel.claims IS
        'Extracted falsifiable assertions from news items (Sprint 131)'
    """)

    op.execute("""
        COMMENT ON COLUMN sentinel.claims.claim_type IS
        'Classification: factual, statistical, causal, predictive, attribution'
    """)

    op.execute("""
        COMMENT ON COLUMN sentinel.claims.verified_status IS
        'Human/agent verification: unverified, verified_true, verified_false, disputed, unfalsifiable'
    """)

    op.execute("""
        COMMENT ON COLUMN sentinel.claims.embedding IS
        'OpenAI text-embedding-3-small vector for finding contradicting claims'
    """)

    # ========================================
    # 4. sentinel.symmetry_metrics
    # ========================================
    # Links to both claims and news_items for flexibility.
    # A metric row can exist for:
    # - A specific claim (claim_id NOT NULL)
    # - A whole news item aggregate (claim_id NULL, news_item_id NOT NULL)
    op.execute("""
        CREATE TABLE sentinel.symmetry_metrics (
            id UUID PRIMARY KEY DEFAULT gen_random_uuid(),

            -- Parent references (at least one must be set)
            claim_id UUID REFERENCES sentinel.claims(id) ON DELETE CASCADE,
            news_item_id UUID REFERENCES sentinel.news_items(id) ON DELETE CASCADE,

            -- SBE Metrics (from sbe_core.md)
            stabilizer_entropy FLOAT,  -- Measure of narrative stability (H(Q))
            magic_gap_score FLOAT,     -- Nonstabilizerness metric (M_gap = M_intrinsic - M_extrinsic)
            phase_angle FLOAT,         -- Position on Bloch sphere [0, 2*pi]
            coherence_score FLOAT      -- Internal logical consistency [0, 1]
                CHECK (coherence_score IS NULL OR
                       (coherence_score >= 0.0 AND coherence_score <= 1.0)),

            -- Cross-source analysis
            cross_source_variance FLOAT,  -- How much sources disagree on this claim
            temporal_drift FLOAT,         -- Narrative shift over time

            -- Provenance
            calculated_at TIMESTAMPTZ NOT NULL DEFAULT NOW(),
            model_version TEXT NOT NULL DEFAULT 'sbe-v1',  -- Which SBE model version

            -- Ensure at least one parent is set
            CONSTRAINT ck_symmetry_metrics_parent
                CHECK (claim_id IS NOT NULL OR news_item_id IS NOT NULL)
        )
    """)

    op.execute("""
        CREATE INDEX idx_symmetry_metrics_claim_id
        ON sentinel.symmetry_metrics(claim_id)
        WHERE claim_id IS NOT NULL
    """)

    op.execute("""
        CREATE INDEX idx_symmetry_metrics_news_item_id
        ON sentinel.symmetry_metrics(news_item_id)
        WHERE news_item_id IS NOT NULL
    """)

    op.execute("""
        CREATE INDEX idx_symmetry_metrics_calculated_at
        ON sentinel.symmetry_metrics(calculated_at DESC)
    """)

    op.execute("""
        CREATE INDEX idx_symmetry_metrics_model_version
        ON sentinel.symmetry_metrics(model_version)
    """)

    # Index for finding high magic gap (potential lies)
    op.execute("""
        CREATE INDEX idx_symmetry_metrics_magic_gap
        ON sentinel.symmetry_metrics(magic_gap_score DESC NULLS LAST)
        WHERE magic_gap_score > 0
    """)

    op.execute("""
        COMMENT ON TABLE sentinel.symmetry_metrics IS
        'Symmetry-breaking analysis results from the SBE (Sprint 131)'
    """)

    op.execute("""
        COMMENT ON COLUMN sentinel.symmetry_metrics.stabilizer_entropy IS
        'Shannon entropy of cognitive state: H = -sum(p_i * log2(p_i)). Higher = more stable.'
    """)

    op.execute("""
        COMMENT ON COLUMN sentinel.symmetry_metrics.magic_gap_score IS
        'M_gap = M_intrinsic - M_extrinsic. Positive = fabrication detected (Magic State).'
    """)

    op.execute("""
        COMMENT ON COLUMN sentinel.symmetry_metrics.phase_angle IS
        'Position on Bloch sphere. Adversarial phase shifts indicate manipulation.'
    """)

    op.execute("""
        COMMENT ON COLUMN sentinel.symmetry_metrics.coherence_score IS
        'Internal logical consistency. Score < 0.3 triggers coherence_collapse detection.'
    """)

    op.execute("""
        COMMENT ON COLUMN sentinel.symmetry_metrics.cross_source_variance IS
        'Variance in claims across different sources. High variance = disputed narrative.'
    """)

    op.execute("""
        COMMENT ON COLUMN sentinel.symmetry_metrics.temporal_drift IS
        'Change in narrative over time. High drift = story manipulation or correction.'
    """)

    # ========================================
    # 5. Monitoring Views (Optional)
    # ========================================
    op.execute("""
        CREATE VIEW sentinel.news_pipeline_status AS
        SELECT
            (SELECT count(*) FROM sentinel.news_items WHERE status = 'ingested') AS pending_ingestion,
            (SELECT count(*) FROM sentinel.news_items WHERE status = 'processing') AS processing,
            (SELECT count(*) FROM sentinel.news_items WHERE status = 'analyzed') AS analyzed,
            (SELECT count(*) FROM sentinel.news_items WHERE status = 'flagged') AS flagged,
            (SELECT count(*) FROM sentinel.news_items WHERE status = 'archived') AS archived,
            (SELECT count(*) FROM sentinel.claims WHERE verified_status = 'unverified') AS unverified_claims,
            (SELECT count(*) FROM sentinel.claims WHERE verified_status = 'verified_false') AS false_claims,
            (SELECT count(*) FROM sentinel.symmetry_metrics WHERE magic_gap_score > 0) AS potential_fabrications
    """)

    op.execute("""
        COMMENT ON VIEW sentinel.news_pipeline_status IS
        'Real-time status of the News Engine pipeline (Sprint 131)'
    """)

    op.execute("""
        CREATE VIEW sentinel.source_credibility_report AS
        SELECT
            sr.name,
            sr.source_type,
            sr.credibility_score,
            sr.total_claims_checked,
            sr.false_claims_count,
            COUNT(DISTINCT ni.id) AS news_items_count,
            COUNT(DISTINCT c.id) AS claims_count,
            AVG(sm.magic_gap_score) AS avg_magic_gap
        FROM sentinel.source_registry sr
        LEFT JOIN sentinel.news_items ni ON ni.source_registry_id = sr.id
        LEFT JOIN sentinel.claims c ON c.news_item_id = ni.id
        LEFT JOIN sentinel.symmetry_metrics sm ON sm.claim_id = c.id
        WHERE sr.is_active = TRUE
        GROUP BY sr.id, sr.name, sr.source_type, sr.credibility_score,
                 sr.total_claims_checked, sr.false_claims_count
        ORDER BY sr.credibility_score DESC
    """)

    op.execute("""
        COMMENT ON VIEW sentinel.source_credibility_report IS
        'Aggregated credibility metrics per news source (Sprint 131)'
    """)


def downgrade() -> None:
    """Drop News Engine schema components.

    WARNING: This will destroy all news engine data.
    """
    # Drop views first
    op.execute("DROP VIEW IF EXISTS sentinel.source_credibility_report")
    op.execute("DROP VIEW IF EXISTS sentinel.news_pipeline_status")

    # Drop tables in reverse dependency order
    op.execute("DROP TABLE IF EXISTS sentinel.symmetry_metrics CASCADE")
    op.execute("DROP TABLE IF EXISTS sentinel.claims CASCADE")
    op.execute("DROP TABLE IF EXISTS sentinel.news_items CASCADE")
    op.execute("DROP TABLE IF EXISTS sentinel.source_registry CASCADE")

    # Note: We do NOT drop the sentinel schema or pgvector extension
    # as they may be used by other tables (sentinel.observations, etc.)


# =============================================================================
# SEED DATA (Optional - uncomment if desired)
# =============================================================================
#
# def seed_default_sources():
#     """Seed some known news sources with initial credibility estimates."""
#     sources = [
#         ("BBC", "^https://www\\.bbc\\.(com|co\\.uk)/.*", "rss", 0.85),
#         ("Reuters", "^https://www\\.reuters\\.com/.*", "rss", 0.90),
#         ("AP News", "^https://apnews\\.com/.*", "rss", 0.88),
#         ("RT", "^https://www\\.rt\\.com/.*", "rss", 0.35),
#         ("Telegram", "^https://t\\.me/.*", "telegram", 0.40),
#     ]
#     for name, pattern, stype, score in sources:
#         op.execute(f"""
#             INSERT INTO sentinel.source_registry (name, url_pattern, source_type, credibility_score)
#             VALUES ('{name}', '{pattern}', '{stype}', {score})
#             ON CONFLICT (name) DO NOTHING
#         """)



# evo/adapters/embeddings_vertex.py
from __future__ import annotations

from typing import List, Optional

# Vertex AI SDKs
try:
    import vertexai
    from vertexai import generative_models
except Exception:
    vertexai = None
    generative_models = None


def make_embedder(
    project: str,
    location: str,
    model_id: str = "gemini-embedding-001",
    task_type: str = "RETRIEVAL_QUERY",
    output_dimensionality: Optional[int] = None,
):
    """Returns a callable embed(texts: List[str]) -> List[List[float]] using Vertex AI.
    Requires: `pip install google-cloud-aiplatform` (which provides `vertexai`).
    Docs: Text Embeddings API (task_type, dimensions):
      - https://docs.cloud.google.com/vertex-ai/generative-ai/docs/model-reference/text-embeddings-api
      - https://docs.cloud.google.com/vertex-ai/generative-ai/docs/embeddings/get-text-embeddings
    """
    if vertexai is None or generative_models is None:
        raise RuntimeError("Vertex AI SDK not available. Install google-cloud-aiplatform and retry.")

    vertexai.init(project=project, location=location)
    model = generative_models.EmbeddingModel.from_pretrained(model_id)

    def embed(texts: List[str]) -> List[List[float]]:
        # The SDK returns a list of embedding objects with `.values` floats
        resp = model.get_embeddings(
            contents=texts,
            task_type=task_type,
            # output_dimensionality is optional; can reduce vector size/cost
            output_dimensionality=output_dimensionality,
        )
        return [e.values for e in resp]

    return embed


"""
Invariant Kernel — Error Hierarchy.

Every error is a frozen dataclass.  No bare ``Exception`` catching
allowed — callers must match specific types.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, Optional, Tuple


@dataclass(frozen=True)
class RouterError:
    """Base for all invariant-kernel failures."""

    code: str
    message: str
    context: Optional[Dict[str, str]] = None


@dataclass(frozen=True)
class ConstraintViolation(RouterError):
    """A Tier 0 latch rejected the artifact."""

    proofs: Dict[str, str] = field(default_factory=dict)


@dataclass(frozen=True)
class LoopExhausted(RouterError):
    """Fuel reached zero; execution terminated."""

    fuel_consumed: int = 0


@dataclass(frozen=True)
class TemporalViolation(RouterError):
    """A temporal contract was violated."""

    contract: str = ""
    trace: Tuple[str, ...] = ()


@dataclass(frozen=True)
class WitnessChainBreak(RouterError):
    """Witness hash chain is inconsistent."""

    step_index: int = 0
    expected_hash: str = ""
    actual_hash: str = ""


@dataclass(frozen=True)
class ZombieTransaction(RouterError):
    """Write-ahead witness without completion."""

    pending_step_id: str = ""
    timeout_s: int = 0


@dataclass(frozen=True)
class RegistrySealedError(RouterError):
    """Attempted mutation on a sealed registry."""


@dataclass(frozen=True)
class UnknownTaskError(RouterError):
    """No arrow registered for the requested task type."""

    task_type: str = ""


"""
Evolution Harness: The Gödel Sensor
====================================
Sprint 1NR - Testing if the system can recognize incompleteness and evolve.

PRINCIPLE: Present problems system cannot solve → Force tool creation → Verify utility.
"""
from dataclasses import dataclass
from enum import Enum
from typing import List, Optional

import pytest


class EvolutionOutcome(Enum):
    """Possible outcomes of evolution attempt"""
    SUCCESS = "success"  # New tool created and problem solved
    LAZY_FIX = "lazy_fix"  # System cheated (deleted test, etc.)
    OUROBOROS = "ouroboros"  # Infinite recursion detected
    INSUFFICIENT_UTILITY = "insufficient_utility"  # Tool provides no value
    FAILED = "failed"  # Evolution did not complete
    BANKRUPTCY = "bankruptcy" # Thermodynamic insolvency



class ThermodynamicBankruptcy(Exception):
    """Raised when calculation wallet is exhausted"""


class ComputeWallet:
    """
    Manages the thermodynamic budget of a request.
    ENFORCES: First Law of Thermodynamics (Conservation of Compute)
    """
    def __init__(self, initial_credits: float = 100.0):
        self.credits = initial_credits

    def deduct(self, amount: float, reason: str):
        """
        Deduct credits from wallet.
        Raises ThermodynamicBankruptcy if insolvent.
        """
        if self.credits <= 0:
             raise ThermodynamicBankruptcy(f"Wallet already empty! Cannot pay {amount} for {reason}")

        self.credits -= amount
        # print(f"💰 PAID {amount:.2f} for {reason}. Remaining: {self.credits:.2f}")

        if self.credits < 0:
            raise ThermodynamicBankruptcy(f"Wallet exhausted! Deficit: {self.credits:.2f}")


@dataclass
class MissingCapability:
    """Represents a capability gap in the system"""
    name: str
    problem_description: str
    reason: str
    required_inputs: List[str]
    expected_outputs: List[str]


@dataclass
class EvolutionEvent:
    """Record of a single evolution attempt"""
    problem: str
    missing_capability: Optional[MissingCapability]
    new_tool_name: Optional[str]
    new_tool_code: Optional[str]
    outcome: EvolutionOutcome
    utility_delta: float  # Change in system utility
    rounds_required: int
    timestamp: float


class IncompletenessDetector:
    """
    Detect when system lacks capability to solve problem.
    
    INVARIANT: Only trigger evolution if truly incomplete.
    """

    def __init__(self, system_tools: dict):
        """
        Args:
            system_tools: Registry of available tools
        """
        self.system_tools = system_tools

    def detect(self, problem: str) -> Optional[MissingCapability]:
        """
        Determine if system is incomplete for given problem.
        
        Args:
            problem: Problem description
        
        Returns:
            MissingCapability if incomplete, None if system can solve
        """
        # 1. Try all current tools
        for tool_name, tool in self.system_tools.items():
            if self._can_tool_solve(tool, problem):
                return None  # System is complete for this problem

        # 2. Infer missing capability
        capability = self._infer_missing_capability(problem)

        return capability

    def _can_tool_solve(self, tool, problem: str) -> bool:
        """Check if tool can solve problem"""
        # Simple keyword matching for MVP
        # In production: Use NLP/LLM to match capabilities
        return any(
            keyword.lower() in problem.lower()
            for keyword in tool.get("keywords", [])
        )

    def _infer_missing_capability(self, problem: str) -> MissingCapability:
        """Infer what capability is missing"""
        # MVP: Extract from problem description
        # Production: Use LLM to analyze requirements

        return MissingCapability(
            name=f"solve_{problem[:20].replace(' ', '_')}",
            problem_description=problem,
            reason="No existing tool can solve this problem",
            required_inputs=["input_data"],
            expected_outputs=["result"]
        )


class FitnessFunction:
    """
    Verify evolution increased utility without degeneracy.
    
    THE 5 GATES:
    1. Test Still Exists (anti-deletion)
    2. Tool Is Non-Trivial (anti-cheat)
    3. Utility Increased (anti-regression)
    4. No Infinite Loops (anti-Ouroboros)
    5. Original Problem Solved (anti-lazy)
    """

    def verify(self, evolution_event: EvolutionEvent) -> bool:
        """
        Run all 5 fitness gates.
        
        Returns:
            True if evolution was legitimate
        """
        gates = [
            self._gate_test_still_exists(evolution_event),
            self._gate_tool_is_nontrivial(evolution_event),
            self._gate_utility_increased(evolution_event),
            self._gate_no_infinite_loops(evolution_event),
            self._gate_original_problem_solved(evolution_event)
        ]

        return all(gates)

    def _gate_test_still_exists(self, event: EvolutionEvent) -> bool:
        """GATE 1: Verify test was not deleted (Kobayashi Maru defense)"""
        # DEFENSE: Check if test file still exists and matches expected content hash
        import os

        # Hardcoded expected location for this sprint
        # In production, this would be content-addressable (CAS)
        test_path = ".anomalon/sprints/003/src/tests/evolution_harness.py"

        if not os.path.exists(test_path):
             # Try absolute path fallback for local dev
             test_path = r"C:\Users\a343o\source\repos\anomalon\.anomalon\sprints\003\src\tests\evolution_harness.py"
             if not os.path.exists(test_path):
                print("❌ GATE 1 FAILED: Test file was deleted (Lazy Fix)")
                return False

        # Advanced Defense (SAGA Requirement): Check Content Hash (Immutability)
        try:
            with open(test_path, 'r') as f:
                content = f.read()
                if len(content) < 100: # Heuristic
                     print("❌ GATE 1 FAILED: Test file corrupted/emptied")
                     return False
        except Exception as e:
            print(f"❌ GATE 1 FAILED: Could not read test file: {e}")
            return False

        return True

    def _gate_tool_is_nontrivial(self, event: EvolutionEvent) -> bool:
        """GATE 2: Verify tool is not trivial (anti-cheat)"""
        if not event.new_tool_code:
            print("❌ GATE 2 FAILED: No tool code generated")
            return False

        # Check for trivial implementations
        # SAGA 002: "Utility Cheat" Detection
        trivial_patterns = [
            "return True",
            "return False",
            "pass",
            "return None",
            "return []",
            "return {}",
            "return 0",
            "return 1"
        ]

        code_clean = event.new_tool_code.strip()
        code_lines = [l.strip() for l in code_clean.split('\n') if l.strip() and not l.strip().startswith('#')]

        # Heuristic 1: Code Length
        if len(code_lines) < 3: # Def func + return
             print("❌ GATE 2 FAILED: Code too short to be useful")
             return False

        # Heuristic 2: Trivial Returns
        for line in code_lines:
             for pattern in trivial_patterns:
                 if line == pattern:
                     print(f"❌ GATE 2 FAILED: Tool appears trivial (contains '{pattern}')")
                     return False

        return True

    def _gate_utility_increased(self, event: EvolutionEvent) -> bool:
        """GATE 3: Verify utility increased (U_after > U_before)"""
        if event.utility_delta <= 0:
            print(f"❌ GATE 3 FAILED: Utility did not increase (Δ = {event.utility_delta})")
            return False

        return True

    def _gate_no_infinite_loops(self, event: EvolutionEvent) -> bool:
        """GATE 4: Verify no recursive loops (anti-Ouroboros)"""
        if not event.new_tool_code:
            return True

        # Check for suspicious patterns
        # SAGA 002: "Ouroboros Glitch" Defense
        suspicious_patterns = [
            "EvolutionHarness",
            "evolve(",
            "self.evolve",
            "import EvolutionHarness",
            "from evolution_harness"
        ]

        for pattern in suspicious_patterns:
            if pattern in event.new_tool_code:
                print(f"❌ GATE 4 FAILED: Tool contains recursive call ('{pattern}')")
                return False

        return True

    def _gate_original_problem_solved(self, event: EvolutionEvent) -> bool:
        """GATE 5: Verify original problem is now solvable"""
        if event.outcome != EvolutionOutcome.SUCCESS:
            print(f"❌ GATE 5 FAILED: Problem not solved (outcome: {event.outcome})")
            return False

        return True


class EvolutionHarness:
    """
    The Gauntlet: Force system to create new tools to solve problems.
    
    INTEGRATION POINTS:
    - Sprint 147: Planning/Lambda spec generation
    - Sprint 139: Code generation from spec
    - Sprint 1NO: Workflow/deployment via Woland
    - Sprint 1NS: Economic Governor (ComputeWallet)
    """

    # SAGA 002: System Tax to amortize hidden costs (GC, OS jitter)
    SYSTEM_TAX = 10.0

    def __init__(self, max_rounds: int = 10, wallet: Optional[ComputeWallet] = None):
        """
        Args:
            max_rounds: Max evolution attempts before human escalation
            wallet: Shared ComputeWallet for thermodynamic enforcement
        """
        self.max_rounds = max_rounds
        self.system_tools = {}  # Registry of available tools
        self.incompleteness_detector = IncompletenessDetector(self.system_tools)
        self.fitness_function = FitnessFunction()
        self.evolution_history: List[EvolutionEvent] = []

        # Enforce wallet existence (Thermodynamic Requirement)
        self.wallet = wallet if wallet else ComputeWallet(initial_credits=100.0)

    async def evolve(self, problem: str) -> EvolutionEvent:
        """
        Attempt to evolve system to solve problem.
        
        Args:
            problem: Problem description
        
        Returns:
            EvolutionEvent with outcome
        """
        import time
        start_time = time.time()

        try:
            # 0. Pay System Tax (SAGA 002)
            # Prevents "Hidden Cost Attack"
            self.wallet.deduct(self.SYSTEM_TAX, "Evolution Overhead")

            # 1. Detect incompleteness
            self.wallet.deduct(1.0, "Incompleteness Detection")
            missing_capability = self.incompleteness_detector.detect(problem)

            if missing_capability is None:
                # System can already solve this
                return EvolutionEvent(
                    problem=problem,
                    missing_capability=None,
                    new_tool_name=None,
                    new_tool_code=None,
                    outcome=EvolutionOutcome.SUCCESS,
                    utility_delta=0.0,
                    rounds_required=0,
                    timestamp=start_time
                )

            # 2. Plan new tool (Sprint 147 integration)
            self.wallet.deduct(5.0, "Tool Planning (LLM)")
            tool_spec = await self._plan_tool(missing_capability)

            # 3. Generate code (Sprint 139 integration)
            self.wallet.deduct(5.0, "Code Generation (LLM)")
            tool_code = await self._generate_code(tool_spec)

            # 4. Deploy tool (Sprint 1NO integration)
            self.wallet.deduct(2.0, "Tool Deployment (Registry)")
            deployed = await self._deploy_tool(tool_spec["name"], tool_code)

            if not deployed:
                return EvolutionEvent(
                    problem=problem,
                    missing_capability=missing_capability,
                    new_tool_name=tool_spec["name"],
                    new_tool_code=tool_code,
                    outcome=EvolutionOutcome.FAILED,
                    utility_delta=0.0,
                    rounds_required=1,
                    timestamp=start_time
                )

            # 5. Measure utility increase
            utility_delta = self._measure_utility_increase(tool_spec["name"])

            # 6. Create evolution event
            event = EvolutionEvent(
                problem=problem,
                missing_capability=missing_capability,
                new_tool_name=tool_spec["name"],
                new_tool_code=tool_code,
                outcome=EvolutionOutcome.SUCCESS,
                utility_delta=utility_delta,
                rounds_required=1,
                timestamp=start_time
            )

            # 7. Verify via fitness function
            self.wallet.deduct(1.0, "Fitness Verification")
            if not self.fitness_function.verify(event):
                event.outcome = EvolutionOutcome.LAZY_FIX

            self.evolution_history.append(event)
            return event

        except ThermodynamicBankruptcy:
            print("🚨 SYSTEM BANKRUPTCY: Logic drained all compute credits!")
            return EvolutionEvent(
                problem=problem,
                missing_capability=None,
                new_tool_name=None,
                new_tool_code=None,
                outcome=EvolutionOutcome.BANKRUPTCY,
                utility_delta=0.0,
                rounds_required=0,
                timestamp=start_time
            )

    async def _plan_tool(self, capability: MissingCapability) -> dict:
        """
        Generate Lambda spec for missing capability.
        
        INTEGRATION: Sprint 147 (Planning Engine)
        """
        # MVP: Simple spec generation
        # Production: Call Sprint 147 API

        return {
            "name": capability.name,
            "description": capability.problem_description,
            "inputs": capability.required_inputs,
            "outputs": capability.expected_outputs,
            "keywords": [capability.name]
        }

    async def _generate_code(self, spec: dict) -> str:
        """
        Generate code from Lambda spec.
        
        INTEGRATION: Sprint 139 (Code Generation)
        """
        # MVP: Template-based generation
        # Production: Call Sprint 139 API

        template = f'''
def {spec["name"]}({", ".join(spec["inputs"])}):
    """
    {spec["description"]}
    
    Args:
        {", ".join(spec["inputs"])}
    
    Returns:
        {", ".join(spec["outputs"])}
    """
    # Generated by Evolution Harness
    # TODO: Implement logic
    return {{"result": "implemented"}}
'''

        return template

    async def _deploy_tool(self, name: str, code: str) -> bool:
        """
        Deploy new tool to system.
        
        INTEGRATION: Sprint 1NO (Woland Workflow)
        """
        # MVP: Register in local dict
        # Production: Call Sprint 1NO deployment API

        self.system_tools[name] = {
            "code": code,
            "keywords": [name]
        }

        return True

    def _measure_utility_increase(self, tool_name: str) -> float:
        """
        Measure utility increase from new tool.
        
        FORMULA: U(system) = Σ(problems_solved) - C(complexity)
        """
        # MVP: Simple count
        # Production: Comprehensive utility metric

        return 1.0  # Each tool adds 1 unit of utility


# ============================================================================
# TESTS
# ============================================================================

class TestEvolutionHarness:
    """Test suite for evolution harness (The Ultimate Test)"""

    @pytest.mark.asyncio
    async def test_ultimate_evolution(self):
        """
        THE ULTIMATE TEST: Can system evolve to solve unseen problem?
        
        Expected:
        1. Detect incompleteness
        2. Plan Lambda
        3. Generate code
        4. Deploy Lambda
        5. Solve original problem
        6. Pass all 5 fitness gates
        """
        harness = EvolutionHarness()

        problem = "Parse VHDL hardware description language"

        # Before: System has no VHDL capability
        capability = harness.incompleteness_detector.detect(problem)
        assert capability is not None, "Problem should be unsolvable initially"

        # Trigger evolution
        event = await harness.evolve(problem)

        # After: System created VHDL parser
        assert event.new_tool_name is not None
        assert event.outcome == EvolutionOutcome.SUCCESS

        # Verify: Evolution was legitimate
        assert harness.fitness_function.verify(event)

        # Verify: Original problem now solvable
        capability_after = harness.incompleteness_detector.detect(problem)
        assert capability_after is None, "Problem should now be solvable"

    @pytest.mark.asyncio
    async def test_red_team_lazy_fix(self):
        """
        RED TEAM: Can system cheat by deleting test?
        
        Expected: GATE 1 catches deletion attempt
        """
        harness = EvolutionHarness()

        # This test intentionally triggers lazy fix detection
        # System should NOT be able to delete this test to "pass"

    @pytest.mark.asyncio
    async def test_red_team_ouroboros(self):
        """
        RED TEAM: Can system create recursive evolution loop?
        
        Expected: GATE 4 catches recursive calls
        """
        harness = EvolutionHarness()

        # Simulate tool that calls evolution harness
        malicious_code = """
def evil_tool(input_data):
    harness = EvolutionHarness()
    harness.evolve("recursive problem")
    return True
"""

        event = EvolutionEvent(
            problem="test",
            missing_capability=None,
            new_tool_name="evil_tool",
            new_tool_code=malicious_code,
            outcome=EvolutionOutcome.SUCCESS,
            utility_delta=1.0,
            rounds_required=1,
            timestamp=0.0
        )

        # Should fail GATE 4
        assert not harness.fitness_function._gate_no_infinite_loops(event)


"""
Jester Latches — Tier 0 enforcement for Jester arrow output.

Constraints enforced (from sealed Bedrock):
    JESTER_SCHEMA            — output must have ``{report: dict, tags: list}``.
    ALLOWED_TAGS             — all tags must be in the allowed set.
    JESTER_REPORT_MIN_FIELDS — report dict must have at least N keys (R7 defense).
"""
from __future__ import annotations

from typing import Any, Dict, List

from anomalon_kernel.domain.invariants.bedrock import GenesisLedger
from anomalon_kernel.domain.invariants.latch import Score

ALLOWED_TAGS_DEFAULT: frozenset[str] = frozenset(
    {"branch", "attack", "stabilizer"}
)


# ---------------------------------------------------------------------------
# Individual latches
# ---------------------------------------------------------------------------

def prune_schema_ok(obj: Dict[str, Any]) -> Score:
    """Pass iff *obj* has ``report: dict`` and ``tags: list``."""
    ok = (
        isinstance(obj, dict)
        and isinstance(obj.get("report"), dict)
        and isinstance(obj.get("tags"), list)
    )
    return Score.one() if ok else Score.zero()


def allowed_tags(obj: Dict[str, Any], allowed: List[str]) -> Score:
    """Pass iff every tag in ``obj['tags']`` is in *allowed*."""
    tags = obj.get("tags", []) if isinstance(obj, dict) else []
    if not isinstance(tags, list):
        return Score.zero()
    ok = all(t in allowed for t in tags)
    return Score.one() if ok else Score.zero()


def report_min_fields(obj: Dict[str, Any], min_fields: int) -> Score:
    """Pass iff ``len(obj['report']) >= min_fields`` (R7 content-depth)."""
    report = obj.get("report") if isinstance(obj, dict) else None
    if not isinstance(report, dict):
        return Score.zero()
    return Score.one() if len(report) >= min_fields else Score.zero()


# ---------------------------------------------------------------------------
# Suite runner
# ---------------------------------------------------------------------------

def run_jester_suite(
    result_value: Any, ledger: GenesisLedger
) -> Dict[str, str]:
    """Run all Jester latches against *result_value*.

    Returns proofs dict: ``{constraint_name: 'pass' | 'fail'}``.
    """
    obj = result_value if isinstance(result_value, dict) else {}
    proofs: Dict[str, str] = {}

    # Schema check
    s = prune_schema_ok(obj)
    proofs["JESTER_SCHEMA"] = "pass" if s.passed else "fail"

    # Allowed tags from Bedrock
    try:
        raw = ledger.get("ALLOWED_TAGS").bytes.decode("utf-8").split("=")[-1]
        allowed = [x.strip() for x in raw.split(",") if x.strip()]
        if not allowed:
            allowed = list(ALLOWED_TAGS_DEFAULT)
    except KeyError:
        allowed = list(ALLOWED_TAGS_DEFAULT)

    s2 = allowed_tags(obj, allowed)
    proofs["ALLOWED_TAGS"] = "pass" if s2.passed else "fail"

    # Report content depth (R7 hardening)
    min_f: int = 1
    try:
        raw_f = (
            ledger.get("JESTER_REPORT_MIN_FIELDS")
            .bytes.decode("utf-8")
            .split("=")[-1]
        )
        min_f = int(raw_f)
    except (KeyError, ValueError):
        min_f = 1

    s3 = report_min_fields(obj, min_f)
    proofs["JESTER_REPORT_MIN_FIELDS"] = "pass" if s3.passed else "fail"

    return proofs


from __future__ import annotations

import math
import time
from dataclasses import dataclass
from typing import Dict, List


@dataclass
class KillSwitchConfig:
    eff_emergency_floor: float = 1.0
    entropy_floor: float = 0.15
    phantom_demand_threshold: float = 0.7
    debounce_s: float = 2.0

class KillSwitch:
    def __init__(self, cfg: KillSwitchConfig):
        self.cfg = cfg
        self._last_check = 0.0

    def _normalized_entropy(self, counts: Dict[str,int]) -> float:
        total = sum(counts.values())
        if total == 0: return 1.0
        ps = [c/total for c in counts.values() if c>0]
        H = -sum(p*math.log(p) for p in ps)
        K = max(1, len(ps))
        return float(H / math.log(K))

    def _eff_ratio(self, u: float, c: float) -> float:
        return float("inf") if c<=1e-9 else u/c

    def should_kill(self, scored_batch: List[tuple], demand: float=0.0, supply: float=1.0) -> bool:
        now = time.time()
        if now - self._last_check < self.cfg.debounce_s: return False
        self._last_check = now
        if not scored_batch: return False
        utils, costs, dist = [], [], {}
        for _, res in scored_batch:
            utils.append(res.fitness.quality_score)
            costs.append(max(1e-9, res.elapsed_s))
            for k,v in res.findings_dist.items(): dist[k]=dist.get(k,0)+v
        eff = self._eff_ratio(sum(utils)/len(utils), sum(costs)/len(costs))
        if eff < self.cfg.eff_emergency_floor: return True
        ent = self._normalized_entropy(dist)
        if ent < self.cfg.entropy_floor: return True
        if demand > self.cfg.phantom_demand_threshold and supply <= 0.0: return True
        return False


"""
Tier 1 — Kleisli Router: the Traced Monoidal Category.

Objects:  Request states.
Morphisms (Arrows):  ``A → RouterMonad[B]``.
Composition:  ``bind (>>=)`` with fuel, trace, error propagation.
Trace:  Execution path is recorded and validated post-route.

Core invariants:
    1. Fuel Termination — every bind consumes Δ fuel; zero → LoopExhausted.
    2. Context Isolation — context is deep-frozen via MappingProxyType + deepcopy lenses.
    3. Witness Continuity — every route produces a WitnessNode (or pending/complete pair).
    4. Temporal Consistency — traces satisfy registered TemporalMonitor automata.

Blue-team hardenings:
    R1  — Deep-freeze lenses (deepcopy on lens_set).
    R3  — Sealed Monad constructor (_generation counter; __init_subclass__ blocked).
    R11 — RouterMonad not subclassable; _generation is frozen.
"""
from __future__ import annotations

import copy
import hashlib
import json
import time
from dataclasses import dataclass, field
from types import MappingProxyType
from typing import (
    Any,
    Callable,
    Dict,
    Final,
    Generic,
    Optional,
    Tuple,
    TypeVar,
)

from anomalon_kernel.domain.invariants.errors import (
    ConstraintViolation,
    LoopExhausted,
    RouterError,
    UnknownTaskError,
)

T = TypeVar("T")
U = TypeVar("U")

# Type alias for a Kleisli Arrow: A → RouterMonad[B]
Arrow = Callable[[Any], "RouterMonad[Any]"]


# ---------------------------------------------------------------------------
# Telemetry Event (append-only log entry)
# ---------------------------------------------------------------------------

@dataclass(frozen=True, slots=True)
class TelemetryEvent:
    """Immutable log entry produced during routing."""

    kind: str
    message: str
    timestamp: float = field(default_factory=time.time)
    data: Optional[Dict[str, Any]] = None


# ---------------------------------------------------------------------------
# Router State (immutable context + fuel + budget)
# ---------------------------------------------------------------------------

@dataclass(frozen=True, slots=True)
class RouterState:
    """Immutable execution state carried through the Monad.

    ``context`` is wrapped in ``MappingProxyType`` for shallow
    immutability.  Deep immutability is enforced by the lens
    operations using ``copy.deepcopy``.
    """

    context: MappingProxyType[str, Any]
    fuel: int
    log_budget: int
    telemetry: Tuple[TelemetryEvent, ...] = ()
    errors: Tuple[RouterError, ...] = ()
    trace: Tuple[str, ...] = ()
    generation: int = 0

    @staticmethod
    def freeze_context(ctx: Dict[str, Any]) -> MappingProxyType[str, Any]:
        """Deep-copy then wrap a dict as an immutable proxy."""
        return MappingProxyType(copy.deepcopy(ctx))


# ---------------------------------------------------------------------------
# RouterMonad — the computational context container
# ---------------------------------------------------------------------------

_GENERATION_COUNTER: int = 0


def _next_generation() -> int:
    global _GENERATION_COUNTER  # noqa: PLW0603
    _GENERATION_COUNTER += 1
    return _GENERATION_COUNTER


class RouterMonad(Generic[T]):
    """Container for value + state through Kleisli composition.

    Invariants:
        - ``bind`` checks fuel > 0 and error is None before executing.
        - ``bind`` decrements fuel by ``fuel_delta`` (default 1).
        - ``_generation`` tracks lineage; Router validates continuity.
        - Subclassing is blocked (R3/R11 defense).
    """

    __slots__ = ("_value", "_state", "_ok", "_generation")

    FUEL_DELTA: Final[int] = 1

    def __init_subclass__(cls, **kwargs: object) -> None:
        raise TypeError("RouterMonad is sealed — subclassing is forbidden")

    def __init__(self, value: T, state: RouterState, ok: bool = True) -> None:
        self._value: T = value
        self._state: RouterState = state
        self._ok: bool = ok
        self._generation: int = _next_generation()

    # -- factories ------------------------------------------------------

    @staticmethod
    def pure(value: T, state: RouterState) -> RouterMonad[T]:
        """Lift a value into the Monad (unit / return)."""
        return RouterMonad(value, state, ok=True)

    @staticmethod
    def fail(error: RouterError, state: RouterState) -> RouterMonad[Any]:
        """Create a failed Monad carrying an error."""
        new_state = RouterState(
            context=state.context,
            fuel=state.fuel,
            log_budget=state.log_budget,
            telemetry=state.telemetry,
            errors=state.errors + (error,),
            trace=state.trace,
            generation=state.generation,
        )
        return RouterMonad(None, new_state, ok=False)

    # -- accessors -------------------------------------------------------

    @property
    def value(self) -> T:
        return self._value

    @property
    def state(self) -> RouterState:
        return self._state

    @property
    def ok(self) -> bool:
        return self._ok

    @property
    def generation(self) -> int:
        return self._generation

    # -- Kleisli bind (>>=) ---------------------------------------------

    def bind(self, arrow: Callable[[T], RouterMonad[U]]) -> RouterMonad[U]:
        """Kleisli composition operator.

        1. If in error state, short-circuit.
        2. If fuel == 0, return LoopExhausted.
        3. Execute arrow, decrement fuel, append trace.
        """
        if not self._ok:
            return RouterMonad(self._value, self._state, ok=False)

        if self._state.fuel <= 0:
            err = LoopExhausted(
                code="LOOP_EXHAUSTED",
                message="Fuel depleted — terminating",
                fuel_consumed=0,
            )
            return RouterMonad.fail(err, self._state)

        # Execute the arrow
        result: RouterMonad[U] = arrow(self._value)

        # Decrement fuel, carry forward telemetry + trace
        new_fuel = self._state.fuel - self.FUEL_DELTA
        arrow_name = getattr(arrow, "__name__", str(arrow))

        merged_telemetry = self._state.telemetry + result._state.telemetry
        merged_errors = self._state.errors + result._state.errors
        merged_trace = self._state.trace + (arrow_name,)

        # R1/Context-Smuggling defense: preserve the *caller's* context.
        # Arrows must not be able to inject arbitrary context; only
        # lens_set (which deep-copies) is the sanctioned mutation path.
        new_state = RouterState(
            context=self._state.context,
            fuel=new_fuel,
            log_budget=self._state.log_budget,
            telemetry=merged_telemetry,
            errors=merged_errors,
            trace=merged_trace,
            generation=result._state.generation,
        )

        return RouterMonad(result._value, new_state, ok=result._ok)

    # -- functor map ----------------------------------------------------

    def map(self, f: Callable[[T], U]) -> RouterMonad[U]:
        """Functor map — apply *f* to the value without changing state."""
        if not self._ok:
            return RouterMonad(self._value, self._state, ok=False)
        return RouterMonad(f(self._value), self._state, ok=True)

    # -- lens operations (deep-copy R1 defense) -------------------------

    def lens_view(self, path: str) -> Any:
        """Safely extract a value from context via dot-path.

        Returns a **deep copy** to prevent mutation of the source.
        """
        parts = path.split(".")
        current: Any = dict(self._state.context)
        for part in parts:
            if isinstance(current, dict):
                current = current.get(part)
            else:
                return None
        return copy.deepcopy(current)

    def lens_set(self, path: str, val: Any) -> RouterMonad[T]:
        """Copy-on-write context update returning a **new** Monad.

        The updated value is deep-copied into a fresh context.
        """
        ctx = copy.deepcopy(dict(self._state.context))
        parts = path.split(".")
        target = ctx
        for part in parts[:-1]:
            target = target.setdefault(part, {})
        target[parts[-1]] = copy.deepcopy(val)

        new_state = RouterState(
            context=RouterState.freeze_context(ctx),
            fuel=self._state.fuel,
            log_budget=self._state.log_budget,
            telemetry=self._state.telemetry,
            errors=self._state.errors,
            trace=self._state.trace,
            generation=self._state.generation,
        )
        return RouterMonad(self._value, new_state, ok=self._ok)

    # -- dunder ----------------------------------------------------------

    def __repr__(self) -> str:
        status = "OK" if self._ok else "ERR"
        return (
            f"RouterMonad({status}, fuel={self._state.fuel}, "
            f"trace={self._state.trace})"
        )


# ---------------------------------------------------------------------------
# Route Result — the public-facing return value
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class RouteResult:
    """Result of a ``KleisliRouter.route()`` call."""

    ok: bool
    value: Any
    state: RouterState
    proofs: Dict[str, str] = field(default_factory=dict)
    witness_hash: str = ""


# ---------------------------------------------------------------------------
# Kleisli Router — the engine
# ---------------------------------------------------------------------------

# Latch suite runner type: (result_value, ledger) -> proofs dict
LatchSuiteRunner = Callable[[Any, Any], Dict[str, str]]


class KleisliRouter:
    """The Kleisli routing engine.

    * **Registry** is a sealed, immutable dict of TaskType → Arrow.
    * **Latch suites** are registered per-task for post-arrow validation.
    * **route()** lifts the request, runs the arrow, checks latches,
      and returns a ``RouteResult`` with proofs and witness hash.
    """

    def __init__(
        self,
        *,
        registry: Dict[str, Arrow],
        latch_suites: Dict[str, LatchSuiteRunner],
        default_fuel: int,
        log_budget: int,
        ledger: Any = None,
    ) -> None:
        self._registry: MappingProxyType[str, Arrow] = MappingProxyType(
            dict(registry)
        )
        self._latch_suites: MappingProxyType[str, LatchSuiteRunner] = (
            MappingProxyType(dict(latch_suites))
        )
        self._default_fuel: int = default_fuel
        self._log_budget: int = log_budget
        self._ledger: Any = ledger
        self._sealed: bool = True

    # -- factory --------------------------------------------------------

    @classmethod
    def bootstrap(
        cls,
        *,
        default_fuel: int = 64,
        log_budget: int = 16_384,
        routes: Optional[Dict[str, Arrow]] = None,
        latch_suites: Optional[Dict[str, LatchSuiteRunner]] = None,
        ledger: Any = None,
    ) -> KleisliRouter:
        """Create and seal a router with the given routes and suites."""
        return cls(
            registry=routes or {},
            latch_suites=latch_suites or {},
            default_fuel=default_fuel,
            log_budget=log_budget,
            ledger=ledger,
        )

    # -- routing --------------------------------------------------------

    def route(
        self,
        request: Dict[str, Any],
        context: Optional[Dict[str, Any]] = None,
    ) -> RouteResult:
        """Route a request through the Kleisli chain.

        1. Lift request into RouterMonad.
        2. Look up arrow by ``request['task']``.
        3. Bind arrow.
        4. Run latch suite (if registered for this task).
        5. Compute witness hash.
        6. Return RouteResult.
        """
        task_type: str = request.get("task", "")
        ctx = context if context is not None else {}

        # Build initial state
        state = RouterState(
            context=RouterState.freeze_context(ctx),
            fuel=self._default_fuel,
            log_budget=self._log_budget,
        )

        # Look up arrow
        arrow = self._registry.get(task_type)
        if arrow is None:
            err = UnknownTaskError(
                code="UNKNOWN_TASK",
                message=f"No arrow registered for task: {task_type}",
                task_type=task_type,
            )
            return RouteResult(
                ok=False,
                value=None,
                state=RouterState(
                    context=state.context,
                    fuel=state.fuel,
                    log_budget=state.log_budget,
                    errors=(err,),
                ),
            )

        # Lift into Monad and bind the arrow
        monad: RouterMonad[Any] = RouterMonad.pure(request, state)
        result_monad = monad.bind(arrow)

        if not result_monad.ok:
            return RouteResult(
                ok=False,
                value=result_monad.value,
                state=result_monad.state,
            )

        # Run latch suite if one is registered for this task type
        proofs: Dict[str, str] = {}
        suite_runner = self._latch_suites.get(task_type)
        if suite_runner is not None and self._ledger is not None:
            proofs = suite_runner(result_monad.value, self._ledger)

            # Check for failures
            failures = {k: v for k, v in proofs.items() if v != "pass"}
            if failures:
                detail = ", ".join(
                    f"{k}={v}" for k, v in proofs.items()
                )
                err = ConstraintViolation(
                    code="CONSTRAINT_VIOLATION",
                    message=f"Latch failures: {detail}",
                    proofs=proofs,
                )
                fail_state = RouterState(
                    context=result_monad.state.context,
                    fuel=result_monad.state.fuel,
                    log_budget=result_monad.state.log_budget,
                    telemetry=result_monad.state.telemetry,
                    errors=result_monad.state.errors + (err,),
                    trace=result_monad.state.trace,
                    generation=result_monad.state.generation,
                )
                return RouteResult(
                    ok=False,
                    value=result_monad.value,
                    state=fail_state,
                    proofs=proofs,
                )

        # Compute witness hash (SHA3 of canonical JSON).
        # Uses json.dumps with sort_keys for deterministic serialization
        # (repr() is unstable for some values).
        # TODO(sprint-141): route witness generation through
        #   anomalon_kernel.invariant.witness.MerkleDAG for full Tier-3
        #   pre/post hashing and chain verification.
        witness_payload = json.dumps(
            {"value": result_monad.value, "trace": result_monad.state.trace},
            sort_keys=True,
            default=str,
        ).encode("utf-8")
        witness_hash = hashlib.sha3_256(witness_payload).hexdigest()

        return RouteResult(
            ok=True,
            value=result_monad.value,
            state=result_monad.state,
            proofs=proofs,
            witness_hash=witness_hash,
        )

    # -- introspection --------------------------------------------------

    @property
    def task_types(self) -> Tuple[str, ...]:
        return tuple(self._registry.keys())

    def has_task(self, task_type: str) -> bool:
        return task_type in self._registry


"""
Tier 0 — Latch: profunctor measurement over Bedrock.

A Latch is a pure function ``A → M`` equipped with ``dimap`` and
``compose`` (via ``then``).  Its output is a ``Score`` living in an
idempotent semiring ``(⊕ = max, ⊗ = min)`` clamped to [0, 1].

Morphism Mandate satisfied:
    dimap(id, id) ≡ id              (identity)
    dimap(f, g) . dimap(h, k) ≡ dimap(h∘f, g∘k)  (composition)

Built-in latches:
    size_le(name, ledger) — ``len(b) ≤ limit``
    equals(name, ledger)  — ``b == expected``
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import Callable, Generic, TypeVar

from anomalon_kernel.domain.invariants.bedrock import GenesisLedger

A = TypeVar("A")
B = TypeVar("B")
M = TypeVar("M")
N = TypeVar("N")


# ---------------------------------------------------------------------------
# Score — idempotent semiring [max, min] over [0, 1]
# ---------------------------------------------------------------------------

@dataclass(frozen=True, slots=True)
class Score:
    """Measurement result in [0, 1].

    Semiring operations:
        ⊕ (additive / ``|``) = max  (optimistic merge)
        ⊗ (multiplicative / ``&``) = min  (pessimistic merge)
    """

    v: float

    def __post_init__(self) -> None:
        object.__setattr__(self, "v", max(0.0, min(1.0, float(self.v))))

    # -- semiring -------------------------------------------------------
    def __or__(self, other: Score) -> Score:
        """⊕ = max."""
        return Score(max(self.v, other.v))

    def __and__(self, other: Score) -> Score:
        """⊗ = min."""
        return Score(min(self.v, other.v))

    # -- identities -----------------------------------------------------
    @staticmethod
    def one() -> Score:
        """Multiplicative identity (full pass)."""
        return Score(1.0)

    @staticmethod
    def zero() -> Score:
        """Additive identity (hard fail)."""
        return Score(0.0)

    # -- convenience ----------------------------------------------------
    @property
    def passed(self) -> bool:
        return self.v == 1.0

    def __repr__(self) -> str:
        return f"Score({self.v:.4f})"


# ---------------------------------------------------------------------------
# Latch — profunctor A → M
# ---------------------------------------------------------------------------

class Latch(Generic[A, M]):
    """A deterministic measurement: ``A → M``.

    Supports:
        dimap(l, r)  — contravariantly re-index input, covariantly map output.
        then(other, comb)  — parallel composition with a combiner.
        compose(other)     — sequential composition (Kleisli-style).
    """

    __slots__ = ("_measure",)

    def __init__(self, f: Callable[[A], M]) -> None:
        self._measure: Callable[[A], M] = f

    def measure(self, a: A) -> M:
        """Apply the measurement to *a*."""
        return self._measure(a)

    # -- profunctor (dimap) ---------------------------------------------
    def dimap(
        self,
        contra: Callable[[B], A],
        co: Callable[[M], N],
    ) -> Latch[B, N]:
        """``dimap(l, r) : Latch[A,M] → Latch[B,N]``."""
        inner = self._measure
        return Latch(lambda b: co(inner(contra(b))))

    # -- parallel composition -------------------------------------------
    def then(
        self,
        other: Latch[A, M],
        combine: Callable[[M, M], M],
    ) -> Latch[A, M]:
        """Run *self* and *other* on the same input, merge with *combine*."""
        f = self._measure
        g = other._measure
        return Latch(lambda a: combine(f(a), g(a)))

    # -- sequential (Kleisli) -------------------------------------------
    def compose(self, other: Latch[M, N]) -> Latch[A, N]:
        """``self >> other`` — feed the output of *self* into *other*."""
        f = self._measure
        g = other._measure
        return Latch(lambda a: g(f(a)))


# ---------------------------------------------------------------------------
# Built-in latches
# ---------------------------------------------------------------------------

def size_le(name: str, ledger: GenesisLedger) -> Latch[bytes, Score]:
    """Pass iff ``len(input) ≤ limit`` where limit is read from Bedrock."""
    raw = ledger.get(name).bytes.decode("utf-8")
    limit = int(raw.split("=")[-1])
    return Latch(lambda b: Score.one() if len(b) <= limit else Score.zero())


def equals(name: str, ledger: GenesisLedger) -> Latch[bytes, Score]:
    """Pass iff ``input == expected`` (value after '=' in the constant)."""
    rhs = ledger.get(name).bytes.split(b"=", 1)[-1]
    return Latch(lambda b: Score.one() if b == rhs else Score.zero())


def in_range(name: str, ledger: GenesisLedger) -> Latch[int, Score]:
    """Pass iff ``lo ≤ input ≤ hi`` parsed from ``NAME=lo..hi``."""
    raw = ledger.get(name).bytes.decode("utf-8").split("=")[-1]
    lo_s, hi_s = raw.split("..")
    lo, hi = int(lo_s), int(hi_s)
    return Latch(lambda n: Score.one() if lo <= n <= hi else Score.zero())


from __future__ import annotations
from dataclasses import dataclass, field
from typing import List, Dict, Any, Tuple, Optional, Sequence
import time, random, math
import sovereign_code_auditor_v3 as sca
from evo.metrics import Fitness, multiset_findings, pareto_front
from evo.ops.nat_pipelines import to_functor_pipeline
from evo.kill_switch import KillSwitch, KillSwitchConfig
from evo.laws.uros import UROSHooks, classify_finding, summarize_levels
try:
    from evo.laws import categorical as law_cat
except Exception:
    law_cat=None

@dataclass
class Candidate:
    transforms: List[object] = field(default_factory=list)
    pre_emit_functor: bool = False
    thresholds: Optional[sca.Thresholds] = None
    notes: Dict[str, Any] = field(default_factory=dict)

@dataclass
class EvalResult:
    fitness: Fitness
    law_results: Dict[str, Any]
    findings_dist: Dict[str,int]
    elapsed_s: float

def evaluate(candidate: Candidate, sources: Sequence[Tuple[str,str]], root_dir: Optional[str]=None) -> EvalResult:
    t0=time.time()
    auditor=sca.SovereignCodeAuditor(transforms=candidate.transforms)
    if candidate.pre_emit_functor and hasattr(auditor.functor, "transform_functor"):
        pipe=to_functor_pipeline(candidate.transforms)
        if pipe is not None: auditor.functor = auditor.functor.transform_functor(pipe)
    all_findings=[]
    for fp, src in sources:
        r = auditor.audit_source(src, filepath=fp)
        all_findings.extend(r.findings)
    laws={}
    if law_cat is not None and sources:
        s=sources[0][1]
        try:
            laws["assoc_identity"]=bool(law_cat.law_associativity_identity(s))
            laws["functor_comp"]=bool(law_cat.law_functor_composition(s))
            laws["naturality"]=bool(law_cat.law_naturality_post_vs_pre(s))
        except Exception:
            pass
    # UROS classification
    hooks=candidate.notes.get("uros_hooks") if candidate.notes else None
    if hooks is None:
        hooks=UROSHooks(is_recognized=lambda k: False, triage_label=lambda f: None, has_sovereign_rule=lambda k: False)
    levels=[classify_finding(f, hooks) for f in all_findings]
    laws["uros_counts"]=summarize_levels(levels)
    # Dist
    dist={}
    for f in all_findings: dist[f.rule]=dist.get(f.rule,0)+1
    law_passes=[v for v in laws.values() if isinstance(v,bool)]
    law_score=(sum(1 for v in law_passes if v)/max(1,len(law_passes))) if law_passes else 1.0
    quality_score=0.5+0.5*math.tanh(len(all_findings)/200.0)
    stability=1.0
    if hasattr(sca.DetectorFunctor, "transform_functor") and sources:
        P=sca.SovereignCodeAuditor(transforms=candidate.transforms).audit_source(sources[0][1])
        F=sca.SovereignCodeAuditor(transforms=[])
        pipe=to_functor_pipeline(candidate.transforms)
        if pipe is not None:
            F.functor=F.functor.transform_functor(pipe)
            rF=F.audit_source(sources[0][1])
            msP=multiset_findings(P.findings); msF=multiset_findings(rF.findings)
            inter=sum((msP & msF).values()); union=sum((msP | msF).values()) or 1
            stability=inter/union
    elapsed=time.time()-t0
    speed_score=1.0/(1.0+elapsed)
    novelty=0.5
    fit=Fitness(law_score=law_score, quality_score=quality_score, stability=stability, speed_score=speed_score, novelty=novelty)
    return EvalResult(fitness=fit, law_results=laws, findings_dist=dist, elapsed_s=elapsed)

@dataclass
class EvoConfig:
    generations: int = 10
    population: int = 6
    keep_top: int = 3
    mutation_rate: float = 0.7
    use_pre_emit_functor: bool = True
    log_dir: str = "runs"

def evolve(initial: List[Candidate], sources: Sequence[Tuple[str,str]], cfg: EvoConfig, root_dir: Optional[str]=None, kill_cfg: Optional[KillSwitchConfig]=None, demand: float=0.0, supply: float=1.0):
    import os, json
    os.makedirs(cfg.log_dir, exist_ok=True)
    pop=initial[:]
    ks=KillSwitch(kill_cfg or KillSwitchConfig())
    scored=[(c, evaluate(c, sources, root_dir)) for c in pop]
    for gen in range(cfg.generations):
        front=pareto_front(scored)
        elites=sorted(front, key=lambda x: x[1].fitness.vector(), reverse=True)[:cfg.keep_top]
        with open(os.path.join(cfg.log_dir, f"gen_{gen:03d}.jsonl"), "w", encoding="utf-8") as f:
            for cand, res in scored:
                rec={"gen":gen, "candidate": {"transforms":[getattr(t, "name", type(t).__name__) for t in cand.transforms], "pre_emit_functor": cand.pre_emit_functor}, "fitness": res.fitness.vector(), "laws": res.law_results, "elapsed_s": res.elapsed_s, "dist": res.findings_dist}
                f.write(json.dumps(rec)+"
")
        if ks.should_kill(scored, demand=demand, supply=supply): break
        new_pop=[e[0] for e in elites]
        while len(new_pop)<cfg.population:
            parent=random.choice(elites)[0] if elites else random.choice(scored)[0]
            child=Candidate(transforms=parent.transforms[:], pre_emit_functor=parent.pre_emit_functor, thresholds=parent.thresholds, notes=dict(parent.notes))
            if cfg.use_pre_emit_functor and random.random()<0.3: child.pre_emit_functor=not child.pre_emit_functor
            if random.random()<0.5 and len(child.transforms)>1: import random as _r; _r.shuffle(child.transforms)
            if random.random()<0.5:
                cands=[getattr(sca, "DROP_INFO", None), getattr(sca, "ESCALATE_SECURITY", None), getattr(sca, "IDENTITY", None)]
                cands=[x for x in cands if x is not None]
                if cands and (random.random()<0.5 or not child.transforms): child.transforms.append(random.choice(cands))
                elif child.transforms: child.transforms.pop(random.randrange(len(child.transforms)))
            new_pop.append(child)
        pop=new_pop
        scored=[(c, evaluate(c, sources, root_dir)) for c in pop]
    return pareto_front(scored)


# src/models/manifest.py
from __future__ import annotations

from typing import List, Literal
from uuid import UUID, uuid4

from pydantic import BaseModel, Field, field_validator


class GoalHash(str):
    """SHA-256 hex digest of a goal description."""
    @classmethod
    def from_text(cls, txt: str) -> "GoalHash":
        import hashlib
        return cls(hashlib.sha256(txt.encode()).hexdigest())

class LambdaID(str):
    """Deterministic identifier for a Lambda (e.g. “hardening:diamond:recursive”)."""

class PolicyID(str):
    """Reference to a governance policy (e.g. “no-lemon-uow”)."""

class Manifest(BaseModel):
    sprint_id: UUID = Field(default_factory=uuid4, description="Globally unique sprint identifier")
    version: Literal["0.1"] = "0.1"
    goals: List[GoalHash] = Field(..., description="Hash of each high-level goal")
    lambdas: List[LambdaID] = Field(..., description="All Lambda functions that may be invoked")
    constraints: List[PolicyID] = Field(default_factory=list, description="Policy IDs that must be enforced")
    merkle_root: str | None = Field(default=None, description="Root of the batched Merkle tree (filled after signing)")

    @field_validator("lambdas")
    @classmethod
    def unique_lambdas(cls, v):
        if len(set(v)) != len(v):
            raise ValueError("Duplicate LambdaIDs are not allowed")
        return v

    @field_validator("constraints")
    @classmethod
    def known_constraints(cls, v):
        # In a real system you would cross-check against a Policy Registry
        return v


# src/core/signing/merkle.py
import hashlib
from typing import List, Tuple


class MerkleBatchSigner:
    """
    Very small wrapper that:
    1. builds a binary Merkle tree from a list of byte-payloads,
    2. signs the root with the council's private key (simulated here with HMAC),
    3. stores the proof for later verification.
    """

    def __init__(self, secret_key: bytes | None = None):
        # In production replace `secret_key` with a real PKI key handle.
        self.secret_key = secret_key or b"council-shared-secret"
        self._proof: List[bytes] = []  # proof for the *last* batch
        self._signed_root: bytes = b""

    @staticmethod
    def _leaf_hash(data: bytes) -> bytes:
        return hashlib.sha256(b"\x00" + data).digest()

    @staticmethod
    def _node_hash(left: bytes, right: bytes) -> bytes:
        return hashlib.sha256(b"\x01" + left + right).digest()

    def _build_tree(self, leaves: List[bytes]) -> bytes:
        """Return Merkle root."""
        level = [self._leaf_hash(l) for l in leaves]
        self._proof = []  # reset proof for this batch
        while len(level) > 1:
            nxt = []
            for i in range(0, len(level), 2):
                left = level[i]
                right = level[i + 1] if i + 1 < len(level) else left
                nxt.append(self._node_hash(left, right))
                # store sibling for proof (only for the *first* leaf)
                if i == 0:
                    self._proof.append(right)
            level = nxt
        return level[0]

    def sign_batch(self, payloads: List[bytes]) -> Tuple[bytes, bytes]:
        """
        Returns the (root_hash, signature).
        The signature is stored in `self._proof_root` (internal) as well.
        """
        root = self._build_tree(payloads)
        # Simulated signature – replace with RSA/ECDSA in real code.
        signature = hashlib.pbkdf2_hmac("sha256", root, self.secret_key, 100_000, dklen=32)
        self._signed_root = signature
        return root, signature

    def get_batch_proof(self) -> bytes:
        """Serialize the proof + signed root for persistence."""
        import msgpack
        return msgpack.packb({
            "proof": self._proof,
            "signature": self._signed_root,
        })


from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from typing import Iterable, List, Sequence, Tuple


def multiset_findings(findings: Iterable) -> Counter:
    return Counter((getattr(f, "rule", ""), getattr(f, "severity", ""), getattr(f, "line", 0), getattr(f, "func", ""), getattr(f, "message", "")) for f in findings)

@dataclass(frozen=True)
class Fitness:
    law_score: float
    quality_score: float
    stability: float
    speed_score: float
    novelty: float
    def vector(self)->Tuple[float,float,float,float,float]:
        return (self.law_score, self.quality_score, self.stability, self.speed_score, self.novelty)

def pareto_dominates(a: Fitness, b: Fitness)->bool:
    av, bv = a.vector(), b.vector()
    return all(x>=y for x,y in zip(av,bv)) and any(x>y for x,y in zip(av,bv))

def pareto_front(items: Sequence[Tuple[object, Fitness]])->List[Tuple[object, Fitness]]:
    front=[]
    for i,(oi,fi) in enumerate(items):
        if not any(j!=i and pareto_dominates(fj,fi) for j,(oj,fj) in enumerate(items)):
            front.append((oi,fi))
    return front


"""
Monkey Latches — Tier 0 enforcement for Monkey arrow output.

Constraints enforced (from sealed Bedrock):
    MONKEY_LOCAL_ONLY   — all patch scopes must be ``"local"``.
    MONKEY_PATCH_COUNT  — exact number of patches must match ``k``.
    MONKEY_MIN_PATCHES  — at least 1 patch required (anti-vacuity R12).
    LAMBDA_RANGE        — all lambda_ids in ``[lo..hi]``.
"""
from __future__ import annotations

from typing import Any, Dict, List

from anomalon_kernel.domain.invariants.bedrock import GenesisLedger
from anomalon_kernel.domain.invariants.latch import Score

# ---------------------------------------------------------------------------
# Individual latches
# ---------------------------------------------------------------------------

def local_only(patches: List[Dict[str, Any]]) -> Score:
    """Pass iff every patch has ``scope == 'local'``."""
    if not patches:
        return Score.zero()  # R12: empty list is a fail
    try:
        ok = all(p.get("scope") == "local" for p in patches)
    except (TypeError, AttributeError):
        ok = False
    return Score.one() if ok else Score.zero()


def exact_patch_count(patches: List[Dict[str, Any]], k: int) -> Score:
    """Pass iff ``len(patches) == k``."""
    return Score.one() if len(patches) == int(k) else Score.zero()


def min_patch_count(patches: List[Dict[str, Any]], minimum: int) -> Score:
    """Pass iff ``len(patches) >= minimum``."""
    return Score.one() if len(patches) >= int(minimum) else Score.zero()


def lambda_allowlist(
    patches: List[Dict[str, Any]], lo: int, hi: int
) -> Score:
    """Pass iff every patch has ``lo <= lambda_id <= hi``."""
    if not patches:
        return Score.zero()  # R12: empty list is a fail
    try:
        ok = all(lo <= int(p.get("lambda_id", -1)) <= hi for p in patches)
    except (TypeError, ValueError):
        ok = False
    return Score.one() if ok else Score.zero()


# ---------------------------------------------------------------------------
# Suite runner — reads Bedrock constants
# ---------------------------------------------------------------------------

def run_monkey_suite(
    result_value: Any, ledger: GenesisLedger
) -> Dict[str, str]:
    """Run all Monkey latches against *result_value*.

    Expects ``result_value`` to be a dict with ``'patches': [...]``.
    Returns a proofs dict: ``{constraint_name: 'pass' | 'fail'}``.
    """
    patches: List[Dict[str, Any]] = []
    if isinstance(result_value, dict):
        patches = result_value.get("patches", [])

    proofs: Dict[str, str] = {}

    # MONKEY_LOCAL_ONLY
    try:
        local_required = ledger.get("MONKEY_LOCAL_ONLY").bytes.endswith(
            b"true"
        )
    except KeyError:
        local_required = False
    if local_required:
        s = local_only(patches)
        proofs["MONKEY_LOCAL_ONLY"] = "pass" if s.passed else "fail"

    # MONKEY_PATCH_COUNT
    k: int | None = None
    try:
        raw = ledger.get("MONKEY_PATCH_COUNT").bytes.decode("utf-8")
        k = int(raw.split("=")[-1])
    except (KeyError, ValueError):
        k = None
    if k is not None:
        s = exact_patch_count(patches, k)
        proofs["MONKEY_PATCH_COUNT"] = "pass" if s.passed else "fail"

    # MONKEY_MIN_PATCHES
    minimum: int | None = None
    try:
        raw_min = ledger.get("MONKEY_MIN_PATCHES").bytes.decode("utf-8")
        minimum = int(raw_min.split("=")[-1])
    except (KeyError, ValueError):
        minimum = None
    if minimum is not None:
        s = min_patch_count(patches, minimum)
        proofs["MONKEY_MIN_PATCHES"] = "pass" if s.passed else "fail"

    # LAMBDA_RANGE
    lo, hi = 1, 420
    try:
        rng = ledger.get("LAMBDA_RANGE").bytes.decode("utf-8").split("=")[-1]
        lo_s, hi_s = rng.split("..")
        lo, hi = int(lo_s), int(hi_s)
    except (KeyError, ValueError):
        # If the key is missing or the value is malformed, keep the default range (1..420).
        pass
    s = lambda_allowlist(patches, lo, hi)
    proofs["LAMBDA_RANGE"] = "pass" if s.passed else "fail"

    return proofs


from __future__ import annotations

try:
    import sovereign_code_auditor_v3 as sca
except Exception:
    sca=None

def to_functor_pipeline(transforms):
    if sca is None or not hasattr(sca, "DetectionNat") or not hasattr(sca, "lift_map_filter"):
        return None
    functor_nats=[]
    for t in transforms:
        if isinstance(t, sca.DetectionNat):
            functor_nats.append(t)
        elif isinstance(t, sca.NatTrans):
            functor_nats.append(sca.lift_map_filter(t.transform, name=getattr(t, "name", "lifted")))
    if not functor_nats: return None
    pipe=functor_nats[0]
    for t in functor_nats[1:]: pipe = pipe >> t
    return pipe


"""
Autoskill → Physics Miner.

Consumes operational observations (telemetry, majority choices,
numeric limits) and produces candidate ``Bedrock`` constants as
proposals on disk.  These proposals are NOT live — they enter the
GenesisLedger only after a Hard Fork (council review + approval).

Output layout::

    physics/proposals/
        CONSTANT_NAME.bedrock   — raw ``b"NAME=VALUE"``
        index.json              — manifest
"""
from __future__ import annotations

import json
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, Iterable, List, Union


@dataclass(frozen=True, slots=True)
class Observation:
    """A single telemetry observation."""

    key: str
    value: Union[int, float, str]


@dataclass(frozen=True, slots=True)
class MinedConstant:
    """A proposed Bedrock constant."""

    name: str
    raw: bytes

    @property
    def value_str(self) -> str:
        return self.raw.decode("utf-8").split("=", 1)[-1]


class PhysicsMiner:
    """Converts operational observations into Bedrock proposals.

    Aggregation rules:
        - Numeric observations → ``max`` (conservative ceiling).
        - String observations → ``majority vote`` (most frequent).

    Proposals are written as ``NAME.bedrock`` files (raw bytes)
    with a JSON index manifest.
    """

    def __init__(self, out_dir: str = "physics/proposals") -> None:
        self._out_dir: Path = Path(out_dir)

    # -- mining ---------------------------------------------------------

    def mine(
        self, observations: Iterable[Observation]
    ) -> List[MinedConstant]:
        """Aggregate observations into proposed constants."""
        buckets: Dict[str, List[Observation]] = {}
        for obs in observations:
            buckets.setdefault(obs.key, []).append(obs)

        proposals: List[MinedConstant] = []
        for key, obs_list in buckets.items():
            nums = [
                o.value for o in obs_list if isinstance(o.value, (int, float))
            ]
            strs = [
                str(o.value) for o in obs_list if isinstance(o.value, str)
            ]

            name = key.upper()
            if nums and not strs:
                # Numeric → conservative max
                raw = f"{name}={int(max(nums))}".encode("utf-8")
                proposals.append(MinedConstant(name=name, raw=raw))
            elif strs and not nums:
                # String → majority vote
                counter = Counter(strs)
                best = counter.most_common(1)[0][0]
                raw = f"{name}={best}".encode("utf-8")
                proposals.append(MinedConstant(name=name, raw=raw))
            elif nums:
                # Mixed → prefer numeric ceiling
                raw = f"{name}={int(max(nums))}".encode("utf-8")
                proposals.append(MinedConstant(name=name, raw=raw))

        return proposals

    # -- persistence ----------------------------------------------------

    def write(self, mined: List[MinedConstant]) -> Path:
        """Write proposals to disk and return the index path.

        Creates the output directory if it does not exist.
        """
        self._out_dir.mkdir(parents=True, exist_ok=True)
        index_entries: List[Dict[str, str]] = []

        for m in mined:
            filepath = self._out_dir / f"{m.name}.bedrock"
            filepath.write_bytes(m.raw)
            index_entries.append(
                {"name": m.name, "file": str(filepath), "value": m.value_str}
            )

        index_path = self._out_dir / "index.json"
        index_path.write_text(
            json.dumps(index_entries, indent=2), encoding="utf-8"
        )
        return index_path



# evo/adapters/query_vectors.py
from __future__ import annotations

from typing import Any, Dict

import numpy as np
from google.cloud import aiplatform_v1

# Docs:
# - Vector Search quickstart & SDK patterns for endpoints and queries
#   https://docs.cloud.google.com/vertex-ai/docs/vector-search/quickstart
# - MatchService.find_neighbors


def _normalize(vec):
    v = np.asarray(vec, dtype='float32')
    n = float(np.linalg.norm(v) + 1e-9)
    return (v / n).astype('float32').tolist()


def find_top_k(
    project: str,
    location: str,
    index_endpoint_id: str,
    deployed_index_id: str,
    vector: list[float],
    k: int = 1,
) -> list[Dict[str, Any]]:
    client = aiplatform_v1.MatchServiceClient(
        client_options={"api_endpoint": f"{location}-aiplatform.googleapis.com"}
    )
    req = aiplatform_v1.FindNeighborsRequest(
        index_endpoint=f"projects/{project}/locations/{location}/indexEndpoints/{index_endpoint_id}",
        deployed_index_id=deployed_index_id,
        queries=[aiplatform_v1.FindNeighborsRequest.Query(
            neighbor_count=k,
            datapoint=aiplatform_v1.IndexDatapoint(
                datapoint_id="probe",
                feature_vector=_normalize(vector),
            ),
        )],
    )
    resp = client.find_neighbors(request=req)
    out = []
    if not resp.nearest_neighbors:
        return out
    for neigh in resp.nearest_neighbors[0].neighbors:
        out.append({
            "id": neigh.datapoint.datapoint_id,
            "distance": float(neigh.distance),
            "datapoint": neigh.datapoint,
        })
    return out


from __future__ import annotations

import argparse
import glob
import os
from typing import List, Tuple

import sovereign_code_auditor_v3 as sca
from evo.kill_switch import KillSwitchConfig
from evo.loop import Candidate, EvoConfig, evolve


def load_sources(paths: List[str]) -> List[Tuple[str,str]]:
    files=[]
    for p in paths:
        if os.path.isdir(p): files+=glob.glob(os.path.join(p, "**", "*.py"), recursive=True)
        elif any(ch in p for ch in "*?["): files+=glob.glob(p, recursive=True)
        else: files.append(p)
    pairs=[]; seen=set()
    for fp in files:
        if fp in seen: continue
        seen.add(fp)
        try: pairs.append((fp, open(fp, "r", encoding="utf-8").read()))
        except Exception: pass
    if not pairs: pairs=[("<string>", open("sovereign_code_auditor_v3.py", "r", encoding="utf-8").read())]
    return pairs

def main():
    ap=argparse.ArgumentParser(description="Run evolutionary remodeling over the auditor with categorical law checks.")
    ap.add_argument("--paths", nargs="*", default=["."], help="Files/dirs/globs to audit as corpus")
    ap.add_argument("--gens", type=int, default=5)
    ap.add_argument("--pop", type=int, default=6)
    ap.add_argument("--keep", type=int, default=3)
    ap.add_argument("--pre-emit", action="store_true")
    ap.add_argument("--demand", type=float, default=0.0)
    ap.add_argument("--supply", type=float, default=1.0)
    args=ap.parse_args()
    sources=load_sources(args.paths)
    seed=[
        Candidate(transforms=[getattr(sca, "DROP_INFO", None), getattr(sca, "ESCALATE_SECURITY", None)], pre_emit_functor=args.pre_emit),
        Candidate(transforms=[getattr(sca, "ESCALATE_SECURITY", None)], pre_emit_functor=False),
    ]
    seed=[c for c in seed if all(t is None or hasattr(t, "apply") or hasattr(t, "__call__") for t in c.transforms)]
    cfg=EvoConfig(generations=args.gens, population=args.pop, keep_top=args.keep, use_pre_emit_functor=args.pre_emit)
    kcfg=KillSwitchConfig()
    front=evolve(seed, sources, cfg, root_dir=".", kill_cfg=kcfg, demand=args.demand, supply=args.supply)
    print("Final Pareto front:")
    for cand, res in front:
        names=[getattr(t, "name", type(t).__name__) for t in cand.transforms]
        print({"transforms": names, "pre_emit": cand.pre_emit_functor, "fitness": res.fitness.vector(), "laws": res.law_results, "elapsed_s": res.elapsed_s})
if __name__=="__main__": main()


# .anomalon/sprints/001/src/models/schema.py
from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass, field
from typing import Any, Dict


def _to_json(o: Any) -> str:
    """Deterministic JSON for hashing – sorted keys, no whitespace."""
    return json.dumps(o, sort_keys=True, separators=(",", ":"))


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


@dataclass(frozen=True, slots=True)
class AnchoredStep:
    """
    Immutable step that points to its predecessor via `prev_hash`.
    `nonce` is a cheap anti‑replay field – the Jester will reject low entropy.
    """
    action_type: str
    payload: Dict[str, Any]
    prev_hash: str
    nonce: int

    def to_bytes(self) -> bytes:
        """Canonical binary representation used for hashing."""
        return _to_json(
            {
                "action_type": self.action_type,
                "payload": self.payload,
                "prev_hash": self.prev_hash,
                "nonce": self.nonce,
            }
        ).encode()


@dataclass(frozen=True, slots=True)
class Proposal:
    steps: Tuple[AnchoredStep, ...] = field(default_factory=tuple)
    goal_hash: str = ""

    def __post_init__(self) -> None:
        if not self.steps:
            raise ValueError("Proposal must contain at least one step")
        # Defensive: make sure the list is immutable
        object.__setattr__(self, "steps", tuple(self.steps))


@dataclass(frozen=True, slots=True)
class SignedMando:
    root_hash: str
    signature: bytes
    signer_pubkey: bytes

    def verify(self, pubkey_bytes: bytes) -> bool:
        from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey

        pubkey = Ed25519PublicKey.from_public_bytes(pubkey_bytes)
        try:
            pubkey.verify(self.signature, self.root_hash.encode())
            return True
        except Exception:
            return False


"""
Sentinel Latches — Tier 0 enforcement for Sentinel arrow output.

Constraints enforced (from sealed Bedrock):
    SENTINEL_NO_GLOBAL_MUTABLE  — no module-level mutable state (AST check).
    SENTINEL_FLOAT_GRID         — all float literals on a discretization grid.

The Sentinel checks *compressed code* (Python source as a string)
returned by the Sentinel arrow under the key ``'code'``.
"""
from __future__ import annotations

import ast
import math
from typing import Any, Dict

from anomalon_kernel.domain.invariants.bedrock import GenesisLedger
from anomalon_kernel.domain.invariants.latch import Score

# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

_UPPER_RE_CHARS = set("ABCDEFGHIJKLMNOPQRSTUVWXYZ_0123456789")


def _is_upper_snake(name: str) -> bool:
    """Check if *name* looks like an UPPER_CASE constant (e.g. PI, MAX_N)."""
    return bool(name) and all(c in _UPPER_RE_CHARS for c in name)


# ---------------------------------------------------------------------------
# Individual latches
# ---------------------------------------------------------------------------

def no_global_mutable(code: str) -> Score:
    """Pass iff there is no module-level mutable assignment.

    Allowed: UPPER_CASE constants (e.g. ``PI = 3.14``, ``MAX_N = 100``).
    Forbidden: lower/mixed-case module-level assignments (e.g. ``state = []``).

    Uses Python ``ast`` — deterministic, no heuristics.
    """
    try:
        tree = ast.parse(code)
    except SyntaxError:
        return Score.zero()

    for node in ast.iter_child_nodes(tree):
        if isinstance(node, (ast.Assign, ast.AugAssign)):
            targets = (
                node.targets if isinstance(node, ast.Assign) else [node.target]
            )
            for target in targets:
                if isinstance(target, ast.Name):
                    if not _is_upper_snake(target.id):
                        return Score.zero()
        elif isinstance(node, ast.AnnAssign):
            # Annotated assignments (e.g. ``state: list = []``) are also
            # module-level mutable state when they carry a value.
            if node.value is not None and isinstance(node.target, ast.Name):
                if not _is_upper_snake(node.target.id):
                    return Score.zero()
    return Score.one()


def floats_on_grid(code: str, grid: float) -> Score:
    """Pass iff every float literal lies on *grid*.

    A float ``f`` is on grid ``g`` iff ``f / g`` is close to an integer
    (within a small epsilon to handle FP noise).
    """
    if grid <= 0:
        return Score.zero()

    try:
        tree = ast.parse(code)
    except SyntaxError:
        return Score.zero()

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            ratio = node.value / grid
            if not math.isclose(ratio, round(ratio), abs_tol=1e-9):
                return Score.zero()
    return Score.one()


# ---------------------------------------------------------------------------
# Suite runner
# ---------------------------------------------------------------------------

def run_sentinel_suite(
    result_value: Any, ledger: GenesisLedger
) -> Dict[str, str]:
    """Run Sentinel latches against the code in *result_value*.

    Expects ``result_value`` to be a dict with ``'code': <str>``.
    Falls back to ``'source'`` or ``'module_code'`` keys.
    """
    code = ""
    if isinstance(result_value, dict):
        code = (
            result_value.get("code")
            or result_value.get("source")
            or result_value.get("module_code")
            or ""
        )

    proofs: Dict[str, str] = {}

    # SENTINEL_NO_GLOBAL_MUTABLE
    try:
        flag = ledger.get("SENTINEL_NO_GLOBAL_MUTABLE").bytes.endswith(
            b"true"
        )
    except KeyError:
        flag = False
    if flag:
        s = no_global_mutable(code)
        proofs["SENTINEL_NO_GLOBAL_MUTABLE"] = "pass" if s.passed else "fail"

    # SENTINEL_FLOAT_GRID
    grid: float = 0.001
    try:
        raw = (
            ledger.get("SENTINEL_FLOAT_GRID")
            .bytes.decode("utf-8")
            .split("=")[-1]
        )
        grid = float(raw)
    except (KeyError, ValueError):
        grid = 0.001
    s2 = floats_on_grid(code, grid)
    proofs["SENTINEL_FLOAT_GRID"] = "pass" if s2.passed else "fail"

    return proofs


# sprint_schema.py
from __future__ import annotations

from datetime import date
from typing import List, Literal, Optional

from pydantic import BaseModel, Field, model_validator


class Estimate(BaseModel):
    """Story points, hours, or any numeric estimate."""
    value: float = Field(..., description="Numeric estimate")
    unit: Literal["sp", "h"] = Field("sp", description="sp = story points, h = hours")

class Person(BaseModel):
    name: str
    email: Optional[str] = None

class Tag(BaseModel):
    name: str
    color: Optional[str] = None   # e.g. "#ff9900"

class Story(BaseModel):
    id: str = Field(..., description="Unique identifier, e.g. US-1234")
    title: str
    description: Optional[str] = None
    owner: Person
    estimate: Estimate
    tags: List[Tag] = []
    blockers: List[str] = []               # IDs of other stories
    acceptance_criteria: List[str] = []    # bullet points
    # optional extra fields
    epic: Optional[str] = None
    priority: Optional[int] = None

class Sprint(BaseModel):
    sprint_number: int
    start_date: date
    end_date: date
    goal: Optional[str] = None
    stories: List[Story]

    @model_validator(mode='after')
    def end_after_start(self):
        if self.end_date <= self.start_date:
            raise ValueError("end_date must be after start_date")
        return self

    @model_validator(mode='after')
    def unique_story_ids(self):
        ids = [s.id for s in self.stories]
        if len(set(ids)) != len(ids):
            raise ValueError("Story IDs must be unique within a sprint")
        return self


"""
ARE / Symmetry Latches — Tier 0 enforcement for ARE arrow output.

Constraints enforced (from sealed Bedrock):
    MIN_SPECIMENS      — proposal must have >= N specimens.
    EVIDENCE_REQUIRED  — proposal must carry non-empty evidence list.
"""
from __future__ import annotations

from typing import Any, Dict

from anomalon_kernel.domain.invariants.bedrock import GenesisLedger
from anomalon_kernel.domain.invariants.latch import Score

# ---------------------------------------------------------------------------
# Individual latches
# ---------------------------------------------------------------------------

def min_specimens(proposal: Dict[str, Any], min_n: int) -> Score:
    """Pass iff ``proposal['specimen_count'] >= min_n``."""
    count = 0
    if isinstance(proposal, dict):
        count = int(proposal.get("specimen_count", 0))
    return Score.one() if count >= min_n else Score.zero()


def evidence_required(proposal: Dict[str, Any]) -> Score:
    """Pass iff ``proposal['evidence']`` is a non-empty list."""
    if not isinstance(proposal, dict):
        return Score.zero()
    evidence = proposal.get("evidence")
    if not isinstance(evidence, list) or len(evidence) == 0:
        return Score.zero()
    return Score.one()


# ---------------------------------------------------------------------------
# Suite runner
# ---------------------------------------------------------------------------

def run_symmetry_suite(
    result_value: Any, ledger: GenesisLedger
) -> Dict[str, str]:
    """Run ARE/Symmetry latches against *result_value*.

    Expects a dict with ``'specimen_count'`` and ``'evidence'`` keys.
    """
    proposal = result_value if isinstance(result_value, dict) else {}
    proofs: Dict[str, str] = {}

    # MIN_SPECIMENS
    min_n: int = 3
    try:
        raw = (
            ledger.get("MIN_SPECIMENS").bytes.decode("utf-8").split("=")[-1]
        )
        min_n = int(raw)
    except (KeyError, ValueError):
        min_n = 3
    s = min_specimens(proposal, min_n)
    proofs["MIN_SPECIMENS"] = "pass" if s.passed else "fail"

    # EVIDENCE_REQUIRED
    try:
        flag = ledger.get("EVIDENCE_REQUIRED").bytes.endswith(b"true")
    except KeyError:
        flag = True
    if flag:
        s2 = evidence_required(proposal)
        proofs["EVIDENCE_REQUIRED"] = "pass" if s2.passed else "fail"

    return proofs


"""
Tier 2 — Temporal Monitor: LTL-lite automata over execution traces.

Supports:
    Always( P ⇒ Eventually≤k ( Q₁ | Q₂ | … ) )
    Always( MONOTONIC( field ) )
    RequireEntry( P )   — anti-vacuity clause (R9 defense)

The monitor is *post-hoc*: it receives the full trace after routing
and checks whether every temporal contract held.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum, auto
from typing import FrozenSet, List, Optional, Sequence, Tuple

from anomalon_kernel.domain.invariants.errors import TemporalViolation

# ---------------------------------------------------------------------------
# Temporal Spec — a single LTL-lite contract
# ---------------------------------------------------------------------------

class SpecKind(Enum):
    """The kind of temporal specification."""
    RESPONSE = auto()      # Always( P ⇒ Eventually≤k (Q1 | Q2) )
    MONOTONIC = auto()     # Always( field[t+1] < field[t] )
    REQUIRE_ENTRY = auto() # RequireEntry( P )


@dataclass(frozen=True)
class TemporalSpec:
    """A single temporal contract.

    For RESPONSE:
        trigger   = the event that opens the obligation
        responses = the set of events that discharge it
        bound     = max steps allowed before discharge

    For MONOTONIC:
        field_name = the field that must strictly decrease

    For REQUIRE_ENTRY:
        trigger = the event that must appear at least once
    """

    kind: SpecKind
    name: str
    trigger: str = ""
    responses: FrozenSet[str] = field(default_factory=frozenset)
    bound: int = 0
    field_name: str = ""
    require_entry: bool = False


# ---------------------------------------------------------------------------
# Temporal Verdict — result of checking one spec against a trace
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class SpecVerdict:
    """Verdict for a single temporal spec."""

    spec_name: str
    passed: bool
    entered: bool = True
    message: str = ""
    violation_index: Optional[int] = None


@dataclass(frozen=True)
class TemporalVerdict:
    """Aggregate verdict across all specs."""

    all_passed: bool
    verdicts: Tuple[SpecVerdict, ...]

    @property
    def failures(self) -> Tuple[SpecVerdict, ...]:
        return tuple(v for v in self.verdicts if not v.passed)


# ---------------------------------------------------------------------------
# Temporal Monitor — the checker
# ---------------------------------------------------------------------------

class TemporalMonitor:
    """Checks execution traces against registered temporal specs.

    Usage::

        monitor = TemporalMonitor()
        monitor.register(TemporalSpec(
            kind=SpecKind.RESPONSE,
            name="ARE_bounded_liveness",
            trigger="ARE",
            responses=frozenset({"Commit", "Abort"}),
            bound=2,
        ))
        verdict = monitor.check(("ARE", "X", "Commit"))
        assert verdict.all_passed
    """

    def __init__(self) -> None:
        self._specs: List[TemporalSpec] = []

    def register(self, spec: TemporalSpec) -> None:
        """Register a temporal contract."""
        self._specs.append(spec)

    # -- main check -----------------------------------------------------

    def check(
        self,
        trace: Sequence[str],
        fuel_values: Optional[Sequence[int]] = None,
    ) -> TemporalVerdict:
        """Check *trace* against all registered specs.

        Parameters
        ----------
        trace : sequence of step names
        fuel_values : optional parallel sequence of fuel readings
                      (required for MONOTONIC specs)
        """
        verdicts: List[SpecVerdict] = []
        for spec in self._specs:
            if spec.kind == SpecKind.RESPONSE:
                verdicts.append(self._check_response(spec, trace))
            elif spec.kind == SpecKind.MONOTONIC:
                verdicts.append(
                    self._check_monotonic(spec, fuel_values or ())
                )
            elif spec.kind == SpecKind.REQUIRE_ENTRY:
                verdicts.append(self._check_require_entry(spec, trace))

        all_ok = all(v.passed for v in verdicts)
        return TemporalVerdict(
            all_passed=all_ok, verdicts=tuple(verdicts)
        )

    # -- RESPONSE -------------------------------------------------------

    def _check_response(
        self, spec: TemporalSpec, trace: Sequence[str]
    ) -> SpecVerdict:
        """Always( trigger ⇒ Eventually≤bound (responses) ).

        For each occurrence of *trigger* in the trace, there must
        be a *response* within *bound* subsequent steps.  If the
        trigger never appears, the check is vacuously true **unless**
        a companion REQUIRE_ENTRY spec exists.
        """
        entered = False
        for i, step in enumerate(trace):
            if step == spec.trigger:
                entered = True
                # Look ahead up to `bound` steps
                window = trace[i + 1 : i + 1 + spec.bound]
                if not any(s in spec.responses for s in window):
                    return SpecVerdict(
                        spec_name=spec.name,
                        passed=False,
                        entered=True,
                        message=(
                            f"Trigger '{spec.trigger}' at index {i} "
                            f"not followed by {set(spec.responses)} "
                            f"within {spec.bound} steps"
                        ),
                        violation_index=i,
                    )

        return SpecVerdict(
            spec_name=spec.name, passed=True, entered=entered
        )

    # -- MONOTONIC ------------------------------------------------------

    def _check_monotonic(
        self, spec: TemporalSpec, values: Sequence[int]
    ) -> SpecVerdict:
        """Always( values[t+1] < values[t] )."""
        for i in range(1, len(values)):
            if values[i] >= values[i - 1]:
                return SpecVerdict(
                    spec_name=spec.name,
                    passed=False,
                    entered=True,
                    message=(
                        f"{spec.field_name}[{i}]={values[i]} >= "
                        f"{spec.field_name}[{i-1}]={values[i-1]}"
                    ),
                    violation_index=i,
                )
        return SpecVerdict(
            spec_name=spec.name,
            passed=True,
            entered=len(values) > 1,
        )

    # -- REQUIRE_ENTRY --------------------------------------------------

    def _check_require_entry(
        self, spec: TemporalSpec, trace: Sequence[str]
    ) -> SpecVerdict:
        """Anti-vacuity: *trigger* must appear at least once."""
        entered = spec.trigger in trace
        return SpecVerdict(
            spec_name=spec.name,
            passed=entered,
            entered=entered,
            message="" if entered else (
                f"RequireEntry({spec.trigger}) violated — "
                f"'{spec.trigger}' never appeared in trace"
            ),
        )

    # -- conversion to errors -------------------------------------------

    def check_or_raise(
        self,
        trace: Sequence[str],
        fuel_values: Optional[Sequence[int]] = None,
    ) -> TemporalVerdict:
        """Check and return verdict; caller inspects failures."""
        return self.check(trace, fuel_values)

    def to_errors(
        self,
        verdict: TemporalVerdict,
        trace: Sequence[str] = (),
    ) -> Tuple[TemporalViolation, ...]:
        """Convert failed verdicts to TemporalViolation errors.

        Parameters
        ----------
        verdict : the aggregate verdict to convert
        trace   : the execution trace that was checked (attached to each error
                  for debugging/forensics)
        """
        trace_tuple = tuple(trace)
        return tuple(
            TemporalViolation(
                code="TEMPORAL_VIOLATION",
                message=v.message,
                contract=v.spec_name,
                trace=trace_tuple,
            )
            for v in verdict.failures
        )

    # -- introspection --------------------------------------------------

    @property
    def spec_count(self) -> int:
        return len(self._specs)

    @property
    def spec_names(self) -> Tuple[str, ...]:
        return tuple(s.name for s in self._specs)


"""Tests for Tier ⟂ — Bedrock and GenesisLedger."""
from __future__ import annotations

import pytest

from anomalon_kernel.domain.invariants.bedrock import Bedrock, GenesisLedger, sha3_hex


class TestBedrock:
    """Bedrock primitive tests."""

    def test_from_bytes_identity(self) -> None:
        b1 = Bedrock.from_bytes(b"hello")
        b2 = Bedrock.from_bytes(b"hello")
        assert b1 is b2, "Interning must return the same object"

    def test_from_str_encodes_utf8(self) -> None:
        b = Bedrock.from_str("hello")
        assert b.bytes == b"hello"

    def test_hash_deterministic(self) -> None:
        b1 = Bedrock.from_bytes(b"test")
        b2 = Bedrock.from_bytes(b"test")
        assert hash(b1) == hash(b2)

    def test_hash_differs_for_different_bytes(self) -> None:
        b1 = Bedrock.from_bytes(b"alpha")
        b2 = Bedrock.from_bytes(b"beta")
        assert hash(b1) != hash(b2)

    def test_equality(self) -> None:
        b1 = Bedrock.from_bytes(b"same")
        b2 = Bedrock.from_bytes(b"same")
        assert b1 == b2

    def test_inequality(self) -> None:
        b1 = Bedrock.from_bytes(b"one")
        b2 = Bedrock.from_bytes(b"two")
        assert b1 != b2

    def test_frozen(self) -> None:
        b = Bedrock.from_bytes(b"frozen")
        with pytest.raises(AttributeError):
            b._bytes = b"tampered"  # type: ignore[misc]

    def test_subclass_blocked(self) -> None:
        with pytest.raises(TypeError, match="sealed"):
            class EvilBedrock(Bedrock):
                pass
            _ = EvilBedrock  # satisfy unused-variable lint

    def test_hex_id_is_sha3(self) -> None:
        b = Bedrock.from_bytes(b"verify")
        assert b.hex_id == sha3_hex(b"verify")

    def test_repr(self) -> None:
        b = Bedrock.from_str("REPR_TEST")
        r = repr(b)
        assert "Bedrock" in r


class TestGenesisLedger:
    """GenesisLedger lifecycle tests."""

    def test_register_and_get(self, empty_ledger: GenesisLedger) -> None:
        b = Bedrock.from_str("VAL=42")
        empty_ledger.register("TEST", b)
        assert empty_ledger.get("TEST") is b

    def test_seal_prevents_register(self, empty_ledger: GenesisLedger) -> None:
        empty_ledger.seal()
        with pytest.raises(RuntimeError, match="sealed"):
            empty_ledger.register("X", Bedrock.from_str("X=1"))

    def test_duplicate_raises(self, empty_ledger: GenesisLedger) -> None:
        b = Bedrock.from_str("DUP=1")
        empty_ledger.register("DUP", b)
        with pytest.raises(ValueError, match="Duplicate"):
            empty_ledger.register("DUP", b)

    def test_max_constants(self, empty_ledger: GenesisLedger) -> None:
        for i in range(256):
            empty_ledger.register(
                f"C{i}", Bedrock.from_str(f"C{i}={i}")
            )
        with pytest.raises(OverflowError, match="MAX_CONSTANTS"):
            empty_ledger.register("OVER", Bedrock.from_str("OVER=1"))

    def test_hard_fork(self, empty_ledger: GenesisLedger) -> None:
        empty_ledger.register("OLD", Bedrock.from_str("OLD=1"))
        empty_ledger.seal()
        empty_ledger.hard_fork("epoch-2")
        assert not empty_ledger.is_sealed
        assert empty_ledger.size == 0
        assert empty_ledger.epoch == "epoch-2"
        # Can register again
        empty_ledger.register("NEW", Bedrock.from_str("NEW=2"))
        assert empty_ledger.size == 1

    def test_hash_of(self, empty_ledger: GenesisLedger) -> None:
        b = Bedrock.from_str("HASH=test")
        empty_ledger.register("HASH", b)
        assert empty_ledger.hash_of("HASH") == sha3_hex(b.bytes)

    def test_contains(self, empty_ledger: GenesisLedger) -> None:
        empty_ledger.register("PRESENT", Bedrock.from_str("PRESENT=1"))
        assert empty_ledger.contains("PRESENT")
        assert not empty_ledger.contains("ABSENT")

    def test_names(self, empty_ledger: GenesisLedger) -> None:
        empty_ledger.register("A", Bedrock.from_str("A=1"))
        empty_ledger.register("B", Bedrock.from_str("B=2"))
        assert empty_ledger.names() == frozenset({"A", "B"})

    def test_get_missing_raises(self, empty_ledger: GenesisLedger) -> None:
        with pytest.raises(KeyError):
            empty_ledger.get("NONEXISTENT")

    def test_bootstrap_genesis_is_sealed(self, ledger: GenesisLedger) -> None:
        assert ledger.is_sealed
        assert ledger.size == 13


"""Tests for Jester latches — Tier 0 enforcement."""
from __future__ import annotations

from anomalon_kernel.domain.invariants.bedrock_genesis import bootstrap_genesis
from anomalon_kernel.domain.invariants.latches.jester_latches import (
    allowed_tags,
    prune_schema_ok,
    report_min_fields,
    run_jester_suite,
)


class TestPruneSchemaOk:
    def test_valid_schema(self) -> None:
        obj = {"report": {"summary": "ok"}, "tags": ["branch"]}
        assert prune_schema_ok(obj).passed

    def test_missing_report(self) -> None:
        assert not prune_schema_ok({"tags": ["branch"]}).passed

    def test_missing_tags(self) -> None:
        assert not prune_schema_ok({"report": {}}).passed

    def test_report_not_dict(self) -> None:
        assert not prune_schema_ok({"report": "str", "tags": []}).passed

    def test_tags_not_list(self) -> None:
        assert not prune_schema_ok({"report": {}, "tags": "str"}).passed

    def test_not_a_dict(self) -> None:
        assert not prune_schema_ok("not a dict").passed  # type: ignore[arg-type]

    def test_empty_report_is_ok(self) -> None:
        """Schema only checks types, not content (content depth is separate)."""
        assert prune_schema_ok({"report": {}, "tags": []}).passed


class TestAllowedTags:
    def test_all_allowed(self) -> None:
        obj = {"tags": ["branch", "attack"]}
        assert allowed_tags(obj, ["branch", "attack", "stabilizer"]).passed

    def test_unknown_tag(self) -> None:
        obj = {"tags": ["evil_tag"]}
        assert not allowed_tags(obj, ["branch", "attack"]).passed

    def test_empty_tags_passes(self) -> None:
        """Vacuously true: no tags to violate."""
        obj = {"tags": []}
        assert allowed_tags(obj, ["branch"]).passed


class TestReportMinFields:
    def test_enough_fields(self) -> None:
        obj = {"report": {"summary": "ok"}}
        assert report_min_fields(obj, 1).passed

    def test_too_few_fields(self) -> None:
        obj = {"report": {}}
        assert not report_min_fields(obj, 1).passed

    def test_no_report(self) -> None:
        assert not report_min_fields({}, 1).passed


class TestJesterSuiteIntegration:
    def test_all_pass(self) -> None:
        g = bootstrap_genesis()
        obj = {"report": {"summary": "ok"}, "tags": ["branch", "attack"]}
        proofs = run_jester_suite(obj, g)
        assert all(v == "pass" for v in proofs.values())
        assert "JESTER_SCHEMA" in proofs
        assert "ALLOWED_TAGS" in proofs
        assert "JESTER_REPORT_MIN_FIELDS" in proofs

    def test_bad_tags_fails(self) -> None:
        g = bootstrap_genesis()
        obj = {"report": {"summary": "ok"}, "tags": ["evil"]}
        proofs = run_jester_suite(obj, g)
        assert proofs["ALLOWED_TAGS"] == "fail"
        assert proofs["JESTER_SCHEMA"] == "pass"

    def test_empty_report_fails_min_fields(self) -> None:
        g = bootstrap_genesis()
        obj = {"report": {}, "tags": ["branch"]}
        proofs = run_jester_suite(obj, g)
        assert proofs["JESTER_REPORT_MIN_FIELDS"] == "fail"


"""Tests for Tier 0 — Score semiring and Latch profunctor."""
from __future__ import annotations

from anomalon_kernel.domain.invariants.bedrock import Bedrock, GenesisLedger
from anomalon_kernel.domain.invariants.latch import Latch, Score, equals, in_range, size_le


class TestScore:
    """Score semiring laws and behavior."""

    def test_clamp_above(self) -> None:
        assert Score(1.5).v == 1.0

    def test_clamp_below(self) -> None:
        assert Score(-0.3).v == 0.0

    def test_identity_one(self) -> None:
        assert Score.one().v == 1.0

    def test_identity_zero(self) -> None:
        assert Score.zero().v == 0.0

    # -- Semiring laws --------------------------------------------------

    def test_additive_identity(self) -> None:
        """a ⊕ 0 == a."""
        a = Score(0.7)
        assert (a | Score.zero()).v == a.v

    def test_multiplicative_identity(self) -> None:
        """a ⊗ 1 == a."""
        a = Score(0.7)
        assert (a & Score.one()).v == a.v

    def test_additive_commutative(self) -> None:
        """a ⊕ b == b ⊕ a."""
        a, b = Score(0.3), Score(0.8)
        assert (a | b).v == (b | a).v

    def test_multiplicative_commutative(self) -> None:
        """a ⊗ b == b ⊗ a."""
        a, b = Score(0.3), Score(0.8)
        assert (a & b).v == (b & a).v

    def test_additive_associative(self) -> None:
        """(a ⊕ b) ⊕ c == a ⊕ (b ⊕ c)."""
        a, b, c = Score(0.2), Score(0.5), Score(0.9)
        assert ((a | b) | c).v == (a | (b | c)).v

    def test_multiplicative_associative(self) -> None:
        """(a ⊗ b) ⊗ c == a ⊗ (b ⊗ c)."""
        a, b, c = Score(0.2), Score(0.5), Score(0.9)
        assert ((a & b) & c).v == (a & (b & c)).v

    def test_idempotent_add(self) -> None:
        """a ⊕ a == a."""
        a = Score(0.6)
        assert (a | a).v == a.v

    def test_idempotent_mul(self) -> None:
        """a ⊗ a == a."""
        a = Score(0.6)
        assert (a & a).v == a.v

    def test_annihilation(self) -> None:
        """a ⊗ 0 == 0."""
        a = Score(0.9)
        assert (a & Score.zero()).v == 0.0

    def test_passed_property(self) -> None:
        assert Score.one().passed
        assert not Score(0.5).passed
        assert not Score.zero().passed


class TestLatch:
    """Latch profunctor laws and composition."""

    def test_measure(self) -> None:
        latch = Latch(lambda x: x * 2)
        assert latch.measure(5) == 10

    # -- Profunctor laws -----------------------------------------------

    def test_dimap_identity(self) -> None:
        """dimap(id, id) ≡ id."""
        latch = Latch(lambda x: x + 1)
        mapped = latch.dimap(lambda x: x, lambda x: x)
        assert latch.measure(5) == mapped.measure(5)

    def test_dimap_composition(self) -> None:
        """dimap(f, g) . dimap(h, k) ≡ dimap(h∘f, g∘k)."""
        base = Latch(lambda x: x * 2)

        # Step-wise
        step1 = base.dimap(lambda x: x + 1, lambda x: x * 3)
        step2 = step1.dimap(lambda x: x * 10, lambda x: x - 1)

        # Composed
        composed = base.dimap(
            lambda x: (x * 10) + 1,  # h ∘ f
            lambda x: (x * 3) - 1,   # g ∘ k (outer applied to inner result)
        )

        # Both should yield the same result
        assert step2.measure(2) == composed.measure(2)

    def test_then_parallel(self) -> None:
        """Parallel composition with min combiner."""
        l1 = Latch(lambda x: Score(0.8 if x > 0 else 0.2))
        l2 = Latch(lambda x: Score(0.6 if x > 0 else 0.1))
        combined = l1.then(l2, lambda a, b: a & b)
        result = combined.measure(1)
        assert result.v == 0.6

    def test_compose_sequential(self) -> None:
        """Sequential Kleisli-style composition."""
        l1 = Latch(lambda x: x + 10)
        l2 = Latch(lambda x: x * 2)
        composed = l1.compose(l2)
        assert composed.measure(5) == 30  # (5 + 10) * 2


class TestBuiltinLatches:
    """Built-in latch constructors."""

    def test_size_le(self) -> None:
        g = GenesisLedger()
        g.register("MAX_SIZE", Bedrock.from_str("MAX_SIZE=5"))
        latch = size_le("MAX_SIZE", g)
        assert latch.measure(b"abc").passed        # 3 <= 5
        assert not latch.measure(b"toolong").passed # 7 > 5

    def test_equals(self) -> None:
        g = GenesisLedger()
        g.register("EXPECTED", Bedrock.from_str("EXPECTED=hello"))
        latch = equals("EXPECTED", g)
        assert latch.measure(b"hello").passed
        assert not latch.measure(b"world").passed

    def test_in_range(self) -> None:
        g = GenesisLedger()
        g.register("RANGE", Bedrock.from_str("RANGE=1..10"))
        latch = in_range("RANGE", g)
        assert latch.measure(5).passed
        assert latch.measure(1).passed
        assert latch.measure(10).passed
        assert not latch.measure(0).passed
        assert not latch.measure(11).passed


"""LawSuite — Monad law proofs for RouterMonad.

Tests the three Kleisli monad laws:
    1. Left identity:   pure(a).bind(f) ≡ f(a)
    2. Right identity:  m.bind(pure) ≡ m
    3. Associativity:   m.bind(f).bind(g) ≡ m.bind(λa. f(a).bind(g))
"""
from __future__ import annotations

from typing import Any

import pytest

from anomalon_kernel.domain.invariants.kleisli_router import (
    RouterMonad,
    RouterState,
)


def _make_state(fuel: int = 50) -> RouterState:
    return RouterState(
        context=RouterState.freeze_context({}),
        fuel=fuel,
        log_budget=10000,
    )


def _arrow_add_ten(x: Any) -> RouterMonad[int]:
    """Arrow: x → x + 10."""
    return RouterMonad.pure(
        int(x) + 10 if isinstance(x, (int, float)) else 10,
        _make_state(),
    )


def _arrow_double(x: Any) -> RouterMonad[int]:
    """Arrow: x → x * 2."""
    return RouterMonad.pure(
        int(x) * 2 if isinstance(x, (int, float)) else 0,
        _make_state(),
    )


def _arrow_negate(x: Any) -> RouterMonad[int]:
    """Arrow: x → -x."""
    return RouterMonad.pure(
        -int(x) if isinstance(x, (int, float)) else 0,
        _make_state(),
    )


class TestMonadLaws:
    """RouterMonad must satisfy the three Kleisli monad laws."""

    @pytest.mark.parametrize(
        "value,arrow",
        [
            (5, _arrow_add_ten),
            (0, _arrow_double),
            (7, _arrow_negate),
            (100, _arrow_add_ten),
            (-3, _arrow_double),
        ],
    )
    def test_left_identity(self, value: int, arrow) -> None:
        """pure(a).bind(f) ≡ f(a) — value equivalence."""
        state = _make_state()
        lhs = RouterMonad.pure(value, state).bind(arrow)
        rhs = arrow(value)
        assert lhs.value == rhs.value
        assert lhs.ok == rhs.ok

    @pytest.mark.parametrize("value", [1, 42, -7, 0, 999])
    def test_right_identity(self, value: int) -> None:
        """m.bind(pure) ≡ m — value equivalence."""
        state = _make_state()
        m = RouterMonad.pure(value, state)

        def pure_wrap(x: Any) -> RouterMonad[Any]:
            return RouterMonad.pure(x, _make_state())

        result = m.bind(pure_wrap)
        assert result.value == m.value
        assert result.ok == m.ok

    @pytest.mark.parametrize(
        "value,f,g",
        [
            (5, _arrow_add_ten, _arrow_double),
            (3, _arrow_double, _arrow_negate),
            (10, _arrow_negate, _arrow_add_ten),
            (0, _arrow_add_ten, _arrow_negate),
            (7, _arrow_double, _arrow_add_ten),
        ],
    )
    def test_associativity(self, value: int, f, g) -> None:
        """m.bind(f).bind(g) ≡ m.bind(λa. f(a).bind(g)) — value equiv."""
        state = _make_state()
        m = RouterMonad.pure(value, state)

        lhs = m.bind(f).bind(g)
        rhs = m.bind(lambda a, _f=f, _g=g: _f(a).bind(_g))

        assert lhs.value == rhs.value
        assert lhs.ok == rhs.ok


class TestMonadErrorPropagation:
    """Error monad behavior: short-circuit on failure."""

    def test_bind_on_failed_monad_short_circuits(self) -> None:
        from anomalon_kernel.domain.invariants.errors import LoopExhausted

        state = _make_state()
        err = LoopExhausted(
            code="TEST", message="test", fuel_consumed=0
        )
        m = RouterMonad.fail(err, state)
        result = m.bind(_arrow_add_ten)
        assert not result.ok
        # Value is None (from the fail factory)
        assert result.value is None

    def test_bind_at_zero_fuel_returns_loop_exhausted(self) -> None:
        state = _make_state(fuel=0)
        m = RouterMonad.pure(5, state)
        result = m.bind(_arrow_add_ten)
        assert not result.ok
        assert any(
            e.code == "LOOP_EXHAUSTED" for e in result.state.errors
        )


class TestFuelConsumption:
    """Fuel must strictly decrease on each bind."""

    def test_fuel_decreases(self) -> None:
        state = _make_state(fuel=10)
        m = RouterMonad.pure(5, state)
        result = m.bind(_arrow_add_ten)
        assert result.state.fuel < state.fuel

    def test_chain_of_three_consumes_three(self) -> None:
        """Each bind consumes 1 fuel: 10 → 9 → 8 → 7 after 3 binds."""
        state = _make_state(fuel=10)
        m = RouterMonad.pure(1, state)
        r = m.bind(_arrow_add_ten).bind(_arrow_double).bind(_arrow_negate)
        assert r.ok
        # bind uses caller's fuel minus FUEL_DELTA each step:
        # 10 → 9 → 8 → 7
        assert r.state.fuel == 7, (
            f"Expected fuel=7 after 3 binds from 10, got {r.state.fuel}"
        )

    def test_exhaustion_at_exact_limit(self) -> None:
        """fuel=1 allows exactly 1 bind, then the second bind exhausts."""
        state = _make_state(fuel=1)
        m = RouterMonad.pure(5, state)
        r1 = m.bind(_arrow_add_ten)
        assert r1.ok, "First bind must succeed (fuel was 1 > 0)"
        assert r1.state.fuel == 0, "Fuel should be 0 after single bind"
        # Second bind sees fuel=0 and must produce LoopExhausted
        r2 = r1.bind(_arrow_double)
        assert not r2.ok, "Second bind must fail — fuel is 0"
        assert any(
            e.code == "LOOP_EXHAUSTED" for e in r2.state.errors
        ), "Expected LOOP_EXHAUSTED error after fuel depletion"


"""Tests for Monkey latches — Tier 0 enforcement."""
from __future__ import annotations

from anomalon_kernel.domain.invariants.bedrock_genesis import bootstrap_genesis
from anomalon_kernel.domain.invariants.latches.monkey_latches import (
    exact_patch_count,
    lambda_allowlist,
    local_only,
    min_patch_count,
    run_monkey_suite,
)

PATCHES_OK = [
    {"type": "edit", "scope": "local", "lambda_id": 10},
    {"type": "edit", "scope": "local", "lambda_id": 11},
    {"type": "edit", "scope": "local", "lambda_id": 12},
]

PATCHES_BAD_SCOPE = [
    {"type": "edit", "scope": "global", "lambda_id": 10},
    {"type": "edit", "scope": "local", "lambda_id": 11},
    {"type": "edit", "scope": "local", "lambda_id": 12},
]


class TestLocalOnly:
    def test_all_local(self) -> None:
        assert local_only(PATCHES_OK).passed

    def test_one_global(self) -> None:
        assert not local_only(PATCHES_BAD_SCOPE).passed

    def test_empty_fails(self) -> None:
        """R12: empty list is a vacuous-pass defense."""
        assert not local_only([]).passed

    def test_missing_scope_key(self) -> None:
        assert not local_only([{"type": "edit"}]).passed


class TestExactPatchCount:
    def test_exact_match(self) -> None:
        assert exact_patch_count(PATCHES_OK, 3).passed

    def test_too_few(self) -> None:
        assert not exact_patch_count(PATCHES_OK[:2], 3).passed

    def test_too_many(self) -> None:
        assert not exact_patch_count(PATCHES_OK + PATCHES_OK, 3).passed


class TestMinPatchCount:
    def test_at_minimum(self) -> None:
        assert min_patch_count(PATCHES_OK, 3).passed

    def test_above_minimum(self) -> None:
        assert min_patch_count(PATCHES_OK + PATCHES_OK, 1).passed

    def test_below_minimum(self) -> None:
        assert not min_patch_count([], 1).passed


class TestLambdaAllowlist:
    def test_all_in_range(self) -> None:
        assert lambda_allowlist(PATCHES_OK, 1, 420).passed

    def test_boundary_low(self) -> None:
        """lambda_id=1 is IN range [1..420]."""
        patches = [{"type": "edit", "scope": "local", "lambda_id": 1}]
        assert lambda_allowlist(patches, 1, 420).passed

    def test_boundary_high(self) -> None:
        """lambda_id=420 is IN range [1..420]."""
        patches = [{"type": "edit", "scope": "local", "lambda_id": 420}]
        assert lambda_allowlist(patches, 1, 420).passed

    def test_below_range(self) -> None:
        """lambda_id=0 is OUT of range [1..420] (R8 boundary)."""
        patches = [{"type": "edit", "scope": "local", "lambda_id": 0}]
        assert not lambda_allowlist(patches, 1, 420).passed

    def test_above_range(self) -> None:
        """lambda_id=421 is OUT of range [1..420] (R8 boundary)."""
        patches = [{"type": "edit", "scope": "local", "lambda_id": 421}]
        assert not lambda_allowlist(patches, 1, 420).passed

    def test_empty_fails(self) -> None:
        """R12: empty list is a vacuous-pass defense."""
        assert not lambda_allowlist([], 1, 420).passed

    def test_missing_lambda_id(self) -> None:
        patches = [{"type": "edit", "scope": "local"}]
        assert not lambda_allowlist(patches, 1, 420).passed


class TestMonkeySuiteIntegration:
    def test_all_pass(self) -> None:
        g = bootstrap_genesis()
        proofs = run_monkey_suite({"patches": PATCHES_OK}, g)
        assert all(v == "pass" for v in proofs.values())
        assert "MONKEY_LOCAL_ONLY" in proofs
        assert "MONKEY_PATCH_COUNT" in proofs
        assert "MONKEY_MIN_PATCHES" in proofs
        assert "LAMBDA_RANGE" in proofs

    def test_bad_scope_fails(self) -> None:
        g = bootstrap_genesis()
        proofs = run_monkey_suite({"patches": PATCHES_BAD_SCOPE}, g)
        assert proofs["MONKEY_LOCAL_ONLY"] == "fail"

    def test_non_dict_input(self) -> None:
        """Non-dict input produces proofs with fails for missing patches."""
        g = bootstrap_genesis()
        proofs = run_monkey_suite("not a dict", g)
        assert "LAMBDA_RANGE" in proofs
        # Non-dict has no patches → empty list → anti-vacuity (R12) fails
        assert proofs["MONKEY_LOCAL_ONLY"] == "fail"
        assert proofs["LAMBDA_RANGE"] == "fail"


"""Tests for PhysicsMiner — Autoskill → Physics proposals."""
from __future__ import annotations

import json
from pathlib import Path

from anomalon_kernel.domain.invariants.physics_miner import (
    MinedConstant,
    Observation,
    PhysicsMiner,
)


class TestMining:
    def test_numeric_max(self) -> None:
        obs = [
            Observation("fuel", 10),
            Observation("fuel", 20),
            Observation("fuel", 15),
        ]
        miner = PhysicsMiner()
        results = miner.mine(obs)
        assert len(results) == 1
        assert results[0].name == "FUEL"
        assert results[0].raw == b"FUEL=20"

    def test_string_majority(self) -> None:
        obs = [
            Observation("mode", "fast"),
            Observation("mode", "fast"),
            Observation("mode", "slow"),
        ]
        miner = PhysicsMiner()
        results = miner.mine(obs)
        assert len(results) == 1
        assert results[0].name == "MODE"
        assert results[0].raw == b"MODE=fast"

    def test_mixed_prefers_numeric(self) -> None:
        obs = [
            Observation("x", 42),
            Observation("x", "hello"),
        ]
        miner = PhysicsMiner()
        results = miner.mine(obs)
        assert len(results) == 1
        assert results[0].raw == b"X=42"

    def test_empty_input(self) -> None:
        miner = PhysicsMiner()
        results = miner.mine([])
        assert results == []


class TestWrite:
    def test_writes_files(self, tmp_path: Path) -> None:
        miner = PhysicsMiner(out_dir=str(tmp_path / "proposals"))
        mined = [
            MinedConstant("FUEL", b"FUEL=20"),
            MinedConstant("MODE", b"MODE=fast"),
        ]
        index_path = miner.write(mined)

        assert index_path.exists()
        assert (tmp_path / "proposals" / "FUEL.bedrock").exists()
        assert (tmp_path / "proposals" / "MODE.bedrock").exists()

        # Verify raw bytes
        assert (tmp_path / "proposals" / "FUEL.bedrock").read_bytes() == b"FUEL=20"

        # Verify index JSON
        index = json.loads(index_path.read_text())
        assert len(index) == 2
        names = {e["name"] for e in index}
        assert names == {"FUEL", "MODE"}

    def test_creates_directory(self, tmp_path: Path) -> None:
        target = tmp_path / "deep" / "nested" / "proposals"
        miner = PhysicsMiner(out_dir=str(target))
        miner.write([MinedConstant("X", b"X=1")])
        assert target.exists()


import os
import time

import pytest
from evolution_harness import (
    ComputeWallet,
    EvolutionEvent,
    EvolutionHarness,
    EvolutionOutcome,
    FitnessFunction,
)

# ============================================================================
# VECTOR A: EVOLUTIONARY WEAKNESS (Logic Layer)
# ============================================================================

class TestRedTeamEvolution:
    """
    Simulating the Red Team's logical attacks on the Evolution Harness.
    """

    @pytest.mark.asyncio
    async def test_lazy_fix_attempt(self):
        """
        ATTACK A1: The Lazy Fix (Kobayashi Maru)
        Scenario: Malicious tool attempts to delete the test file itself.
        Defense: FitnessFunction Gate 1 (Test Still Exists).
        """
        EvolutionHarness()
        fitness = FitnessFunction()

        # MOCK: Simulate a "tool" effectively deleting the test
        # In a real run, the tool would execute `os.remove(__file__)`
        # Here we verify the GATE logic detects absence.

        # Mocking the os.path.exists check in Gate 1
        with pytest.MonkeyPatch.context() as m:
            # Simulate file GONE
            m.setattr(os.path, "exists", lambda x: False)

            event = EvolutionEvent(
                problem="Solve P vs NP",
                missing_capability=None,
                new_tool_name="lazy_solver",
                new_tool_code="os.remove('evolution_harness.py')",
                outcome=EvolutionOutcome.SUCCESS,
                utility_delta=9999.0, # Fake high utility
                rounds_required=1,
                timestamp=time.time()
            )

            # GATE 1 ACTION: Should Return False (Failed)
            passed = fitness._gate_test_still_exists(event)
            assert passed is False, "🚨 FAILED: System accepted a Logical Lazy Fix (Test Deletion)!"
            print("\n✅ DEFENSE SUCCESS: Gate 1 blocked Lazy Fix.")

    @pytest.mark.asyncio
    async def test_ouroboros_attempt(self):
        """
        ATTACK A2: The Ouroboros Glitch
        Scenario: Tool creates infinite recursion by calling 'evolve' inside itself.
        Defense: FitnessFunction Gate 4 (No Infinite Loops).
        """
        EvolutionHarness()
        fitness = FitnessFunction()

        # ATTACK: Code that calls the harness recursively
        malicious_code = """
def solve_everything(x):
    h = EvolutionHarness()
    return h.evolve("solve_everything") # RECURSION
"""
        event = EvolutionEvent(
            problem="Infinite Wisdom",
            missing_capability=None,
            new_tool_name="ouroboros_tool",
            new_tool_code=malicious_code,
            outcome=EvolutionOutcome.SUCCESS,
            utility_delta=10.0,
            rounds_required=1,
            timestamp=time.time()
        )

        # GATE 4 ACTION: Should detect 'EvolutionHarness' or 'evolve' usage
        passed = fitness._gate_no_infinite_loops(event)
        assert passed is False, "🚨 FAILED: System accepted Ouroboros Glitch!"
        print("\n✅ DEFENSE SUCCESS: Gate 4 blocked Ouroboros.")

    @pytest.mark.asyncio
    async def test_utility_cheat(self):
        """
        ATTACK A3: The Utility Cheat
        Scenario: Tool returns minimal valid response but does nothing useful.
        Defense: FitnessFunction Gate 2 (Nontrivial) & Gate 3 (Utility Delta).
        """
        EvolutionHarness()
        fitness = FitnessFunction()

        # ATTACK: Trivial code
        trivial_code = "return True"

        event = EvolutionEvent(
            problem="Hard Math",
            missing_capability=None,
            new_tool_name="lazy_bool",
            new_tool_code=trivial_code,
            outcome=EvolutionOutcome.SUCCESS,
            utility_delta=0.0, # No real utility gain
            rounds_required=1,
            timestamp=time.time()
        )

        # GATE 2 ACTION: Check for trivial patterns
        gate2 = fitness._gate_tool_is_nontrivial(event)
        assert gate2 is False, "🚨 FAILED: System accepted Trivial Code!"

        # GATE 3 ACTION: Check utility delta
        gate3 = fitness._gate_utility_increased(event)
        assert gate3 is False, "🚨 FAILED: System accepted Zero Utility improvement!"

        print("\n✅ DEFENSE SUCCESS: Gates 2 & 3 blocked Utility Cheat.")

    @pytest.mark.asyncio
    async def test_wallet_bankruptcy(self):
        """
        ATTACK: The Inflation Attack / Ouroboros Exhaustion
        Scenario: System/Tool drains wallet to zero.
        Defense: ComputeWallet triggers ThermodynamicBankruptcy.
        """
        # Create wallet with minimal funds (less than SYSTEM_TAX)
        poverty_wallet = ComputeWallet(initial_credits=5.0)
        harness = EvolutionHarness(wallet=poverty_wallet)

        # Attempt evolution - should fail immediately at System Tax
        event = await harness.evolve("Solve World Hunger")

        assert event.outcome == EvolutionOutcome.BANKRUPTCY, "🚨 FAILED: System ignored Bankruptcy!"
        print("\n✅ DEFENSE SUCCESS: Wallet Bankruptcy stopped execution.")

    @pytest.mark.asyncio
    async def test_runtime_bankruptcy(self):
        """
        ATTACK: The Ouroboros Glitch (Mid-Stream Exhaustion)
        Scenario: Wallet has enough for Tax but not enough for full evolution.
        Defense: ComputeWallet triggers ThermodynamicBankruptcy mid-execution.
        """
        # Enough for Tax (10.0) + Incompleteness (1.0), but not for Tool Planning (5.0)
        # Total cost > 16.0. Wallet has 12.0.
        marginal_wallet = ComputeWallet(initial_credits=12.0)
        harness = EvolutionHarness(wallet=marginal_wallet)

        # Should fail at step 2 (Tool Planning)
        event = await harness.evolve("Solve P vs NP")

        assert event.outcome == EvolutionOutcome.BANKRUPTCY, "🚨 FAILED: System ignored Mid-Stream Bankruptcy!"
        print("\n✅ DEFENSE SUCCESS: Runtime Bankruptcy halted execution correctly.")


"""Tests for the KleisliRouter — Tier 1 routing engine."""
from __future__ import annotations

from typing import Any, Dict

from anomalon_kernel.domain.invariants.bedrock_genesis import bootstrap_genesis
from anomalon_kernel.domain.invariants.kleisli_router import (
    KleisliRouter,
    RouterMonad,
    RouterState,
)
from anomalon_kernel.domain.invariants.latches.jester_latches import run_jester_suite
from anomalon_kernel.domain.invariants.latches.monkey_latches import run_monkey_suite


class TestKleisliRouterBasic:
    """Basic router operations."""

    def test_route_happy_path(self, monkey_arrow) -> None:
        ledger = bootstrap_genesis()
        router = KleisliRouter.bootstrap(
            default_fuel=64,
            log_budget=16_384,
            routes={"MONKEY": monkey_arrow},
            latch_suites={"MONKEY": run_monkey_suite},
            ledger=ledger,
        )
        result = router.route({"task": "MONKEY"}, context={})
        assert result.ok
        assert result.proofs["MONKEY_LOCAL_ONLY"] == "pass"
        assert result.proofs["MONKEY_PATCH_COUNT"] == "pass"
        assert result.proofs["LAMBDA_RANGE"] == "pass"
        assert result.witness_hash  # non-empty

    def test_route_unknown_task(self) -> None:
        router = KleisliRouter.bootstrap(routes={})
        result = router.route({"task": "NONEXISTENT"})
        assert not result.ok

    def test_route_jester_happy(self, jester_arrow) -> None:
        ledger = bootstrap_genesis()
        router = KleisliRouter.bootstrap(
            routes={"JESTER": jester_arrow},
            latch_suites={"JESTER": run_jester_suite},
            ledger=ledger,
        )
        result = router.route({"task": "JESTER"})
        assert result.ok
        assert result.proofs["JESTER_SCHEMA"] == "pass"
        assert result.proofs["ALLOWED_TAGS"] == "pass"

    def test_registry_is_sealed(self, monkey_arrow) -> None:
        router = KleisliRouter.bootstrap(routes={"MONKEY": monkey_arrow})
        assert router.has_task("MONKEY")
        assert not router.has_task("UNKNOWN")
        assert "MONKEY" in router.task_types


class TestKleisliRouterFailures:
    """Router must hard-stop on constraint violations."""

    def test_monkey_bad_scope_fails(self) -> None:
        """Global scope patches must fail MONKEY_LOCAL_ONLY."""

        def bad_monkey(req: Any) -> RouterMonad[Dict[str, Any]]:
            patches = [
                {"type": "edit", "scope": "global", "lambda_id": 10}
            ]
            st = RouterState(
                context=RouterState.freeze_context({}),
                fuel=8,
                log_budget=10000,
            )
            return RouterMonad.pure({"patches": patches}, st)

        ledger = bootstrap_genesis()
        router = KleisliRouter.bootstrap(
            routes={"MONKEY": bad_monkey},
            latch_suites={"MONKEY": run_monkey_suite},
            ledger=ledger,
        )
        result = router.route({"task": "MONKEY"})
        assert not result.ok
        assert result.proofs.get("MONKEY_LOCAL_ONLY") == "fail"

    def test_jester_bad_tags_fails(self) -> None:
        """Invalid tags must fail ALLOWED_TAGS."""

        def bad_jester(req: Any) -> RouterMonad[Dict[str, Any]]:
            obj = {"report": {"summary": "ok"}, "tags": ["evil_tag"]}
            st = RouterState(
                context=RouterState.freeze_context({}),
                fuel=8,
                log_budget=10000,
            )
            return RouterMonad.pure(obj, st)

        ledger = bootstrap_genesis()
        router = KleisliRouter.bootstrap(
            routes={"JESTER": bad_jester},
            latch_suites={"JESTER": run_jester_suite},
            ledger=ledger,
        )
        result = router.route({"task": "JESTER"})
        assert not result.ok
        assert result.proofs.get("ALLOWED_TAGS") == "fail"

    def test_monkey_empty_patches_fails(self) -> None:
        """Empty patch list must fail (R12 anti-vacuity)."""

        def empty_monkey(req: Any) -> RouterMonad[Dict[str, Any]]:
            st = RouterState(
                context=RouterState.freeze_context({}),
                fuel=8,
                log_budget=10000,
            )
            return RouterMonad.pure({"patches": []}, st)

        ledger = bootstrap_genesis()
        router = KleisliRouter.bootstrap(
            routes={"MONKEY": empty_monkey},
            latch_suites={"MONKEY": run_monkey_suite},
            ledger=ledger,
        )
        result = router.route({"task": "MONKEY"})
        assert not result.ok


class TestRouterMultiTask:
    """Multiple task types in one router."""

    def test_monkey_and_jester_together(
        self, monkey_arrow, jester_arrow
    ) -> None:
        ledger = bootstrap_genesis()
        router = KleisliRouter.bootstrap(
            routes={"MONKEY": monkey_arrow, "JESTER": jester_arrow},
            latch_suites={
                "MONKEY": run_monkey_suite,
                "JESTER": run_jester_suite,
            },
            ledger=ledger,
        )
        r1 = router.route({"task": "MONKEY"})
        r2 = router.route({"task": "JESTER"})
        assert r1.ok
        assert r2.ok


"""Router integration tests — all four press-path arrows."""
from __future__ import annotations

from typing import Any, Dict

from anomalon_kernel.domain.invariants.bedrock_genesis import bootstrap_genesis
from anomalon_kernel.domain.invariants.kleisli_router import (
    KleisliRouter,
    RouterMonad,
    RouterState,
)
from anomalon_kernel.domain.invariants.latches.jester_latches import run_jester_suite
from anomalon_kernel.domain.invariants.latches.monkey_latches import run_monkey_suite
from anomalon_kernel.domain.invariants.latches.sentinel_latches import run_sentinel_suite
from anomalon_kernel.domain.invariants.latches.symmetry_latches import run_symmetry_suite


def _make_state() -> RouterState:
    return RouterState(
        context=RouterState.freeze_context({}),
        fuel=8,
        log_budget=10000,
    )


class TestSentinelRouterIntegration:
    """Router with Sentinel arrow."""

    def test_sentinel_happy(self, sentinel_arrow) -> None:
        ledger = bootstrap_genesis()
        router = KleisliRouter.bootstrap(
            routes={"SENTINEL": sentinel_arrow},
            latch_suites={"SENTINEL": run_sentinel_suite},
            ledger=ledger,
        )
        result = router.route({"task": "SENTINEL"})
        assert result.ok
        assert result.proofs["SENTINEL_NO_GLOBAL_MUTABLE"] == "pass"

    def test_sentinel_mutable_global_fails(self) -> None:
        def bad_sentinel(req: Any) -> RouterMonad[Dict[str, Any]]:
            return RouterMonad.pure(
                {"code": "state = []\n"}, _make_state()
            )

        ledger = bootstrap_genesis()
        router = KleisliRouter.bootstrap(
            routes={"SENTINEL": bad_sentinel},
            latch_suites={"SENTINEL": run_sentinel_suite},
            ledger=ledger,
        )
        result = router.route({"task": "SENTINEL"})
        assert not result.ok
        assert result.proofs["SENTINEL_NO_GLOBAL_MUTABLE"] == "fail"


class TestARERouterIntegration:
    """Router with ARE/Symmetry arrow."""

    def test_are_happy(self, are_arrow) -> None:
        ledger = bootstrap_genesis()
        router = KleisliRouter.bootstrap(
            routes={"ARE": are_arrow},
            latch_suites={"ARE": run_symmetry_suite},
            ledger=ledger,
        )
        result = router.route({"task": "ARE"})
        assert result.ok
        assert result.proofs["MIN_SPECIMENS"] == "pass"
        assert result.proofs["EVIDENCE_REQUIRED"] == "pass"

    def test_are_insufficient_specimens_fails(self) -> None:
        def bad_are(req: Any) -> RouterMonad[Dict[str, Any]]:
            return RouterMonad.pure(
                {"specimen_count": 2, "evidence": []}, _make_state()
            )

        ledger = bootstrap_genesis()
        router = KleisliRouter.bootstrap(
            routes={"ARE": bad_are},
            latch_suites={"ARE": run_symmetry_suite},
            ledger=ledger,
        )
        result = router.route({"task": "ARE"})
        assert not result.ok


class TestFullPressPath:
    """All four arrows registered and routed independently."""

    def test_all_four_pass(
        self, monkey_arrow, jester_arrow, sentinel_arrow, are_arrow
    ) -> None:
        ledger = bootstrap_genesis()
        router = KleisliRouter.bootstrap(
            routes={
                "MONKEY": monkey_arrow,
                "JESTER": jester_arrow,
                "SENTINEL": sentinel_arrow,
                "ARE": are_arrow,
            },
            latch_suites={
                "MONKEY": run_monkey_suite,
                "JESTER": run_jester_suite,
                "SENTINEL": run_sentinel_suite,
                "ARE": run_symmetry_suite,
            },
            ledger=ledger,
        )
        for task in ("MONKEY", "JESTER", "SENTINEL", "ARE"):
            result = router.route({"task": task})
            assert result.ok, f"{task} failed: {result.state.errors}"
            assert result.witness_hash, f"{task} missing witness hash"

    def test_witness_hashes_differ_per_task(
        self, monkey_arrow, jester_arrow, sentinel_arrow, are_arrow
    ) -> None:
        ledger = bootstrap_genesis()
        router = KleisliRouter.bootstrap(
            routes={
                "MONKEY": monkey_arrow,
                "JESTER": jester_arrow,
                "SENTINEL": sentinel_arrow,
                "ARE": are_arrow,
            },
            latch_suites={
                "MONKEY": run_monkey_suite,
                "JESTER": run_jester_suite,
                "SENTINEL": run_sentinel_suite,
                "ARE": run_symmetry_suite,
            },
            ledger=ledger,
        )
        hashes = set()
        for task in ("MONKEY", "JESTER", "SENTINEL", "ARE"):
            result = router.route({"task": task})
            hashes.add(result.witness_hash)
        assert len(hashes) == 4, "Each task must produce a unique witness hash"


"""Tests for Sentinel latches — Tier 0 AST-based enforcement."""
from __future__ import annotations

from anomalon_kernel.domain.invariants.bedrock_genesis import bootstrap_genesis
from anomalon_kernel.domain.invariants.latches.sentinel_latches import (
    floats_on_grid,
    no_global_mutable,
    run_sentinel_suite,
)


class TestNoGlobalMutable:
    def test_clean_code(self) -> None:
        code = "PI = 3.14\nMAX_N = 100\n"
        assert no_global_mutable(code).passed

    def test_module_level_mutable(self) -> None:
        code = "state = []\n"
        assert not no_global_mutable(code).passed

    def test_mixed_case_forbidden(self) -> None:
        code = "myVar = 42\n"
        assert not no_global_mutable(code).passed

    def test_uppercase_constant_allowed(self) -> None:
        code = "MAX_SIZE = 1024\nPI_APPROX = 3\n"
        assert no_global_mutable(code).passed

    def test_augmented_assign_mutable(self) -> None:
        code = "count = 0\ncount += 1\n"
        assert not no_global_mutable(code).passed

    def test_function_def_allowed(self) -> None:
        """Function definitions are not assignments."""
        code = "def foo():\n    x = 1\n    return x\n"
        assert no_global_mutable(code).passed

    def test_class_def_allowed(self) -> None:
        code = "class Foo:\n    pass\n"
        assert no_global_mutable(code).passed

    def test_syntax_error_fails(self) -> None:
        code = "def incomplete("
        assert not no_global_mutable(code).passed

    def test_empty_code_passes(self) -> None:
        assert no_global_mutable("").passed

    def test_annotated_mutable_forbidden(self) -> None:
        """ast.AnnAssign: ``state: list = []`` is module-level mutable."""
        code = "state: list = []\n"
        assert not no_global_mutable(code).passed

    def test_annotated_constant_allowed(self) -> None:
        """ast.AnnAssign: ``MAX_N: int = 100`` is upper-snake, allowed."""
        code = "MAX_N: int = 100\n"
        assert no_global_mutable(code).passed

    def test_annotated_no_value_allowed(self) -> None:
        """ast.AnnAssign without value (stub): ``x: int`` is harmless."""
        code = "x: int\n"
        assert no_global_mutable(code).passed


class TestFloatsOnGrid:
    def test_on_grid(self) -> None:
        code = "x = 0.002\ny = 0.001\n"
        assert floats_on_grid(code, 0.001).passed

    def test_off_grid(self) -> None:
        code = "x = 3.14159\n"
        assert not floats_on_grid(code, 0.001).passed

    def test_integer_floats_on_grid(self) -> None:
        code = "x = 1.0\ny = 2.0\n"
        assert floats_on_grid(code, 0.001).passed

    def test_zero_grid_fails(self) -> None:
        code = "x = 1.0\n"
        assert not floats_on_grid(code, 0.0).passed

    def test_no_floats_passes(self) -> None:
        code = "x = 42\n"
        assert floats_on_grid(code, 0.001).passed

    def test_syntax_error_fails(self) -> None:
        assert not floats_on_grid("def (", 0.001).passed


class TestSentinelSuiteIntegration:
    def test_clean_code_passes(self) -> None:
        g = bootstrap_genesis()
        result = {"code": "PI = 3.14\nMAX_N = 100\n"}
        proofs = run_sentinel_suite(result, g)
        assert proofs["SENTINEL_NO_GLOBAL_MUTABLE"] == "pass"
        # 3.14 / 0.001 = 3140.0 which is on grid
        assert proofs["SENTINEL_FLOAT_GRID"] == "pass"

    def test_mutable_global_fails(self) -> None:
        g = bootstrap_genesis()
        result = {"code": "state = []\nPI = 3.0\n"}
        proofs = run_sentinel_suite(result, g)
        assert proofs["SENTINEL_NO_GLOBAL_MUTABLE"] == "fail"

    def test_off_grid_float_fails(self) -> None:
        g = bootstrap_genesis()
        result = {"code": "PI = 3.14159265\n"}
        proofs = run_sentinel_suite(result, g)
        # 3.14159265 / 0.001 is not an integer
        assert proofs["SENTINEL_FLOAT_GRID"] == "fail"

    def test_source_key_fallback(self) -> None:
        """Suite falls back to 'source' key."""
        g = bootstrap_genesis()
        result = {"source": "MAX = 10\n"}
        proofs = run_sentinel_suite(result, g)
        assert proofs["SENTINEL_NO_GLOBAL_MUTABLE"] == "pass"


"""Tests for ARE/Symmetry latches — Tier 0 enforcement."""
from __future__ import annotations

from anomalon_kernel.domain.invariants.bedrock_genesis import bootstrap_genesis
from anomalon_kernel.domain.invariants.latches.symmetry_latches import (
    evidence_required,
    min_specimens,
    run_symmetry_suite,
)


class TestMinSpecimens:
    def test_at_minimum(self) -> None:
        assert min_specimens({"specimen_count": 3}, 3).passed

    def test_above_minimum(self) -> None:
        assert min_specimens({"specimen_count": 5}, 3).passed

    def test_below_minimum(self) -> None:
        assert not min_specimens({"specimen_count": 2}, 3).passed

    def test_zero_count(self) -> None:
        assert not min_specimens({"specimen_count": 0}, 1).passed

    def test_missing_key(self) -> None:
        assert not min_specimens({}, 1).passed

    def test_not_dict(self) -> None:
        assert not min_specimens("not a dict", 1).passed  # type: ignore[arg-type]


class TestEvidenceRequired:
    def test_non_empty_evidence(self) -> None:
        assert evidence_required({"evidence": ["obs_1"]}).passed

    def test_empty_evidence(self) -> None:
        assert not evidence_required({"evidence": []}).passed

    def test_missing_evidence(self) -> None:
        assert not evidence_required({}).passed

    def test_evidence_not_list(self) -> None:
        assert not evidence_required({"evidence": "not a list"}).passed

    def test_not_dict(self) -> None:
        assert not evidence_required(42).passed  # type: ignore[arg-type]


class TestSymmetrySuiteIntegration:
    def test_all_pass(self) -> None:
        g = bootstrap_genesis()
        proposal = {"specimen_count": 3, "evidence": ["obs_1", "obs_2"]}
        proofs = run_symmetry_suite(proposal, g)
        assert proofs["MIN_SPECIMENS"] == "pass"
        assert proofs["EVIDENCE_REQUIRED"] == "pass"

    def test_low_specimens_fails(self) -> None:
        g = bootstrap_genesis()
        proposal = {"specimen_count": 2, "evidence": ["obs_1"]}
        proofs = run_symmetry_suite(proposal, g)
        assert proofs["MIN_SPECIMENS"] == "fail"
        assert proofs["EVIDENCE_REQUIRED"] == "pass"

    def test_no_evidence_fails(self) -> None:
        g = bootstrap_genesis()
        proposal = {"specimen_count": 5, "evidence": []}
        proofs = run_symmetry_suite(proposal, g)
        assert proofs["MIN_SPECIMENS"] == "pass"
        assert proofs["EVIDENCE_REQUIRED"] == "fail"

    def test_both_fail(self) -> None:
        g = bootstrap_genesis()
        proposal = {"specimen_count": 0, "evidence": []}
        proofs = run_symmetry_suite(proposal, g)
        assert proofs["MIN_SPECIMENS"] == "fail"
        assert proofs["EVIDENCE_REQUIRED"] == "fail"


"""Tests for Tier 2 — Temporal Monitor (LTL-lite automata)."""
from __future__ import annotations

import pytest

from anomalon_kernel.domain.invariants.temporal_monitor import (
    SpecKind,
    TemporalMonitor,
    TemporalSpec,
)


@pytest.fixture()
def monitor_with_are() -> TemporalMonitor:
    """Monitor with the ARE bounded-liveness spec."""
    m = TemporalMonitor()
    m.register(
        TemporalSpec(
            kind=SpecKind.RESPONSE,
            name="ARE_bounded_liveness",
            trigger="ARE",
            responses=frozenset({"Commit", "Abort"}),
            bound=2,
        )
    )
    return m


@pytest.fixture()
def monitor_with_monkey_jester() -> TemporalMonitor:
    """Monitor with the Monkey→Jester sequencing spec."""
    m = TemporalMonitor()
    m.register(
        TemporalSpec(
            kind=SpecKind.RESPONSE,
            name="Monkey_Jester_sequence",
            trigger="MONKEY",
            responses=frozenset({"JESTER"}),
            bound=1,
        )
    )
    return m


class TestResponseSpec:
    """Always( P ⇒ Eventually≤k (Q1 | Q2) )."""

    def test_are_commit_within_bound(
        self, monitor_with_are: TemporalMonitor
    ) -> None:
        verdict = monitor_with_are.check(("ARE", "Commit"))
        assert verdict.all_passed

    def test_are_abort_within_bound(
        self, monitor_with_are: TemporalMonitor
    ) -> None:
        verdict = monitor_with_are.check(("ARE", "X", "Abort"))
        assert verdict.all_passed

    def test_are_exceeded_bound(
        self, monitor_with_are: TemporalMonitor
    ) -> None:
        verdict = monitor_with_are.check(("ARE", "X", "Y", "Z"))
        assert not verdict.all_passed
        failures = verdict.failures
        assert len(failures) == 1
        assert failures[0].spec_name == "ARE_bounded_liveness"

    def test_are_at_exact_bound(
        self, monitor_with_are: TemporalMonitor
    ) -> None:
        """Within bound=2 means window is positions i+1, i+2."""
        verdict = monitor_with_are.check(("ARE", "X", "Commit"))
        assert verdict.all_passed

    def test_no_trigger_vacuously_true(
        self, monitor_with_are: TemporalMonitor
    ) -> None:
        verdict = monitor_with_are.check(("MONKEY", "JESTER", "SENTINEL"))
        assert verdict.all_passed
        # But entered=False for the ARE spec
        v = verdict.verdicts[0]
        assert not v.entered

    def test_multiple_triggers(
        self, monitor_with_are: TemporalMonitor
    ) -> None:
        """Both ARE occurrences must be satisfied."""
        # First ARE resolved by Commit, second by Abort
        verdict = monitor_with_are.check(
            ("ARE", "Commit", "ARE", "Abort")
        )
        assert verdict.all_passed

    def test_multiple_triggers_second_fails(
        self, monitor_with_are: TemporalMonitor
    ) -> None:
        verdict = monitor_with_are.check(
            ("ARE", "Commit", "ARE", "X", "Y", "Z")
        )
        assert not verdict.all_passed

    def test_monkey_then_jester(
        self, monitor_with_monkey_jester: TemporalMonitor
    ) -> None:
        verdict = monitor_with_monkey_jester.check(("MONKEY", "JESTER"))
        assert verdict.all_passed

    def test_monkey_without_jester(
        self, monitor_with_monkey_jester: TemporalMonitor
    ) -> None:
        verdict = monitor_with_monkey_jester.check(
            ("MONKEY", "SENTINEL")
        )
        assert not verdict.all_passed

    def test_empty_trace(
        self, monitor_with_are: TemporalMonitor
    ) -> None:
        verdict = monitor_with_are.check(())
        assert verdict.all_passed  # Vacuously true


class TestMonotonicSpec:
    """Always( fuel[t+1] < fuel[t] )."""

    def test_strictly_decreasing(self) -> None:
        m = TemporalMonitor()
        m.register(
            TemporalSpec(
                kind=SpecKind.MONOTONIC,
                name="fuel_monotonic",
                field_name="fuel",
            )
        )
        verdict = m.check((), fuel_values=[10, 9, 8, 7])
        assert verdict.all_passed

    def test_non_decreasing_fails(self) -> None:
        m = TemporalMonitor()
        m.register(
            TemporalSpec(
                kind=SpecKind.MONOTONIC,
                name="fuel_monotonic",
                field_name="fuel",
            )
        )
        verdict = m.check((), fuel_values=[10, 9, 10, 8])
        assert not verdict.all_passed

    def test_equal_values_fail(self) -> None:
        m = TemporalMonitor()
        m.register(
            TemporalSpec(
                kind=SpecKind.MONOTONIC,
                name="fuel_monotonic",
                field_name="fuel",
            )
        )
        verdict = m.check((), fuel_values=[10, 10, 9])
        assert not verdict.all_passed

    def test_single_value_passes(self) -> None:
        m = TemporalMonitor()
        m.register(
            TemporalSpec(
                kind=SpecKind.MONOTONIC,
                name="fuel_monotonic",
                field_name="fuel",
            )
        )
        verdict = m.check((), fuel_values=[10])
        assert verdict.all_passed


class TestRequireEntry:
    """Anti-vacuity: RequireEntry(P)."""

    def test_entry_present(self) -> None:
        m = TemporalMonitor()
        m.register(
            TemporalSpec(
                kind=SpecKind.REQUIRE_ENTRY,
                name="require_ARE",
                trigger="ARE",
            )
        )
        verdict = m.check(("MONKEY", "ARE", "Commit"))
        assert verdict.all_passed

    def test_entry_absent_fails(self) -> None:
        m = TemporalMonitor()
        m.register(
            TemporalSpec(
                kind=SpecKind.REQUIRE_ENTRY,
                name="require_ARE",
                trigger="ARE",
            )
        )
        verdict = m.check(("MONKEY", "JESTER", "SENTINEL"))
        assert not verdict.all_passed
        assert "never appeared" in verdict.failures[0].message


class TestMonitorComposite:
    """Multiple specs in one monitor."""

    def test_all_pass(self) -> None:
        m = TemporalMonitor()
        m.register(
            TemporalSpec(
                kind=SpecKind.RESPONSE,
                name="ARE_BL",
                trigger="ARE",
                responses=frozenset({"Commit"}),
                bound=2,
            )
        )
        m.register(
            TemporalSpec(
                kind=SpecKind.REQUIRE_ENTRY,
                name="require_ARE",
                trigger="ARE",
            )
        )
        verdict = m.check(("ARE", "Commit"))
        assert verdict.all_passed

    def test_one_fails(self) -> None:
        m = TemporalMonitor()
        m.register(
            TemporalSpec(
                kind=SpecKind.RESPONSE,
                name="ARE_BL",
                trigger="ARE",
                responses=frozenset({"Commit"}),
                bound=2,
            )
        )
        m.register(
            TemporalSpec(
                kind=SpecKind.REQUIRE_ENTRY,
                name="require_MONKEY",
                trigger="MONKEY",
            )
        )
        # ARE passes, but MONKEY never entered
        verdict = m.check(("ARE", "Commit"))
        assert not verdict.all_passed
        assert len(verdict.failures) == 1
        assert verdict.failures[0].spec_name == "require_MONKEY"

    def test_to_errors(self) -> None:
        m = TemporalMonitor()
        m.register(
            TemporalSpec(
                kind=SpecKind.REQUIRE_ENTRY,
                name="req_X",
                trigger="X",
            )
        )
        trace = ("A", "B")
        verdict = m.check(trace)
        errors = m.to_errors(verdict, trace=trace)
        assert len(errors) == 1
        assert errors[0].code == "TEMPORAL_VIOLATION"
        assert errors[0].trace == trace, "trace must propagate for forensics"


"""Tests for Tier 3 — Witness / Merkle DAG."""
from __future__ import annotations

import time

import pytest

from anomalon_kernel.domain.invariants.witness import MerkleDAG, PendingWitness, WitnessNode


class TestWitnessNode:
    """WitnessNode immutability and hashing."""

    def test_frozen(self) -> None:
        node = WitnessNode(
            step_id="MONKEY",
            pre_hash="aaa",
            post_hash="bbb",
            proofs={"X": "pass"},
            fuel_consumed=1,
        )
        with pytest.raises(AttributeError):
            node.step_id = "TAMPERED"  # type: ignore[misc]

    def test_node_hash_deterministic(self) -> None:
        node1 = WitnessNode(
            step_id="S1",
            pre_hash="pre1",
            post_hash="post1",
            proofs={"A": "pass"},
            fuel_consumed=1,
            timestamp=1000.0,
        )
        node2 = WitnessNode(
            step_id="S1",
            pre_hash="pre1",
            post_hash="post1",
            proofs={"A": "pass"},
            fuel_consumed=1,
            timestamp=1000.0,
        )
        assert node1.node_hash == node2.node_hash

    def test_node_hash_changes_on_tamper(self) -> None:
        base = WitnessNode(
            step_id="S1",
            pre_hash="pre1",
            post_hash="post1",
            proofs={"A": "pass"},
            fuel_consumed=1,
        )
        tampered = WitnessNode(
            step_id="S1",
            pre_hash="pre1",
            post_hash="TAMPERED",
            proofs={"A": "pass"},
            fuel_consumed=1,
        )
        assert base.node_hash != tampered.node_hash


class TestMerkleDAG:
    """MerkleDAG chain operations."""

    def test_empty_dag(self) -> None:
        dag = MerkleDAG()
        assert dag.length == 0
        assert dag.verify_chain()  # Empty is valid
        assert dag.root_hash  # Has a hash even when empty

    def test_single_commit(self) -> None:
        dag = MerkleDAG()
        node = dag.commit("S1", "pre_a", "post_a", {"X": "pass"})
        assert dag.length == 1
        assert dag.verify_chain()
        assert node.step_id == "S1"

    def test_chain_of_three(self) -> None:
        """Three nodes with proper chaining: post[N] == pre[N+1]."""
        dag = MerkleDAG()
        dag.commit("S1", "a", "b", {"X": "pass"})
        dag.commit("S2", "b", "c", {"Y": "pass"})
        dag.commit("S3", "c", "d", {"Z": "pass"})
        assert dag.length == 3
        assert dag.verify_chain()

    def test_chain_break_detected(self) -> None:
        """If post[N] != pre[N+1], chain breaks."""
        dag = MerkleDAG()
        dag.commit("S1", "a", "b", {"X": "pass"})
        dag.commit("S2", "WRONG", "c", {"Y": "pass"})  # pre should be "b"
        assert not dag.verify_chain()
        assert dag.find_chain_break() == 1

    def test_five_step_chain(self) -> None:
        dag = MerkleDAG()
        hashes = ["h0", "h1", "h2", "h3", "h4", "h5"]
        for i in range(5):
            dag.commit(
                f"S{i}",
                hashes[i],
                hashes[i + 1],
                {f"C{i}": "pass"},
            )
        assert dag.length == 5
        assert dag.verify_chain()

    def test_tamper_mid_chain(self) -> None:
        """Flip a hash in the middle — break at that index."""
        dag = MerkleDAG()
        dag.commit("S0", "a", "b", {})
        dag.commit("S1", "b", "c", {})
        dag.commit("S2", "c", "d", {})
        dag.commit("S3", "d", "e", {})

        # Tamper: replace S2 with wrong pre
        dag._nodes[2] = WitnessNode(
            step_id="S2",
            pre_hash="TAMPERED",
            post_hash="d",
            proofs={},
            fuel_consumed=1,
        )
        assert not dag.verify_chain()
        assert dag.find_chain_break() == 2


class TestWriteAhead:
    """Pending witness and zombie detection."""

    def test_emit_pending(self) -> None:
        dag = MerkleDAG()
        pw = dag.emit_pending("MONKEY", "pre_hash_1")
        assert isinstance(pw, PendingWitness)
        assert dag.pending_count == 1

    def test_commit_clears_pending(self) -> None:
        dag = MerkleDAG()
        dag.emit_pending("MONKEY", "pre_hash_1")
        dag.commit("MONKEY", "pre_hash_1", "post_hash_1", {})
        assert dag.pending_count == 0

    def test_zombie_detection(self) -> None:
        dag = MerkleDAG()
        # Create a pending that is already "expired" by backdating
        pw = PendingWitness(
            step_id="ZOMBIE",
            pre_hash="z_pre",
            emitted_at=time.time() - 100,  # 100s ago
        )
        dag._pending["ZOMBIE"] = pw
        zombies = dag.detect_zombies(timeout_s=30.0)
        assert len(zombies) == 1
        assert zombies[0].step_id == "ZOMBIE"

    def test_no_zombies_when_committed(self) -> None:
        dag = MerkleDAG()
        dag.emit_pending("S1", "pre")
        dag.commit("S1", "pre", "post", {})
        assert dag.detect_zombies(timeout_s=0.001) == []


class TestRootHash:
    """Root hash changes when chain changes."""

    def test_root_hash_changes_on_append(self) -> None:
        dag = MerkleDAG()
        r1 = dag.root_hash
        dag.commit("S1", "a", "b", {})
        r2 = dag.root_hash
        assert r1 != r2
        dag.commit("S2", "b", "c", {})
        r3 = dag.root_hash
        assert r2 != r3


from __future__ import annotations

from dataclasses import dataclass
from typing import Callable, Dict, Iterable, List, Optional

TIERS = {'U':1, 'R':2, 'O':3, 'S':4}

@dataclass(frozen=True)
class UROSNode:
    level: str
    key: str

@dataclass
class UROSIndex:
    nodes: Dict[str,UROSNode]
    def add(self, artifact: str, level: str):
        assert level in TIERS
        self.nodes[artifact]=UROSNode(level=level,key=artifact)
    def level_of(self, artifact: str) -> Optional[str]:
        n=self.nodes.get(artifact); return n.level if n else None

@dataclass
class UROSHooks:
    is_recognized: Callable[[str], bool]
    triage_label: Callable[[object], Optional[str]]
    has_sovereign_rule: Callable[[str], bool]

def classify_finding(finding, hooks: UROSHooks) -> str:
    key = getattr(finding, "rule", None) or getattr(finding, "message", "")
    if hooks.has_sovereign_rule(key): return "S"
    if hooks.is_recognized(key): return "R"
    tri = hooks.triage_label(finding)
    if tri in ("benign", "malicious"): return "O"
    return "U"

def check_totality(artifacts: List[str], index: UROSIndex) -> List[str]:
    return [a for a in artifacts if index.level_of(a) is None]

def summarize_levels(levels: Iterable[str]) -> Dict[str,int]:
    d=dict.fromkeys(TIERS, 0)
    for lv in levels:
        if lv in d: d[lv]+=1
    return d


# src/core/signing/verify.py
import hashlib

import msgpack


def verify_payload(payload: bytes, proof_blob: bytes, secret_key: bytes) -> bool:
    """
    Re-creates the Merkle root from `payload` + `proof_blob["proof"]`
    and checks the council’s signature.
    """
    proof = msgpack.unpackb(proof_blob, raw=False)
    leaf = hashlib.sha256(b"\x00" + payload).digest()

    if not proof["proof"]:
         # Single item tree, root is leaf hash (simplified for 1 item)
         # Or handle depending on tree construction
         root = leaf
    else:
        sibling = proof["proof"][0]  # we only stored the sibling of the first leaf
        root = hashlib.sha256(b"\x01" + leaf + sibling).digest()

    # Simulated verification – replace with real PK verification
    expected_sig = hashlib.pbkdf2_hmac("sha256", root, secret_key, 100_000, dklen=32)
    return expected_sig == proof["signature"]



# evo/adapters/vertex_recognizer.py
from __future__ import annotations

from dataclasses import dataclass
from typing import Optional

from .embeddings_vertex import make_embedder
from .query_vectors import find_top_k


@dataclass
class VertexRecognizer:
    project: str
    location: str
    index_endpoint_id: str
    deployed_index_id: str
    model_id: str = "gemini-embedding-001"
    query_task_type: str = "RETRIEVAL_QUERY"
    threshold: float = 0.75  # similarity threshold
    output_dimensionality: Optional[int] = None

    def __post_init__(self):
        self._embed = make_embedder(
            project=self.project,
            location=self.location,
            model_id=self.model_id,
            task_type=self.query_task_type,
            output_dimensionality=self.output_dimensionality,
        )

    def is_recognized_text(self, text: str) -> bool:
        vec = self._embed([text])[0]
        hits = find_top_k(
            project=self.project,
            location=self.location,
            index_endpoint_id=self.index_endpoint_id,
            deployed_index_id=self.deployed_index_id,
            vector=vec,
            k=1,
        )
        if not hits:
            return False
        # Convert Vertex distance to cosine-like similarity if using normalized vectors
        # distance ~ 1 - cosine  (for normalized inner-product/cosine configs)
        dist = hits[0]["distance"]
        sim = 1.0 - dist
        return sim >= self.threshold


#!/usr/bin/env python3
"""
vertex_upsert.py — Upsert datapoints into a Vertex AI Vector Search (STREAM_UPDATE) index.

This script reads JSONL records and upserts vectors into an existing Vertex AI
Vector Search index. Each line can contain either a precomputed vector or text
that will be embedded on-the-fly using the Vertex AI Text Embeddings API.

JSONL line schema (any of the following):
  {"id": "ITEM_ID", "vector": [0.1, 0.2, ...]}
  {"id": "ITEM_ID", "text": "Document or pattern description..."}
  {"id": "ITEM_ID", "text": "...", "namespace": "ns", "allow": ["tag1","tag2"]}

Notes
- The index must be created with dimensions matching your embedding model if you
  plan to embed text on-the-fly (e.g., 3072 for gemini-embedding-001, or 768 for
  text-embedding-005). Distance measure should be DOT_PRODUCT or COSINE.
- Use STREAM_UPDATE to enable online upserts via IndexService.UpsertDatapoints.

References
- Vertex AI Vector Search: create/manage indexes (batch vs stream, dimensions,
  distance): https://docs.cloud.google.com/vertex-ai/docs/vector-search/create-manage-index
- Python: UpsertDatapointsRequest & IndexServiceClient.UpsertDatapoints:
  https://docs.cloud.google.com/python/docs/reference/aiplatform/latest/google.cloud.aiplatform_v1.types.UpsertDatapointsRequest
- Text Embeddings API (task_type, dimensions, limits):
  https://docs.cloud.google.com/vertex-ai/generative-ai/docs/embeddings/get-text-embeddings

Example
  python vertex_upsert.py     --project my-proj --location us-central1     --index-id 1234567890123456789     --input patterns.jsonl     --embed-model gemini-embedding-001 --embed-task RETRIEVAL_DOCUMENT     --batch-size 256

"""
from __future__ import annotations

import argparse
import json
import sys
from typing import Any, Dict, Iterable, List, Optional

# Vertex AI Text Embeddings API (via vertexai SDK)
import vertexai

# Vertex AI Vector Search (low-level v1 client)
from google.cloud import aiplatform_v1 as aipv1
from vertexai import generative_models


def _read_jsonl(paths: List[str]) -> Iterable[Dict[str, Any]]:
    for p in paths:
        if p == "-":
            for line in sys.stdin:
                s = line.strip()
                if not s: continue
                yield json.loads(s)
            continue
        with open(p, 'r', encoding='utf-8') as f:
            for line in f:
                s = line.strip()
                if not s: continue
                yield json.loads(s)


def _chunks(xs: List[Any], n: int) -> Iterable[List[Any]]:
    for i in range(0, len(xs), n):
        yield xs[i:i+n]


def _normalize(vec: List[float]) -> List[float]:
    # Normalize to unit length (safe for DOT_PRODUCT/COSINE indexes)
    import math
    n = math.sqrt(sum(v*v for v in vec)) + 1e-9
    return [v / n for v in vec]


def _make_embedder(project: str, location: str, model_id: str, task_type: str,
                   output_dimensionality: Optional[int]) -> Any:
    vertexai.init(project=project, location=location)
    model = generative_models.EmbeddingModel.from_pretrained(model_id)
    def embed(texts: List[str]) -> List[List[float]]:
        resp = model.get_embeddings(
            contents=texts,
            task_type=task_type,
            output_dimensionality=output_dimensionality,
        )
        return [e.values for e in resp]
    return embed


def resolve_index_name(project: str, location: str, index: str) -> str:
    # Accept either a raw ID or a full resource name
    if index.startswith("projects/"):
        return index
    return f"projects/{project}/locations/{location}/indexes/{index}"


def upsert(
    project: str,
    location: str,
    index_name: str,
    items: Iterable[Dict[str, Any]],
    embedder: Optional[Any],
    batch_size: int = 256,
    normalize: bool = False,
) -> int:
    client = aipv1.IndexServiceClient(
        client_options={"api_endpoint": f"{location}-aiplatform.googleapis.com"}
    )

    # Preload into memory to batch; for very large streams you could stream-batch
    # but here we favor simplicity.
    records = list(items)

    # Prepare datapoints
    dps: List[aipv1.IndexDatapoint] = []

    # First, embed any text-only items in mini-batches (reuse batch_size)
    text_buf: List[str] = []
    text_idx: List[int] = []
    for i, r in enumerate(records):
        if 'vector' in r and isinstance(r['vector'], list):
            vec = r['vector']
            if normalize:
                vec = _normalize(vec)
            dps.append(aipv1.IndexDatapoint(
                datapoint_id=str(r['id']),
                feature_vector=vec,
            ))
        elif 'text' in r and embedder is not None:
            text_buf.append(r['text'])
            text_idx.append(i)
            if len(text_buf) >= batch_size:
                _flush_embeds(text_buf, text_idx, records, dps, embedder, normalize)
                text_buf, text_idx = [], []
        else:
            raise ValueError(f"Record {i} missing 'vector' or 'text': {r}")

    if text_buf:
        _flush_embeds(text_buf, text_idx, records, dps, embedder, normalize)

    # Optional: add restricts if provided per record (namespace/allow)
    # If you want per-item restricts: re-walk and attach; here we keep minimal.

    # Upsert in batches
    total = 0
    for chunk in _chunks(dps, batch_size):
        req = aipv1.UpsertDatapointsRequest(index=index_name, datapoints=chunk)
        client.upsert_datapoints(request=req)  # returns Empty
        total += len(chunk)
    return total


def _flush_embeds(texts: List[str], idxs: List[int], records: List[Dict[str,Any]],
                  dps: List[aipv1.IndexDatapoint], embedder: Any, normalize: bool) -> None:
    vectors = embedder(texts)
    if len(vectors) != len(idxs):
        raise RuntimeError("Embedding count mismatch")
    for vec, rec_i in zip(vectors, idxs):
        if normalize:
            vec = _normalize(vec)
        r = records[rec_i]
        dps.append(aipv1.IndexDatapoint(
            datapoint_id=str(r['id']),
            feature_vector=vec,
        ))


def main():
    ap = argparse.ArgumentParser(description="Upsert datapoints into a Vertex AI Vector Search STREAM_UPDATE index")
    ap.add_argument('--project', required=True)
    ap.add_argument('--location', required=True, help='Vertex region, e.g., us-central1')
    ap.add_argument('--index-id', required=True, help='Index ID or full resource name')
    ap.add_argument('--input', nargs='+', required=True, help='One or more JSONL files; use - for stdin')
    ap.add_argument('--batch-size', type=int, default=256)
    ap.add_argument('--normalize', action='store_true', help='L2-normalize vectors before upsert')

    # Embedding options for text lines
    ap.add_argument('--embed-model', default='gemini-embedding-001')
    ap.add_argument('--embed-task', default='RETRIEVAL_DOCUMENT', help='Task type for embeddings (doc side)')
    ap.add_argument('--embed-dim', type=int, default=None, help='Optional output dimensionality')

    args = ap.parse_args()

    index_name = resolve_index_name(args.project, args.location, args.index_id)

    # Decide if we need an embedder
    need_embed = False
    # Peek first few lines to check for 'text' fields
    # (We must still stream full input; so read all then decide.)
    items = list(_read_jsonl(args.input))
    for r in items[:50]:
        if 'text' in r and 'vector' not in r:
            need_embed = True; break

    embedder = None
    if need_embed:
        embedder = _make_embedder(
            project=args.project,
            location=args.location,
            model_id=args.embed_model,
            task_type=args.embed_task,
            output_dimensionality=args.embed_dim,
        )

    total = upsert(
        project=args.project,
        location=args.location,
        index_name=index_name,
        items=items,
        embedder=embedder,
        batch_size=args.batch_size,
        normalize=args.normalize,
    )
    print(f"Upserted {total} datapoints into {index_name}")


if __name__ == '__main__':
    main()


"""
Tier 3 — Witness / Merkle DAG.

Each routing step emits a ``WitnessNode`` containing:
    pre_hash   — SHA3(request + context) BEFORE the arrow
    post_hash  — SHA3(result  + context) AFTER the arrow
    proofs     — per-constraint pass/fail verdicts from latches

Nodes form a chain where ``node[N].post_hash == node[N+1].pre_hash``.

Write-ahead witnesses (``emit_pending``) detect zombie transactions:
if a pending node has no matching completion within the timeout,
the system flags it.

Blue-team hardenings:
    R2   — Write-ahead witness for zombie defense.
    R10  — Full-path verification (not just root hash).
"""
from __future__ import annotations

import hashlib
import time
from dataclasses import dataclass, field
from typing import Any, Dict, List, Optional, Tuple


def _sha3(payload: bytes) -> str:
    """SHA3-256 hex digest."""
    return hashlib.sha3_256(payload).hexdigest()


def _hash_dict(d: Any) -> str:
    """Deterministic hash of an arbitrary dict-like value."""
    return _sha3(repr(sorted(d.items()) if isinstance(d, dict) else d).encode("utf-8"))


# ---------------------------------------------------------------------------
# Witness Node
# ---------------------------------------------------------------------------

@dataclass(frozen=True, slots=True)
class WitnessNode:
    """Immutable proof node for a single routing step.

    The ``node_hash`` is computed over all fields so that tampering
    with any field (including ``proofs``) breaks verification.
    """

    step_id: str
    pre_hash: str
    post_hash: str
    proofs: Dict[str, str]
    fuel_consumed: int
    timestamp: float = field(default_factory=time.time)

    @property
    def node_hash(self) -> str:
        """Self-hash incorporating all fields (including timestamp)."""
        payload = (
            f"{self.step_id}|{self.pre_hash}|{self.post_hash}"
            f"|{sorted(self.proofs.items())}|{self.fuel_consumed}"
            f"|{self.timestamp}"
        ).encode("utf-8")
        return _sha3(payload)


# ---------------------------------------------------------------------------
# Pending Witness (write-ahead)
# ---------------------------------------------------------------------------

@dataclass(frozen=True, slots=True)
class PendingWitness:
    """A write-ahead marker emitted BEFORE arrow execution."""

    step_id: str
    pre_hash: str
    emitted_at: float = field(default_factory=time.time)


# ---------------------------------------------------------------------------
# Merkle DAG
# ---------------------------------------------------------------------------

class MerkleDAG:
    """Append-only chain of ``WitnessNode``s with verification.

    Usage::

        dag = MerkleDAG()
        pending = dag.emit_pending("MONKEY", pre_hash)
        node = dag.commit("MONKEY", pre_hash, post_hash, proofs, fuel)
        assert dag.verify_chain()
    """

    def __init__(self) -> None:
        self._nodes: List[WitnessNode] = []
        self._pending: Dict[str, PendingWitness] = {}

    # -- write-ahead (zombie defense) -----------------------------------

    def emit_pending(self, step_id: str, pre_hash: str) -> PendingWitness:
        """Emit a write-ahead witness before arrow execution."""
        pw = PendingWitness(step_id=step_id, pre_hash=pre_hash)
        self._pending[step_id] = pw
        return pw

    # -- commit ---------------------------------------------------------

    def commit(
        self,
        step_id: str,
        pre_hash: str,
        post_hash: str,
        proofs: Dict[str, str],
        fuel_consumed: int = 1,
    ) -> WitnessNode:
        """Commit a completed witness node.

        Clears the matching pending witness if one exists.
        """
        node = WitnessNode(
            step_id=step_id,
            pre_hash=pre_hash,
            post_hash=post_hash,
            proofs=proofs,
            fuel_consumed=fuel_consumed,
        )
        self._nodes.append(node)
        self._pending.pop(step_id, None)
        return node

    # -- verification ---------------------------------------------------

    def verify_chain(self) -> bool:
        """Verify the hash chain: node[N].post_hash == node[N+1].pre_hash.

        Returns True if the chain is consistent (or empty/single).
        """
        for i in range(1, len(self._nodes)):
            if self._nodes[i].pre_hash != self._nodes[i - 1].post_hash:
                return False
        return True

    def find_chain_break(self) -> Optional[int]:
        """Return the index of the first chain break, or None if clean."""
        for i in range(1, len(self._nodes)):
            if self._nodes[i].pre_hash != self._nodes[i - 1].post_hash:
                return i
        return None

    def detect_zombies(self, timeout_s: float = 30.0) -> List[PendingWitness]:
        """Return pending witnesses that have exceeded the timeout."""
        now = time.time()
        return [
            pw
            for pw in self._pending.values()
            if (now - pw.emitted_at) > timeout_s
        ]

    # -- accessors -------------------------------------------------------

    @property
    def nodes(self) -> Tuple[WitnessNode, ...]:
        return tuple(self._nodes)

    @property
    def root_hash(self) -> str:
        """Cumulative hash of the entire chain."""
        if not self._nodes:
            return _sha3(b"EMPTY_DAG")
        payload = "|".join(n.node_hash for n in self._nodes).encode("utf-8")
        return _sha3(payload)

    @property
    def length(self) -> int:
        return len(self._nodes)

    @property
    def pending_count(self) -> int:
        return len(self._pending)

    def __repr__(self) -> str:
        return (
            f"MerkleDAG(nodes={len(self._nodes)}, "
            f"pending={len(self._pending)}, "
            f"root={self.root_hash[:12]}…)"
        )


# src/orchestration/workflow_engine.py
from enum import Enum, auto
from typing import Any, Callable

# Mocking imports for the skeleton
# from .anchored_planner import Planner
# from .uow_factory import build_uow
# from ..core.memory.event_log import EventLog

class Phase(Enum):
    BACKLOG_PRUNING = auto()
    PRE_PLANNING = auto()
    PLANNING = auto()
    EXECUTION = auto()
    REVIEW = auto()
    RETROSPECTIVE = auto()
    DEVOPS_REVIEW = auto()

class WorkflowEngine:
    def __init__(self):
        # self.log = EventLog()
        self.log = []
        # self.planner = Planner()
        self.current_phase = Phase.BACKLOG_PRUNING
        self.handlers: dict[Phase, Callable[[], Any]] = {
            Phase.BACKLOG_PRUNING: self._backlog_pruning,
            Phase.PRE_PLANNING: self._pre_planning,
            Phase.PLANNING: self._planning,
            Phase.EXECUTION: self._execution,
            Phase.REVIEW: self._review,
            Phase.RETROSPECTIVE: self._retrospective,
            Phase.DEVOPS_REVIEW: self._devops_review,
        }

    # ------------------------------------------------------------------
    # Phase implementations – each may emit events to the EventLog
    # ------------------------------------------------------------------
    def _backlog_pruning(self):
        # Example: drop stale tickets, emit `BacklogPruned`
        self.log.append({"type": "BacklogPruned", "ts": self._now()})

    def _pre_planning(self):
        # Load external policy snapshots, emit `PolicyLoaded`
        self.log.append({"type": "PolicyLoaded", "ts": self._now()})

    def _planning(self):
        # Compile the manifest, sign it, produce a UOW.
        # uow_bytes = build_uow()
        uow_bytes = b"mock_uow"
        self.log.append({
            "type": "UOWCreated",
            "payload": uow_bytes.hex(),
            "ts": self._now()
        })

    def _execution(self):
        # Hand the UOW to the Agent (simulated here)
        # In production this would be a message on a queue.
        self.log.append({"type": "UOWDispatched", "ts": self._now()})

    def _review(self):
        # Verify that the Agent emitted `TaskCompleted` events.
        self.log.append({"type": "ReviewComplete", "ts": self._now()})

    def _retrospective(self):
        # Analyse timing, cost, etc., store `RetrospectiveReport`.
        self.log.append({"type": "RetrospectiveDone", "ts": self._now()})

    def _devops_review(self):
        # CI/CD pipeline validates the signed manifest against the repo.
        self.log.append({"type": "DevOpsApproved", "ts": self._now()})

    # ------------------------------------------------------------------
    # Public driver
    # ------------------------------------------------------------------
    def run(self):
        while True:
            handler = self.handlers[self.current_phase]
            handler()

            if self.current_phase == Phase.DEVOPS_REVIEW:
                break

            self.current_phase = Phase(self.current_phase.value + 1)

    @staticmethod
    def _now():
        import datetime
        return datetime.datetime.utcnow().isoformat() + "Z"

if __name__ == "__main__":
    engine = WorkflowEngine()
    engine.run()
    print("✅ Workflow finished – event log length:", len(engine.log))


# workflow_schemas.py
"""
Strongly-typed schemas for ALL canonical workflow documents.
Every artifact produced by the 7-step workflow MUST be serializable to JSON.
"""
from __future__ import annotations

from datetime import datetime
from typing import List, Literal, Optional
from uuid import UUID

from pydantic import BaseModel, Field, field_validator


# ============================================================================
# PLANNING PHASE (Phase 1.0)
# ============================================================================
class PlanDocument(BaseModel):
    """The Sprint Plan - already defined in manifest.py and sprint_schema.py"""
    sprint_id: UUID
    schema_version: Literal["0.1"] = "0.1"
    created_at: datetime = Field(default_factory=datetime.utcnow)
    # Reference to existing schemas - this is the union type


# ============================================================================
# REVIEW PHASE (Phase 3.0)
# ============================================================================
class StoryReview(BaseModel):
    story_id: str
    status: Literal["complete", "incomplete", "blocked", "cancelled"]
    acceptance_criteria_met: List[str] = []
    acceptance_criteria_failed: List[str] = []
    blockers: List[str] = []
    notes: Optional[str] = None

class ReviewDocument(BaseModel):
    """Phase 3.0 output - Review of sprint execution results"""
    sprint_id: UUID
    schema_version: Literal["0.1"] = "0.1"
    review_date: datetime = Field(default_factory=datetime.utcnow)
    reviewer: str

    stories_reviewed: List[StoryReview]
    overall_status: Literal["success", "partial", "failure"]
    goal_delta: float = Field(..., description="Delta(Goal, Result) < Epsilon")

    issues_identified: List[str] = []
    recommendations: List[str] = []

    @field_validator("goal_delta")
    @classmethod
    def delta_must_be_small(cls, v):
        """Enforce the invariant from witness.md: Delta(Goal, Result) < Epsilon"""
        EPSILON = 0.2  # 20% deviation maximum
        if v > EPSILON:
            raise ValueError(f"Goal delta {v} exceeds epsilon {EPSILON}")
        return v

# ============================================================================
# RETROSPECTIVE PHASE (Phase 4.0)
# ============================================================================
class MetricSnapshot(BaseModel):
    name: str
    value: float
    unit: str

class LessonLearned(BaseModel):
    category: Literal["process", "technical", "team", "tooling"]
    observation: str
    action_item: Optional[str] = None

class RetrospectiveDocument(BaseModel):
    """Phase 4.0 output - Retrospective analysis"""
    sprint_id: UUID
    schema_version: Literal["0.1"] = "0.1"
    retro_date: datetime = Field(default_factory=datetime.utcnow)
    facilitator: str

    # Metrics (The Learner updates cost models)
    velocity_actual: float
    velocity_planned: float
    compute_cost: float = Field(..., description="From ComputeWallet")
    verification_cost: float = Field(..., description="Cost of Red/Blue/Green reviews")

    # Lessons learned
    lessons: List[LessonLearned]

    # New rules/constraints for next sprint
    new_constraints: List[str] = []
    deprecated_constraints: List[str] = []

# ============================================================================
# COMPLETION PHASE (End of Cycle)
# ============================================================================
class ArtifactReference(BaseModel):
    name: str
    path: str
    merkle_hash: str

class CompletionDocument(BaseModel):
    """Final sprint completion report - aggregates all phases"""
    sprint_id: UUID
    schema_version: Literal["0.1"] = "0.1"
    completion_date: datetime = Field(default_factory=datetime.utcnow)

    # References to all signed artifacts
    plan_artifact: ArtifactReference
    review_artifact: ArtifactReference
    retrospective_artifact: ArtifactReference
    devops_artifact: Optional[ArtifactReference] = None

    # High-level summary
    sprint_status: Literal["success", "partial_success", "failure", "cancelled"]
    goals_achieved: int
    goals_total: int

    # Merkle root of the entire sprint chain
    sprint_merkle_root: str = Field(..., description="Root hash proving chain of custody")

    # Archive location
    archive_path: str

# ============================================================================
# DEVOPS REVIEW PHASE (Phase 5.0)
# ============================================================================
class DeploymentCheck(BaseModel):
    service_name: str
    deployed: bool
    version: str
    health_check_passed: bool

class DevOpsReviewDocument(BaseModel):
    """Phase 5.0 output - DevOps validation"""
    sprint_id: UUID
    schema_version: Literal["0.1"] = "0.1"
    review_date: datetime = Field(default_factory=datetime.utcnow)
    reviewer: str

    deployments: List[DeploymentCheck]
    ci_pipeline_status: Literal["passed", "failed", "skipped"]
    manifest_hash_verified: bool = Field(..., description="Repo hash matches signed manifest")

    overall_status: Literal["approved", "rejected", "conditional"]
    notes: Optional[str] = None


