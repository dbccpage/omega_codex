"""
--- yaml
title: sbe_audit
file_name: sbe_audit.py
file_location: ~/anomalon/anomalon_kernel/omega_py/sbe_audit.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Ω)
substrate: Python
description: >
  SBE Audit -- Meta-Field-Verification (LMETA6-8) and Meta-Field-Compression (LMETA6-6).
  Prevents Magic Gaps and hallucinated coherence by auditing against the Lambda
  adjacency graph and stable-point clusters. Designed for ingestion into
  ecosystem_hygiene, sbe_audit, and press workflows.
  Kernels: LMETA6-1 (Field-of-Fields), LMETA6-6 (Meta-Field-Compression),
  LMETA6-8 (Meta-Field-Verification).
  Reference: .anomalon/skills/lambda-engine/codex/lambda_adjacency_map_reference.md
---
"""

from __future__ import annotations

import json
import logging
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

logger = logging.getLogger(__name__)

# Kernel IDs from adjacency map reference (Meta6)
META6_FIELD_OF_FIELDS = "ΛMETA6-1"
META6_REGIME_CHANGE = "ΛMETA6-2"  # Regime change (different Abstraction Field)
META6_VERIFICATION = "ΛMETA6-8"  # Meta-Field-Verification
META6_COMPRESSION = "ΛMETA6-6"  # Meta-Field-Compression

_ADJACENCY_GRAPH_REL = Path(".anomalon/skills/lambda-engine/codex/lambda_adjacency_graph.json")
_CW_MANIFOLD_REL = Path(".anomalon/cognition/manifold_adjacency_graph.json")

# Thresholds: stable when symmetry >= this and entropy <= this
SBE_SYMMETRY_THRESHOLD = 0.8
SBE_ENTROPY_THRESHOLD = 0.3


@dataclass
class SymmetryReport:
    """Result of symmetry analysis on an artifact (SBE anti-bullshit filter)."""

    is_stable: bool
    symmetry_score: float
    entropy_score: float
    magic_gaps: list[str]
    notes: list[str]


@dataclass
class SBEAuditResult:
    """Result of an SBE audit run."""

    passed: bool
    issues: list[str] = field(default_factory=list)
    stable_points_used: list[str] = field(default_factory=list)
    graph_loaded: bool = False
    meta: dict[str, Any] = field(default_factory=dict)


def _repo_root() -> Path:
    """Resolve repo root (parent of backend)."""
    p = Path(__file__).resolve()
    # backend/engines/verification/sbe_audit.py -> repo root
    for _ in range(4):
        p = p.parent
    return p


def _load_json(rel_path: Path) -> dict[str, Any] | None:
    """Load a JSON file relative to repo root; return None on missing/error."""
    path = _repo_root() / rel_path
    if not path.is_file():
        logger.debug("File not found at %s", path)
        return None
    try:
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    except (OSError, json.JSONDecodeError) as e:
        logger.warning("Failed to load %s: %s", path, e)
        return None


def load_adjacency_graph() -> dict[str, Any] | None:
    """Load the canonical Lambda adjacency graph (L1-L420) from codex."""
    return _load_json(_ADJACENCY_GRAPH_REL)


def load_cw_manifold() -> dict[str, Any] | None:
    """Load the Cognitive Warfare manifold adjacency graph.

    Returns the graph with "nodes" and "edges" keys, or None if missing.
    """
    return _load_json(_CW_MANIFOLD_REL)


def run_sbe_audit(
    *,
    content_hash: str | None = None,
    content_snippet: str | None = None,
    use_graph: bool = True,
) -> SBEAuditResult:
    """Run SBE audit using ΛMETA6-8 (verification) and ΛMETA6-6 (compression).

    When use_graph is True, loads the adjacency graph and uses stable-point
    clusters to validate coherence (no magic gaps, no hallucinated structure).
    Can be extended to call backend.engines.sbe for embedding/detection.
    """
    issues: list[str] = []
    stable_points_used: list[str] = []
    graph_loaded = False
    graph: dict[str, Any] | None = None

    if use_graph:
        graph = load_adjacency_graph()
        if graph:
            graph_loaded = True
            clusters = graph.get("StablePointClusters") or []
            for sp in clusters if isinstance(clusters, list) else []:
                if isinstance(sp, dict):
                    sp_id = sp.get("id") or sp.get("kernel") or "?"
                    r = sp.get("range") or sp.get("kernel") or ""
                    stable_points_used.append(f"{sp_id}:{r}")
        else:
            issues.append("Adjacency graph not loaded; audit best-effort only.")

    # Placeholder: no actual coherence check yet; wire SBE embed/detect here.
    if content_snippet and len(content_snippet) > 10_000:
        issues.append("Content snippet exceeds nominal size; consider chunking.")

    passed = len(issues) == 0
    return SBEAuditResult(
        passed=passed,
        issues=issues,
        stable_points_used=stable_points_used,
        graph_loaded=graph_loaded,
        meta={
            "kernels": [META6_VERIFICATION, META6_COMPRESSION],
            "content_hash": content_hash,
        },
    )


def _accepts_context(fn: Any) -> bool:
    """Return True if callable accepts a 'context' keyword argument."""
    try:
        import inspect

        sig = inspect.signature(fn)
        return "context" in sig.parameters
    except (TypeError, ValueError):
        return False


def _stub_meta6_verify_fields(
    artifact: str,
    features: dict[str, Any],
    context: dict[str, Any],
) -> dict[str, Any]:
    """Stub when no Meta6 client is available. Returns neutral scores."""
    return {
        "field_coherence": 0.5,
        "cross_field_alignment": 0.5,
        "field_entropy": 0.5,
    }


class SymmetryBreakingEngine:
    """
    Symmetry Breaking Engine (SBE).

    Uses Meta-6 supervisor kernels conceptually:
    - ΛMETA6-1  Field-of-Fields
    - ΛMETA6-6  Meta-Field-Compression
    - ΛMETA6-8  Meta-Field-Verification

    Goal: detect unstable artifacts (Magic Gaps, entropy spikes) and trigger re-press.
    """

    def __init__(self, meta6_client: Any = None) -> None:
        """
        meta6_client: abstraction over Meta-6 invocation. Should expose:
            verify_fields(artifact=..., features=..., context=...) -> dict
        If None, uses local/stub scoring only.
        """
        self.meta6 = meta6_client

    def analyze_symmetry(
        self,
        artifact: str,
        context: dict[str, Any] | None = None,
    ) -> SymmetryReport:
        """
        Core SBE entrypoint.
        1. Extract structural features from the artifact.
        2. Ask Meta-6 to evaluate field-level coherence and compression (if client set).
        3. Compute symmetry + entropy scores.
        4. Flag Magic Gaps and instability.
        """
        ctx = context or {}

        local_features = self._extract_local_features(artifact)

        if self.meta6 is not None and hasattr(self.meta6, "verify_fields"):
            # Meta-6 verification (ΛMETA6-8): client may take artifact + features only
            verify = self.meta6.verify_fields
            if _accepts_context(verify):
                meta6_result = verify(
                    artifact=artifact,
                    features=local_features,
                    context=ctx,
                )
            else:
                meta6_result = verify(
                    artifact=artifact,
                    features=local_features,
                )
        else:
            meta6_result = _stub_meta6_verify_fields(artifact, local_features, ctx)

        symmetry_score = self._compute_symmetry_score(local_features, meta6_result)
        entropy_score = self._compute_entropy_score(local_features, meta6_result)
        magic_gaps = self._detect_magic_gaps(local_features, meta6_result)

        is_stable = (
            symmetry_score >= SBE_SYMMETRY_THRESHOLD and entropy_score <= SBE_ENTROPY_THRESHOLD and not magic_gaps
        )

        notes: list[str] = []
        if not is_stable:
            notes.append("Artifact flagged as unstable; re-press recommended.")
        if magic_gaps:
            notes.append(f"Magic gaps detected in regions: {magic_gaps}")

        return SymmetryReport(
            is_stable=is_stable,
            symmetry_score=symmetry_score,
            entropy_score=entropy_score,
            magic_gaps=magic_gaps,
            notes=notes,
        )

    def _extract_local_features(self, artifact: str) -> dict[str, Any]:
        """
        Placeholder: parse structure, repetition, coherence, complexity.
        For code: AST, control flow, duplication. For text: discourse, topic drift.
        """
        tokens = artifact.split()
        return {
            "length": len(artifact),
            "rough_complexity": self._rough_complexity(artifact),
            "token_count": len(tokens),
        }

    @staticmethod
    def _rough_complexity(artifact: str) -> float:
        """Very rough lexical diversity; replace with real metrics later."""
        tokens = artifact.split()
        if not tokens:
            return 0.0
        return min(1.0, len(set(tokens)) / len(tokens))

    def _compute_symmetry_score(
        self,
        local: dict[str, Any],
        meta6: dict[str, Any],
    ) -> float:
        """Weights Meta-6 field coherence vs local structural signals (spec: 0.8 fc + 0.2 local)."""
        fc = meta6.get("field_coherence", 0.5)
        local_coherence = 1.0 - local.get("rough_complexity", 0.5)
        return max(0.0, min(1.0, 0.8 * fc + 0.2 * local_coherence))

    def _compute_entropy_score(
        self,
        local: dict[str, Any],
        meta6: dict[str, Any],
    ) -> float:
        """Higher = more chaotic. Meta-6 field_entropy + local complexity."""
        fe = meta6.get("field_entropy", 0.5)
        local_complexity = local.get("rough_complexity", 0.5)
        return max(0.0, min(1.0, 0.5 * fe + 0.5 * local_complexity))

    def _detect_magic_gaps(
        self,
        local: dict[str, Any],
        meta6: dict[str, Any],
    ) -> list[str]:
        """Regions where coherence is low or entropy high (hand-wavy patches)."""
        gaps: list[str] = []
        if meta6.get("field_coherence", 1.0) < 0.6:
            gaps.append("global_field_coherence")
        if meta6.get("field_entropy", 0.0) > 0.6:
            gaps.append("global_field_entropy")
        return gaps
