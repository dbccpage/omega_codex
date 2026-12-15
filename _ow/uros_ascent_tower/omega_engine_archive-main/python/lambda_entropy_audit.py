"""
--- yaml
title: lambda_entropy_audit
file_name: lambda_entropy_audit.py
file_location: ~/anomalon/anomalon_kernel/application/services/verification/lambda_entropy_audit.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Lambda Entropy Auditor — ecosystem hygiene over Λ1–Λ420.

Uses Meta-6 concepts:
- ΛMETA6-1  Field-of-Fields Kernel
- ΛMETA6-6  Meta-Field-Compression

Goal: detect redundancy, dissonance, and dead kernels across the Lambda universe.
Designed for ecosystem_hygiene workflow and Sprint 131+.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any


@dataclass
class LambdaEntropyRecord:
    """Per-Lambda entropy and redundancy record."""

    lambda_id: str
    redundancy_score: float
    overlap_with: list[str]
    usage_frequency: float
    is_candidate_for_merge: bool


@dataclass
class LambdaEntropySummary:
    """Summary of a full Lambda entropy audit."""

    records: list[LambdaEntropyRecord]
    high_entropy_lambdas: list[str]
    merge_clusters: list[list[str]]
    notes: list[str]

    def to_dict(self) -> dict[str, Any]:
        """Driver-friendly dict: high_entropy_lambdas + merge_recommendations (Meta-6 clusters)."""
        return {
            "high_entropy_lambdas": self.high_entropy_lambdas,
            "merge_recommendations": self.merge_clusters,
        }


def _stub_meta6_inspect_universe(
    lambda_metadata: dict[str, dict[str, Any]],
) -> dict[str, Any]:
    """Stub when no Meta6 client: return empty clusters and zero redundancy."""
    return {
        "clusters": [],
        "redundancy_scores": dict.fromkeys(lambda_metadata, 0.0),
    }


class LambdaEntropyAuditor:
    """
    Lambda Entropy Auditor.

    Uses Meta-6 Field-of-Fields and Meta-Field-Compression to view the Lambda
    universe as a field-of-fields and detect redundant / high-entropy kernels.
    """

    def __init__(self, meta6_client: Any = None) -> None:
        """
        meta6_client: abstraction over Meta-6. Should expose:
            inspect_lambda_universe(lambda_metadata=...) -> dict
        with keys e.g. "clusters", "redundancy_scores". If None, uses stub.
        """
        self.meta6 = meta6_client

    def audit(
        self,
        lambda_metadata: dict[str, dict[str, Any]],
    ) -> LambdaEntropySummary:
        """
        Run entropy audit over the Lambda universe.

        lambda_metadata: mapping
            {"Λ1": {"domains": [...], "usage_count": int, "neighbors": [...]}, ...}
        """
        records: list[LambdaEntropyRecord] = []

        if self.meta6 is not None and hasattr(self.meta6, "inspect_lambda_universe"):
            meta6_view = self.meta6.inspect_lambda_universe(lambda_metadata=lambda_metadata)
        else:
            meta6_view = _stub_meta6_inspect_universe(lambda_metadata)

        # Accept both "redundancy" and "redundancy_scores" from Meta-6
        redundancy_scores = meta6_view.get("redundancy_scores") or meta6_view.get("redundancy", {})
        clusters = meta6_view.get("clusters", [])

        lambda_to_cluster: dict[str, list[str]] = {}
        for cluster in clusters:
            for lid in cluster:
                lambda_to_cluster.setdefault(lid, []).extend([x for x in cluster if x != lid])

        high_entropy_lambdas: list[str] = []
        merge_clusters: list[list[str]] = []

        for lid, meta in lambda_metadata.items():
            usage = float(meta.get("usage_count", 0))
            redundancy = float(redundancy_scores.get(lid, 0.0))
            overlap = lambda_to_cluster.get(lid, [])

            is_candidate_for_merge = redundancy > 0.7 and usage < 0.3
            if redundancy > 0.7:
                high_entropy_lambdas.append(lid)

            records.append(
                LambdaEntropyRecord(
                    lambda_id=lid,
                    redundancy_score=redundancy,
                    overlap_with=overlap,
                    usage_frequency=usage,
                    is_candidate_for_merge=is_candidate_for_merge,
                )
            )

        for cluster in clusters:
            candidates = [lid for lid in cluster if lid in high_entropy_lambdas]
            if len(candidates) > 1:
                merge_clusters.append(candidates)

        notes: list[str] = []
        if high_entropy_lambdas:
            notes.append("High-entropy / redundant Lambdas detected; consider Meta-Field-Compression.")
        if merge_clusters:
            notes.append("Merge clusters identified; candidate groups for consolidation.")

        return LambdaEntropySummary(
            records=records,
            high_entropy_lambdas=high_entropy_lambdas,
            merge_clusters=merge_clusters,
            notes=notes,
        )
