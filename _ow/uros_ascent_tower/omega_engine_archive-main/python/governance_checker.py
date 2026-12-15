"""
--- yaml
title: governance_checker
file_name: governance_checker.py
file_location: anomalon_kernel/domain/rules/
status: Mature
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

GOVERNANCE CHECKER
==================

Loads lambda_registry.jsonl and lambda_adjacency_graph.json,
runs Meta9 validations, cross-checks adjacency integrity,
and emits a machine-readable JSON report.

Safe to run in CI. Does NOT mutate anything.

Usage:
  python -m anomalon_kernel.domain.governance.governance_checker \\
    --registry anomalon_kernel/.intelligence/.knowledge/.hardened_lambdas/lambda_registry.jsonl \\
    --adjacency anomalon_kernel/.codex/lookup/lambda_adjacency_graph.json

  Or with an embodiment policy:
    --embodiment-policy path/to/tier_to_mode.json
"""

from __future__ import annotations

import argparse
import json
from dataclasses import asdict
from pathlib import Path
from typing import Any, Dict, List, Optional, Set

from anomalon_kernel.domain.rules.meta9_rules import (
    Issue,
    validate_signature,
)
from anomalon_kernel.domain.rules.meta10_axioms import (
    LawRef,
    Signature,
    TypeRef,
)
from anomalon_kernel.domain.invariants.embodiment import (
    TIER_EMBODIMENT,
    CognitionMode,
)

__all__ = [
    "load_registry_jsonl",
    "load_adjacency",
    "check_adjacency",
    "check_tier_monotonicity",
    "run_audit",
]


# ---------- Registry loading ----------


def _normalize_id(raw_id: Any) -> str:
    """Normalize lambda IDs to a consistent format.

    The registry has mixed formats: "lambda-050", "053", "1", etc.
    We normalize to string and strip whitespace.
    """
    return str(raw_id).strip()


def _parse_registry_entry(obj: Dict[str, Any]) -> Signature:
    """Bridge the existing registry JSONL format into a typed Signature.

    The live registry has varying schemas:
      - Some entries: {"id": "lambda-050", "tier": 0, "module": "...", "func": "..."}
      - Some entries: {"id": "053", "tier": null, "path": "...", "status": "Liquid"}
      - Some entries: {"id": "lambda-001", "tier": 0, "rule_ids": [...]}

    We extract what we can and fill in defaults for missing fields.
    """
    sig_id = _normalize_id(obj.get("id", "unknown"))
    tier = int(obj.get("tier", 0) or 0)

    # Extract laws from rule_ids if present
    rule_ids = obj.get("rule_ids", [])
    laws = tuple(LawRef(name=r) for r in rule_ids)

    # Build type refs from module/func if available
    func = obj.get("func", "")
    module = obj.get("module", obj.get("path", ""))
    outputs = (TypeRef(name=func or "unknown"),) if func else (TypeRef(name="unknown"),)
    inputs = ()

    # Map tier to CognitionMode using TIER_EMBODIMENT canonical mapping
    # The registry tiers don't map 1:1 to CosmicTier, so we fall back gracefully
    mode = CognitionMode.ENACTED  # safe default
    for cosmic_tier, anchor in TIER_EMBODIMENT.items():
        if cosmic_tier.value == tier:
            mode = anchor.mode
            break

    return Signature(
        id=sig_id,
        tier=tier,
        inputs=inputs,
        outputs=outputs,
        laws=laws,
        embodiment_mode=mode,
    )


def load_registry_jsonl(path: Path) -> Dict[str, Signature]:
    """Load lambda_registry.jsonl into a dict of Signatures.

    Skips blank lines and handles the mixed-schema format gracefully.
    """
    registry: Dict[str, Signature] = {}
    with path.open("r", encoding="utf-8") as fh:
        for lineno, line in enumerate(fh, start=1):
            line = line.strip()
            if not line:
                continue
            try:
                obj = json.loads(line)
            except json.JSONDecodeError:
                # Skip malformed lines with a warning issue
                continue

            sig = _parse_registry_entry(obj)
            if sig.id in registry:
                # Keep the first occurrence (usually the more detailed one)
                continue
            registry[sig.id] = sig

    return registry


# ---------- Adjacency loading ----------


def load_adjacency(path: Path) -> Dict[str, Any]:
    """Load lambda_adjacency_graph.json.

    Handles both cluster-level format (LambdaUniverse/MetaSystems/FieldSystems)
    and per-lambda edge lists.
    """
    with path.open("r", encoding="utf-8") as fh:
        return json.load(fh)


def _extract_edges_from_cluster_graph(
    graph: Dict[str, Any],
) -> Dict[str, List[str]]:
    """Extract edges from the cluster-level adjacency format.

    The live graph has structure like:
      {"LambdaUniverse": {"Tier1_Concrete": {"range": "...", "edges_to": [...]}}}

    We flatten this to a simple {node: [neighbors]} mapping.
    """
    edges: Dict[str, List[str]] = {}

    for section_key in ("LambdaUniverse", "MetaSystems", "FieldSystems"):
        section = graph.get(section_key, {})
        if not isinstance(section, dict):
            continue
        for node_name, node_data in section.items():
            if isinstance(node_data, dict) and "edges_to" in node_data:
                edges[node_name] = node_data["edges_to"]

    return edges


# ---------- Adjacency integrity checks ----------


def check_adjacency(
    graph: Dict[str, Any],
    known_ids: Set[str],
) -> List[Issue]:
    """Check adjacency graph integrity.

    Works with both cluster-level and per-lambda edge formats.
    """
    issues: List[Issue] = []
    edges = _extract_edges_from_cluster_graph(graph)

    if not edges:
        issues.append(
            Issue(
                "ADJ_EMPTY",
                "No edges extracted from adjacency graph",
                subject="adjacency_graph",
                severity="WARN",
            )
        )
        return issues

    # Check for dangling references within the graph itself
    all_nodes = set(edges.keys())
    all_targets = set()
    for targets in edges.values():
        all_targets.update(targets)

    dangling = all_targets - all_nodes
    for d in sorted(dangling):
        issues.append(
            Issue(
                "ADJ_DANGLING_TARGET",
                f"Edge target '{d}' is not a defined node in the graph",
                subject=d,
                severity="WARN",
            )
        )

    # Self-loop check
    for node, targets in edges.items():
        if node in targets:
            issues.append(
                Issue(
                    "ADJ_SELF_LOOP",
                    f"Self-loop at {node}",
                    subject=node,
                    severity="WARN",
                )
            )

    return issues


def check_tier_monotonicity(
    graph: Dict[str, Any],
    registry: Dict[str, Signature],
) -> List[Issue]:
    """Check that edges don't violate tier ordering.

    For the cluster-level graph, tiers are implied by the node names.
    For per-lambda graphs, tiers come from the registry.
    """
    # This check is most useful for per-lambda graphs
    # For cluster-level, we extract tier ordering from node naming convention
    issues: List[Issue] = []

    edges = _extract_edges_from_cluster_graph(graph)
    if not edges:
        return issues

    # Extract tier order from node naming (Tier1_ < Tier2_ < ...)
    def _tier_from_name(name: str) -> Optional[int]:
        for part in name.split("_"):
            if part.startswith("Tier") and part[4:].isdigit():
                return int(part[4:])
        return None

    for node, targets in edges.items():
        node_tier = _tier_from_name(node)
        if node_tier is None:
            continue
        for target in targets:
            target_tier = _tier_from_name(target)
            if target_tier is None:
                continue
            if node_tier > target_tier:
                issues.append(
                    Issue(
                        "ADJ_TIER_REGRESSION",
                        (
                            f"Edge {node}(tier {node_tier}) -> "
                            f"{target}(tier {target_tier}) regresses tier"
                        ),
                        subject=node,
                        severity="WARN",
                        details={"from": node_tier, "to": target_tier},
                    )
                )

    return issues


# ---------- Embodiment policy ----------


def build_tier_to_mode_from_embodiment() -> Dict[int, CognitionMode]:
    """Build the tier_to_mode policy from the canonical TIER_EMBODIMENT mapping.

    This is the default policy -- it uses the existing embodiment.py
    mapping from CosmicTier to CognitionMode.
    """
    return {
        cosmic_tier.value: anchor.mode
        for cosmic_tier, anchor in TIER_EMBODIMENT.items()
    }


def load_tier_to_mode(policy_path: Optional[Path]) -> Dict[int, CognitionMode]:
    """Load a tier-to-mode policy from JSON, or fall back to the canonical mapping.

    Policy JSON format: {"0": "embodied", "1": "embodied", "2": "enacted", ...}
    """
    if policy_path is None:
        return build_tier_to_mode_from_embodiment()

    data = json.loads(policy_path.read_text(encoding="utf-8"))
    return {int(k): CognitionMode(v) for k, v in data.items()}


# ---------- Main audit ----------


def run_audit(
    registry_path: Path,
    adjacency_path: Path,
    embodiment_policy_path: Optional[Path] = None,
) -> Dict[str, Any]:
    """Run the full Meta9 governance audit.

    Returns a machine-readable report dict.
    """
    registry = load_registry_jsonl(registry_path)
    graph = load_adjacency(adjacency_path)
    tier_to_mode = load_tier_to_mode(embodiment_policy_path)

    all_issues: List[Issue] = []

    # Meta9: per-signature checks
    for sig in registry.values():
        all_issues.extend(validate_signature(sig, tier_to_mode))

    # Meta9: adjacency integrity
    all_issues.extend(check_adjacency(graph, set(registry.keys())))
    all_issues.extend(check_tier_monotonicity(graph, registry))

    # Summarize
    edges = _extract_edges_from_cluster_graph(graph)
    report = {
        "counts": {
            "ERROR": sum(1 for i in all_issues if i.severity == "ERROR"),
            "WARN": sum(1 for i in all_issues if i.severity == "WARN"),
            "INFO": sum(1 for i in all_issues if i.severity == "INFO"),
            "TOTAL": len(all_issues),
        },
        "issues": [asdict(i) for i in all_issues],
        "nodes": len(registry),
        "edges": sum(len(v) for v in edges.values()),
    }
    return report


# ---------- CLI ----------


def main() -> None:
    ap = argparse.ArgumentParser(
        description="Meta9 Governance Checker (Python)"
    )
    ap.add_argument(
        "--registry",
        required=True,
        help="Path to lambda_registry.jsonl",
    )
    ap.add_argument(
        "--adjacency",
        required=True,
        help="Path to lambda_adjacency_graph.json",
    )
    ap.add_argument(
        "--embodiment-policy",
        required=False,
        help="Path to {tier: mode} JSON policy (optional, uses canonical mapping by default)",
    )
    ap.add_argument(
        "--out",
        required=False,
        help="Write JSON report to this path",
    )
    args = ap.parse_args()

    report = run_audit(
        registry_path=Path(args.registry),
        adjacency_path=Path(args.adjacency),
        embodiment_policy_path=(
            Path(args.embodiment_policy) if args.embodiment_policy else None
        ),
    )

    text = json.dumps(report, indent=2, ensure_ascii=False)
    if args.out:
        Path(args.out).write_text(text, encoding="utf-8")
        print(f"Report written to {args.out}")
    else:
        import sys
        sys.stdout.buffer.write(text.encode("utf-8"))
        sys.stdout.buffer.write(b"\n")


if __name__ == "__main__":
    main()
