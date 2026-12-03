"""Ω4 stub: claim-state compiler — generate overlay from ledger/graph, no manual reread.

AuthorityEffect: None.
Fail closed on parse/load errors (no degraded green-shaped empty overlay).
Non-authoritative: does not mint mathematical claims.
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any


class ClaimStateCompileError(Exception):
    """Typed terminal for Ω4 load/parse failures."""

    def __init__(self, code: str, detail: str) -> None:
        self.code = code
        self.detail = detail
        super().__init__(f"{code}: {detail}")


def _load_yaml_strict(path: Path) -> dict[str, Any]:
    if not path.is_file():
        raise ClaimStateCompileError("MISSING_SOURCE", f"required file absent: {path}")
    try:
        import yaml  # type: ignore
    except ImportError as exc:
        raise ClaimStateCompileError(
            "PYYAML_REQUIRED", "PyYAML is required for claim-state compiler"
        ) from exc
    try:
        data = yaml.safe_load(path.read_text(encoding="utf-8"))
    except Exception as exc:  # noqa: BLE001
        raise ClaimStateCompileError(
            "YAML_PARSE_FAILED", f"{path.name}: {exc}"
        ) from exc
    if not isinstance(data, dict):
        raise ClaimStateCompileError(
            "YAML_ROOT_NOT_MAPPING", f"{path.name}: expected mapping root"
        )
    return data


def compile_current_state(integrity_dir: Path) -> dict[str, Any]:
    """Build a machine-readable current-state bundle from defect ledger + claim graph."""
    ledger_path = integrity_dir / "defect_ledger.yaml"
    graph_path = integrity_dir / "claim_graph_current.yaml"
    auth_path = integrity_dir / "operator_authority.yaml"
    ledger = _load_yaml_strict(ledger_path)
    graph = _load_yaml_strict(graph_path)
    auth = _load_yaml_strict(auth_path) if auth_path.is_file() else {}

    defects = ledger.get("defects")
    if not isinstance(defects, list):
        raise ClaimStateCompileError("LEDGER_DEFECTS_MISSING", "defects must be a list")
    claims = graph.get("claims")
    if not isinstance(claims, list):
        raise ClaimStateCompileError("GRAPH_CLAIMS_MISSING", "claims must be a list")
    retractions = graph.get("retractions") if isinstance(graph.get("retractions"), list) else []

    return {
        "schema_version": 1,
        "packet_id": "OMEGA-RESEARCH-INTEGRITY-1",
        "immutable_historical": True,
        "authoritative": False,  # Ω4 stub — not a live promotion surface
        "enforcement_ceiling": auth.get("enforcement_ceiling", "UNVERIFIED_MISSING_AUTHORITY_LOCUS"),
        "current_overlay": {
            "defect_count": len(defects),
            "claim_count": len(claims),
            "retraction_count": len(retractions),
            "defects": defects,
            "claims": claims,
            "retractions": retractions,
            "blocked_dependencies": graph.get("blocked_dependencies", []),
            "omega_failure_classes": ledger.get("omega_failure_classes", []),
        },
        "forbidden_promotions": [
            "Path-B replay -> certificate",
            "sampled M4 -> true sup M4",
            "A_N_square -> A_N_slice without bridge",
            "search EXHAUSTED -> FOUND",
            "linear parameterization -> quadratic Gram",
            "L2 evidence -> C2 density theorem",
        ],
    }


def write_overlay_json(integrity_dir: Path, out_path: Path | None = None) -> Path:
    bundle = compile_current_state(integrity_dir)
    target = out_path or (integrity_dir / "claim_state_overlay.generated.json")
    target.write_text(json.dumps(bundle, indent=2) + "\n", encoding="utf-8")
    return target


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    out = write_overlay_json(here)
    print(f"Wrote {out}")
