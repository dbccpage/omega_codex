"""Index build and frontier retrieval — the two operations the CLI exposes."""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any, Dict, List, Tuple

from . import descent as _descent
from . import digest as _digest
from . import estate as _estate
from . import receipt as _receipt
from . import tree as _tree

INDEX_DIR = _estate.REPO_ROOT / "omega_engine_py" / "omega_retrieval" / "_index"
TOKENS_PER_CHAR = 0.25  # crude proxy; disclosed, not a tokenizer


def index_path(estate: str) -> Path:
    return INDEX_DIR / f"{estate}_shard_tree.json"


def build_index(
    estate: str, branch: int = _tree.DEFAULT_BRANCH, leaf: int = _tree.DEFAULT_LEAF
) -> Dict[str, Any]:
    loci = _estate.scan_estate(estate)
    t = _tree.build_shard_tree(loci, branch, leaf)
    checks = _tree.structural_checks(t, branch, leaf)
    root_dig = t["nodes"][t["root"]]["digest"] if t["root"] else "empty"
    est_root = _estate.ESTATES[estate]["root"]
    doc = {
        "schema": "omega_retrieval.shard_tree/v1",
        "authority_effect": "None",
        "estate": estate,
        # Binds the snapshot to the estate root it was built for. A retrieve
        # against a different root refuses (STORY-001-003).
        "estate_root": est_root,
        "branch": branch,
        "leaf": leaf,
        "snapshot": _digest.snapshot_digest(root_dig, est_root),
        "structural_checks": checks,
        "tree": t,
    }
    INDEX_DIR.mkdir(parents=True, exist_ok=True)
    index_path(estate).write_text(json.dumps(doc, indent=1) + "\n", encoding="utf-8")
    return doc


def _bounded_read(path: Path, remaining: int) -> Tuple[str, str]:
    lines = path.read_text(encoding="utf-8", errors="ignore").splitlines()
    # Cap by REMAINING budget. No minimum floor: a floor is what let a 1-token
    # budget load 148 tokens.
    max_lines = max(0, min(200, int(remaining / TOKENS_PER_CHAR / 60)))
    if max_lines == 0:
        return ("", "0-0")
    chunk = lines[:max_lines]
    return ("\n".join(chunk), f"1-{len(chunk)}")


def retrieve(
    estate: str,
    query: str,
    budget: int = 6000,
    max_leaves: int = _descent.DEFAULT_MAX_LEAVES,
    max_pages: int = _descent.DEFAULT_MAX_PAGES,
) -> Dict[str, Any]:
    if budget < 1:
        return {
            "stop_code": _receipt.STOP_SCHEMA_INVALID,
            "error": "budget must be >= 1",
            "receipt": None,
            "payload": [],
        }
    p = index_path(estate)
    if not p.exists():
        return {
            "stop_code": _receipt.STOP_INDEX_MISSING,
            "error": f"no index for {estate!r}; run: python -m omega_retrieval index --estate {estate}",
            "receipt": None,
            "payload": [],
        }

    doc = json.loads(p.read_text(encoding="utf-8"))
    t = doc["tree"]

    # The index must have been built for the estate now being requested.
    if doc.get("estate_root") != _estate.ESTATES[estate]["root"]:
        return {
            "stop_code": _receipt.STOP_ROUTE_INVALID,
            "error": f"index estate_root {doc.get('estate_root')!r} != requested {estate!r}",
            "receipt": None,
            "payload": [],
        }

    tokens = _estate.tokenize(query)
    disc = _descent.descend(t, tokens, max_leaves=max_leaves, max_pages=max_pages)
    frontier = _descent.frontier_loci(t, disc["leaves"])

    payload: List[Dict[str, Any]] = []
    refused: List[Dict[str, str]] = []
    stale: List[str] = []
    loaded = 0
    truncated = False

    for loc in frontier:
        if loaded >= budget:
            truncated = True
            break
        try:
            path = _estate.resolve_in_estate(loc["uri"], estate)
            _estate.verify_locus_digest(path, loc.get("content_digest", ""))
        except _estate.EstateRefusal as exc:
            (stale if exc.code == _receipt.STOP_STALE_INDEX else refused).append(
                loc["uri"]
                if exc.code == _receipt.STOP_STALE_INDEX
                else {"uri": loc["uri"], "reason": exc.code}
            )
            continue
        text, rng = _bounded_read(path, budget - loaded)
        if not text:
            # The remaining budget cannot fund even one page. Appending an empty
            # entry would pad the payload and let the run report DISCOVERY_OK
            # while delivering nothing.
            truncated = True
            break
        cost = int(len(text) * TOKENS_PER_CHAR)
        # HARD budget. No "first item is free" exception.
        if loaded + cost > budget:
            truncated = True
            break
        loaded += cost
        payload.append(
            {"uri": loc["uri"], "title": loc["title"], "lines": rng, "text": text}
        )

    if stale:
        stop = _receipt.STOP_STALE_INDEX
    elif not frontier:
        stop = _receipt.STOP_UNREACHABLE_LOCUS
    elif truncated or disc["truncated_by"]:
        stop = _receipt.STOP_CONTEXT_BUDGET_EXCEEDED
    else:
        stop = _receipt.STOP_DISCOVERY_OK

    assert stop in _receipt.LICENSED, f"unlicensed stop code {stop}"
    rec = _receipt.build(
        estate,
        doc["estate_root"],
        doc["snapshot"],
        tokens,
        disc,
        len(frontier),
        payload,
        refused,
        stale,
        budget,
        loaded,
        t["depth"],
    )
    return {"stop_code": stop, "receipt": rec, "payload": payload}
