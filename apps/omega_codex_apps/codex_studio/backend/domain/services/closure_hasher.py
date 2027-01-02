"""Deterministic transitive closure SHA-256 calculation for receipt staleness."""

from __future__ import annotations

import hashlib
import json
from collections import deque
from collections.abc import Mapping

from omega_engine_applications.omega_codex_apps.codex_studio.backend.domain.models import (
    ClosureDigest,
    ClosureInput,
    Sha256Digest,
)
from omega_engine_applications.omega_codex_apps.codex_studio.backend.domain.rop import (
    Err,
    Ok,
    Refusal,
    Result,
    StudioErrorCode,
)


def compute_transitive_closures(
    artifacts: Mapping[str, ClosureInput],
    toolchain_sha256: str,
) -> Result[dict[str, ClosureDigest], Refusal]:
    """Compute canonical closure_sha256 digests in topological parent-first order.

    Every parent artifact_id, its closure_sha256, all attached term_ids, and the
    pinned toolchain_sha256 feed into a child artifact's closure digest so any
    upstream change makes downstream receipts stale without database triggers.
    """
    toolchain_res = Sha256Digest.parse(toolchain_sha256)
    if isinstance(toolchain_res, Err):
        return Err(toolchain_res.error)
    toolchain_digest = toolchain_res.unwrap()

    children: dict[str, list[str]] = {aid: [] for aid in artifacts}
    in_degree: dict[str, int] = {}

    for aid, item in artifacts.items():
        unique_parents = sorted(set(item.parent_artifact_ids))
        for parent_id in unique_parents:
            if parent_id not in artifacts:
                return Err(
                    Refusal(
                        StudioErrorCode.MISSING_DEPENDENCY,
                        f"Artifact {aid!r} depends on missing parent {parent_id!r}",
                        subject=aid,
                        details=(("missing_parent", parent_id),),
                    )
                )
            children[parent_id].append(aid)
        in_degree[aid] = len(unique_parents)

    ready = deque(sorted(aid for aid, deg in in_degree.items() if deg == 0))
    order: list[str] = []
    while ready:
        current = ready.popleft()
        order.append(current)
        for child_id in sorted(children[current]):
            in_degree[child_id] -= 1
            if in_degree[child_id] == 0:
                ready.append(child_id)

    if len(order) != len(artifacts):
        blocked = tuple(sorted(aid for aid, deg in in_degree.items() if deg > 0))
        return Err(
            Refusal(
                StudioErrorCode.CYCLE_DETECTED,
                f"Dependency cycle detected among artifacts: {', '.join(blocked)}",
                subject=blocked[0],
                details=tuple(("blocked", aid) for aid in blocked),
            )
        )

    digests: dict[str, ClosureDigest] = {}
    for aid in order:
        item = artifacts[aid]
        parent_pairs = [
            [pid, digests[pid].closure_sha256.value]
            for pid in sorted(set(item.parent_artifact_ids))
        ]
        payload = json.dumps(
            {
                "artifact_id": aid,
                "content_sha256": item.content_sha256.value,
                "parents": parent_pairs,
                "term_ids": sorted(set(item.term_ids)),
                "toolchain_sha256": toolchain_digest.value,
            },
            sort_keys=True,
            separators=(",", ":"),
            ensure_ascii=True,
        ).encode("utf-8")
        closure_hex = hashlib.sha256(payload).hexdigest()
        digests[aid] = ClosureDigest(
            artifact_id=aid,
            content_sha256=item.content_sha256,
            closure_sha256=Sha256Digest(closure_hex),
            toolchain_sha256=toolchain_digest,
            dependency_count=len(parent_pairs),
        )

    return Ok(digests)
