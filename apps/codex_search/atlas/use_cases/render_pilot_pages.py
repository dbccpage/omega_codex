"""Use case for rendering and materializing the strictly three-page pilot bundle across immutable editions.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
from typing import Any, Mapping

from apps.codex_search.atlas.domain.rop import AtlasErrorCode, Err, Ok, Refusal, Result
from apps.codex_search.atlas.domain.services.pilot_pages_renderer import (
    PilotBundleRenderResult,
    render_three_page_pilot_bundle,
)


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


class RenderPilotPagesUseCase:
    """Render DER-52, DER-49, and OWE-3665 pages and exports from canonical sources into versioned editions."""

    def execute(
        self,
        *,
        workspace_root: Path,
        manifest_path: Path,
        out_root: Path | None = None,
        edition_label: str | None = None,
        digest_overrides: Mapping[str, str] | None = None,
    ) -> Result[PilotBundleRenderResult, Refusal]:
        if not manifest_path.is_file():
            return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, f"Pilot manifest not found: {manifest_path}"))
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))

        live_digests: dict[str, str] = {}
        nodes_by_id: dict[str, dict[str, Any]] = {}
        prose_by_path: dict[str, str] = {}

        for page in manifest.get("pages") or []:
            if not isinstance(page, dict):
                continue
            cid = str(page.get("claim_id", ""))
            for src in page.get("sources") or []:
                if not isinstance(src, dict):
                    continue
                rel = str(src.get("path", ""))
                full = workspace_root / rel
                if full.is_file():
                    raw = full.read_bytes()
                    live_digests[rel] = _sha256_bytes(raw)
                    if src.get("kind") == "dag_node":
                        nodes_by_id[cid] = json.loads(raw.decode("utf-8"))
                    elif src.get("kind") == "canonical_prose":
                        prose_by_path[rel] = raw.decode("utf-8", errors="replace")
                else:
                    live_digests[rel] = "MISSING_ON_DISK"

        if digest_overrides:
            for k, v in digest_overrides.items():
                live_digests[k] = v

        res = render_three_page_pilot_bundle(
            manifest=manifest,
            current_digests=live_digests,
            nodes_by_id=nodes_by_id,
            prose_excerpts_by_path=prose_by_path,
            edition_label=edition_label,
        )
        if res.is_err:
            return Err(res.unwrap_err())
        bundle = res.unwrap()

        if out_root is not None:
            ed_slug = (edition_label or bundle.edition_revision or "current").replace("/", "_")
            ed_dir = out_root / "editions" / ed_slug
            ed_dir.mkdir(parents=True, exist_ok=True)
            for cid, page in sorted(bundle.pages.items()):
                stem = cid.lower().replace("-", "_")
                (ed_dir / f"{stem}.html").write_text(page.html, encoding="utf-8", newline="\n")
                (ed_dir / f"{stem}.md").write_text(page.markdown_export, encoding="utf-8", newline="\n")
                (ed_dir / f"{stem}.export.json").write_text(
                    json.dumps(page.json_export, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
                    encoding="utf-8",
                    newline="\n",
                )
                (ed_dir / f"{stem}.bib").write_text(page.bibtex_export, encoding="utf-8", newline="\n")
            (ed_dir / "pilot_edition_summary.json").write_text(
                json.dumps(
                    {
                        "edition_revision": bundle.edition_revision,
                        "t7_cmp_status": bundle.t7_cmp_status,
                        "page_statuses": bundle.staleness_report.page_statuses,
                        "output_statuses": bundle.staleness_report.output_statuses,
                        "positive_label_blocked_pages": list(bundle.staleness_report.positive_label_blocked_pages),
                        "requires_proof_replay_pages": list(bundle.staleness_report.requires_proof_replay_pages),
                    },
                    indent=2,
                    sort_keys=True,
                    ensure_ascii=False,
                )
                + "\n",
                encoding="utf-8",
                newline="\n",
            )

        return Ok(bundle)


__all__ = ["RenderPilotPagesUseCase"]
