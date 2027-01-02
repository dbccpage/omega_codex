"""Use case for rendering and materializing the strictly three-page pilot bundle across immutable editions.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import shutil
from typing import Any, Mapping
import uuid

from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.rop import AtlasErrorCode, Err, Ok, Refusal, Result
from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.services.pilot_pages_renderer import (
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
            ed_slug = (edition_label or bundle.edition_revision or "current").strip()
            if (
                not ed_slug
                or ed_slug in (".", "..")
                or "/" in ed_slug
                or "\\" in ed_slug
                or "\x00" in ed_slug
            ):
                return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, f"INVALID_EDITION_LABEL: {ed_slug!r}"))
            editions_root = (out_root / "editions").resolve()
            editions_root.mkdir(parents=True, exist_ok=True)
            ed_dir = (editions_root / ed_slug).resolve()
            if ed_dir == editions_root or not ed_dir.is_relative_to(editions_root):
                return Err(Refusal(AtlasErrorCode.VALIDATION_ERROR, f"INVALID_EDITION_LABEL: {ed_slug!r}"))

            rendered_files: dict[str, bytes] = {}
            for cid, page in sorted(bundle.pages.items()):
                stem = cid.lower().replace("-", "_")
                rendered_files[f"{stem}.html"] = page.html.encode("utf-8")
                rendered_files[f"{stem}.md"] = page.markdown_export.encode("utf-8")
                rendered_files[f"{stem}.export.json"] = (
                    json.dumps(page.json_export, indent=2, sort_keys=True, ensure_ascii=False) + "\n"
                ).encode("utf-8")
                rendered_files[f"{stem}.bib"] = page.bibtex_export.encode("utf-8")
            rendered_files["pilot_edition_summary.json"] = (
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
                + "\n"
            ).encode("utf-8")

            if ed_dir.exists() or ed_dir.is_symlink():
                if ed_dir.is_symlink() or not ed_dir.is_dir():
                    return Err(
                        Refusal(
                            AtlasErrorCode.VALIDATION_ERROR,
                            f"PILOT_EDITION_IMMUTABLE: '{ed_slug}' exists and is not an immutable edition directory.",
                        )
                    )
                existing_files = {
                    p.name: p.read_bytes()
                    for p in ed_dir.iterdir()
                    if p.is_file() and not p.is_symlink()
                }
                has_non_files = any(p.is_symlink() or not p.is_file() for p in ed_dir.iterdir())
                if has_non_files or existing_files != rendered_files:
                    return Err(
                        Refusal(
                            AtlasErrorCode.VALIDATION_ERROR,
                            f"PILOT_EDITION_IMMUTABLE: edition '{ed_slug}' already exists with different content; choose a new edition_label.",
                        )
                    )
                return Ok(bundle)

            stage_dir = editions_root / f".stage_{uuid.uuid4().hex}"
            try:
                stage_dir.mkdir(parents=True, exist_ok=False)
                for fname, payload_bytes in rendered_files.items():
                    (stage_dir / fname).write_bytes(payload_bytes)
                os.replace(stage_dir, ed_dir)
            except FileExistsError:
                if stage_dir.exists():
                    shutil.rmtree(stage_dir, ignore_errors=True)
                existing_files = {
                    p.name: p.read_bytes()
                    for p in ed_dir.iterdir()
                    if p.is_file() and not p.is_symlink()
                }
                if existing_files != rendered_files:
                    return Err(
                        Refusal(
                            AtlasErrorCode.VALIDATION_ERROR,
                            f"PILOT_EDITION_IMMUTABLE: edition '{ed_slug}' already exists with different content; choose a new edition_label.",
                        )
                    )
            except BaseException:
                if stage_dir.exists():
                    shutil.rmtree(stage_dir, ignore_errors=True)
                raise

        return Ok(bundle)


__all__ = ["RenderPilotPagesUseCase"]
