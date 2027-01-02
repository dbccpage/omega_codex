"""Read-only filesystem adapter reading dag/derivation_dag.json and top-level atlas/."""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass
from pathlib import Path

from omega_engine_applications.omega_codex_apps.codex_search.atlas.domain.services.dag_v2_reader import ATLAS_HOMES, ATLAS_MAINTENANCE_FILES
from omega_engine_applications.omega_codex_apps.codex_studio.backend.domain.models import AtlasFileDescriptor, Sha256Digest
from omega_engine_applications.omega_codex_apps.codex_studio.backend.domain.rop import (
    Err,
    Ok,
    Refusal,
    Result,
    StudioErrorCode,
)

_EXT_TO_MEDIA: dict[str, str] = {
    ".md": "markdown",
    ".json": "json",
    ".yaml": "yaml",
    ".yml": "yaml",
    ".tsv": "tsv",
    ".html": "html",
    ".svg": "svg",
    ".pdf": "pdf",
}


@dataclass(frozen=True, slots=True)
class LocalRepoCorpusSource:
    """Adapter implementing CorpusSourcePort against a local Omega Codex checkout."""

    repo_root: Path

    def load_raw_dag(self) -> Result[dict[str, object], Refusal]:
        """Parse dag/derivation_dag.json from repo_root."""
        dag_path = self.repo_root / "dag" / "derivation_dag.json"
        try:
            raw_text = dag_path.read_text(encoding="utf-8")
            parsed = json.loads(raw_text)
        except OSError as exc:
            return Err(
                Refusal(
                    StudioErrorCode.ATLAS_READ_ERROR,
                    f"Failed reading {dag_path}: {exc}",
                    subject=str(dag_path),
                )
            )
        except (json.JSONDecodeError, UnicodeDecodeError) as exc:
            return Err(
                Refusal(
                    StudioErrorCode.INVALID_CORPUS_PAYLOAD,
                    f"Invalid UTF-8 or JSON in {dag_path}: {exc}",
                    subject=str(dag_path),
                )
            )
        if not isinstance(parsed, dict):
            return Err(
                Refusal(
                    StudioErrorCode.INVALID_CORPUS_PAYLOAD,
                    f"Top-level JSON in {dag_path} must be an object",
                    subject=str(dag_path),
                )
            )
        return Ok(parsed)

    def list_atlas_files(self) -> Result[tuple[AtlasFileDescriptor, ...], Refusal]:
        """Scan and SHA-256 hash all immediate files of the Atlas home."""
        atlas_root = self.repo_root / "atlas"
        home = next((h for h in ATLAS_HOMES if (self.repo_root / h / "atlas.md").is_file()), "atlas")
        atlas_dir = self.repo_root / home
        if not atlas_root.is_dir() or not atlas_dir.is_dir():
            return Err(
                Refusal(
                    StudioErrorCode.ATLAS_READ_ERROR,
                    f"Atlas directory not found: {atlas_dir}",
                    subject=str(atlas_dir),
                )
            )
        descriptors: list[AtlasFileDescriptor] = []
        try:
            for entry in sorted(atlas_dir.iterdir(), key=lambda p: p.name):
                if not entry.is_file() or entry.name in ATLAS_MAINTENANCE_FILES:
                    continue
                payload = entry.read_bytes()
                digest = Sha256Digest(hashlib.sha256(payload).hexdigest())
                media_kind = _EXT_TO_MEDIA.get(entry.suffix.lower(), "binary")
                descriptors.append(
                    AtlasFileDescriptor(
                        rel_path=f"{home}/{entry.name}",
                        media_kind=media_kind,
                        byte_size=len(payload),
                        content_sha256=digest,
                    )
                )
        except OSError as exc:
            return Err(
                Refusal(
                    StudioErrorCode.ATLAS_READ_ERROR,
                    f"Failed scanning {atlas_dir}: {exc}",
                    subject=str(atlas_dir),
                )
            )
        return Ok(tuple(descriptors))
