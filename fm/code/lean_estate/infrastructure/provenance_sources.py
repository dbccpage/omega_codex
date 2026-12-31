"""Recorded provenance for fm/lean files (implements the ``ProvenanceSource`` port).

Reads only what the repository already records; it never guesses:

- ``fm/lean/Math/history/**.json``: per-path source and upstream commit (refresh tool).
  Loaded one shard at a time, matching the inventory's own Math shards.
- ``fm/lean/_licenses/source_notices.tsv``: per-file recorded credits.
- ``fm/lean/Aleph/_aleph_tree.json``: the existing Aleph enumeration (address, sha256).
- Lake package roots (``lakefile.lean`` / ``lakefile.toml``) for module names.
- ``fm/lean/External/<repo>/LICENSE*`` presence.
"""
from __future__ import annotations

import csv
import hashlib
import json
import os
from pathlib import Path

from lean_estate.domain.math_sync import shard_name
from lean_estate.infrastructure.history_repository import load_history_shard

LAKEFILES = ("lakefile.lean", "lakefile.toml")
SKIP = {".lake", ".git", "__pycache__", "_lean_tree", "_lean_batches"}


class RepositoryProvenance:
    def __init__(self, root: Path, root_rel: str, history_namespaces=("Gln",)):
        self.root = Path(root)
        self.root_rel = root_rel
        self.history_root = self.root / "Math" / "history"
        self.namespaces = tuple(history_namespaces)
        self._history_shard = None
        self._history_rows: dict = {}
        self._credits = self._load_credits()
        self._aleph, self._aleph_identity = self._load_aleph()
        self._roots = self._find_package_roots()

    # --- history -------------------------------------------------------------------
    def history_for(self, relpath: str) -> dict | None:
        if not relpath.startswith("Math/"):
            return None
        key = relpath[len("Math/"):]
        shard = shard_name(key, self.namespaces)
        if shard != self._history_shard:
            self._history_rows = load_history_shard(self.history_root, shard)
            self._history_shard = shard
        return self._history_rows.get(key)

    # --- credits -------------------------------------------------------------------
    def _load_credits(self) -> dict[str, list[str]]:
        path = self.root / "_licenses" / "source_notices.tsv"
        credits: dict[str, list[str]] = {}
        if not path.is_file():
            return credits
        with path.open(encoding="utf-8", newline="") as handle:
            for row in csv.DictReader(handle, delimiter="\t"):
                rel = (row.get("source_relative_to_fm_lean") or "").strip()
                if rel:
                    credits.setdefault(rel, []).append(f"{row.get('provider', '')}: {row.get('credit', '')}".strip())
        return credits

    def license_credits(self, relpath: str) -> list[str]:
        return sorted(set(self._credits.get(relpath, [])))

    # --- Aleph ---------------------------------------------------------------------
    def _load_aleph(self):
        path = self.root / "Aleph" / "_aleph_tree.json"
        if not path.is_file():
            return {}, {"path": f"{self.root_rel}/Aleph/_aleph_tree.json", "present": False}
        data = path.read_bytes()
        manifest = json.loads(data)
        entries = {}
        prefix = self.root_rel + "/"
        for row in manifest.get("file_inventory", []):
            p = row.get("path", "")
            if p.endswith(".lean") and p.startswith(prefix):
                entries[p[len(prefix):]] = {
                    "address": row.get("address"),
                    "numeric_enumerated": row.get("numeric_enumerated"),
                    "sha256": row.get("sha256"),
                }
        identity = {
            "path": f"{self.root_rel}/Aleph/_aleph_tree.json",
            "present": True,
            "schema": manifest.get("schema"),
            "sha256": hashlib.sha256(data).hexdigest(),
            "lean_entries": len(entries),
        }
        return entries, identity

    def aleph_entry(self, relpath: str) -> dict | None:
        return self._aleph.get(relpath)

    def aleph_paths(self) -> list[str]:
        return sorted(self._aleph)

    def aleph_tree_identity(self) -> dict:
        return dict(self._aleph_identity)

    # --- package roots -------------------------------------------------------------
    def _find_package_roots(self) -> list[str]:
        roots = {""}
        for dirpath, dirnames, filenames in os.walk(self.root, followlinks=False):
            dirnames[:] = sorted(d for d in dirnames if d not in SKIP)
            if any(name in filenames for name in LAKEFILES):
                rel = Path(dirpath).relative_to(self.root).as_posix()
                roots.add("" if rel == "." else rel)
        external = self.root / "External"
        if external.is_dir():
            for child in sorted(external.iterdir()):
                if child.is_dir() and not child.is_symlink():
                    roots.add(f"External/{child.name}")
        return sorted(roots)

    def package_roots(self) -> list[str]:
        return list(self._roots)

    def external_licenses(self) -> dict[str, str | None]:
        result: dict[str, str | None] = {}
        external = self.root / "External"
        if not external.is_dir():
            return result
        for child in sorted(external.iterdir()):
            if child.is_dir() and not child.is_symlink():
                found = sorted(p.name for p in child.iterdir() if p.is_file() and p.name.upper().startswith(("LICENSE", "COPYING")))
                result[f"External/{child.name}"] = f"{self.root_rel}/External/{child.name}/{found[0]}" if found else None
        return result
