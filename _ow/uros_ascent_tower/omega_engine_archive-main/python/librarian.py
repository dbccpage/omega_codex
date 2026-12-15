"""
--- yaml
title: librarian_engine
file_name: librarian.py
file_location: anomalon_kernel/application/engines/python/
status: Mature
invariance_level: Tier 7
logic_system: Subobject Classifier (Omega)
substrate: Python (Sovereign Inversion Wrapper)
description: |
  The Librarian of the Canon.

  Scans, classifies, frontmatters, renames (when possible), and moves
  .canon/ Markdown files to /.vault. No chunking; no Google/Neo4j push.

  Pipeline phases:
    1. Scan   - discover all .md files under .canon/ (top to bottom)
    2. Parse  - extract existing YAML frontmatter
    3. Classify - assign domain, type, status; detect junk
    4. Build  - serialize frontmatter, generate filenames (canon_yyyymmddhhmmss_uuid.md)
    5. Execute - rename files that can be renamed, move all to /.vault, remove originals, remove empty subdirs

  Run from repo root:
    librarian catalogue              # EXECUTE: rename + move to .vault
    librarian catalogue --dry-run   # Report only; no file changes
---
"""

from __future__ import annotations

import json
import logging
import os
import re
import uuid as uuid_mod
from dataclasses import dataclass
from datetime import datetime, timezone
from enum import Enum
from pathlib import Path
from typing import Any, Final

from anomalon_kernel.domain.primitives.result import Err, Ok, Result

logger = logging.getLogger(__name__)

# ---------------------------------------------------------------------------
# Sovereign Inversion: attempt Rust import
# ---------------------------------------------------------------------------
try:
    from anomalon_core import LibrarianEngine as _RustLibrarian  # type: ignore[import-not-found]  # noqa: F401

    _RUST_AVAILABLE = True
except ImportError:
    _RUST_AVAILABLE = False

# ---------------------------------------------------------------------------
# Constants
# ---------------------------------------------------------------------------
NAME: Final[str] = "librarian_engine"
VERSION: Final[str] = "1.0.0"
TIER: Final[int] = 7

# Files that must never be classified as junk (official lexicon: anomalon_kernel/.rules/invariant_lexicon.md)
SAFEGUARD_FILES: Final[frozenset[str]] = frozenset(
    {
        "sovereign_manifest.md",
        "lexicon.md",
        "invariant_lexicon.md",
        "event_spine.md",
        "invariants.md",
        "patterns.md",
        "sprint_directory_structure.md",
        "evolution_strategy_manifest.md",
        "council_governance_logic.md",
        "the_diamond_press.md",
        "omega_collapse.md",
        "lambda_manifold_omphalos.md",
        "rnsi_adjunction_bridge.md",
        "code_pathology_taxonomy.md",
        "categorical_audit.md",
    }
)

# Known system names for entity hint extraction
KNOWN_SYSTEM_NAMES: Final[frozenset[str]] = frozenset(
    {
        "OmegaEngine",
        "Sovereign Inversion",
        "Diamond Press",
        "Jester",
        "Woland",
        "Monkey",
        "Koroviev",
        "Hella",
        "Margarita",
        "Yeshua",
        "Master",
        "Blackrod",
        "Graphiti",
        "Graphiti",
        "Bayesian",
        "Profunctor",
        "Catkit",
        "Lambda Router",
        "Event Spine",
        "SAGA",
        "Retinue",
    }
)


# ---------------------------------------------------------------------------
# Enums
# ---------------------------------------------------------------------------
class CanonStatus(Enum):
    """Status classification for canon documents."""

    DIAMOND = "Diamond"
    CRYSTALLIZED = "Crystallized"
    MATURE = "Mature"
    GOO = "Goo"
    JUNK_666 = "666_junk"


class CanonDomain(Enum):
    """Domain classification for canon documents."""

    ARCHITECTURE = "architecture"
    RED_TEAM = "red_team"
    GREEN_TEAM = "green_team"
    BLUE_TEAM = "blue_team"
    CATEGORY_THEORY = "category_theory"
    AGENT_CONVERSATION = "agent_conversation"
    DIAMOND_PRESS = "diamond_press"
    GYM = "gym"
    SAGA = "saga"
    GOVERNANCE = "governance"
    OPERATIONS = "operations"
    KILL_REPORT = "kill_report"
    CURRICULUM = "curriculum"
    UNKNOWN = "unknown"


class CanonDocType(Enum):
    """Document type classification."""

    MANIFEST = "manifest"
    AUDIT_REPORT = "audit_report"
    CONVERSATION = "conversation"
    SPECIFICATION = "specification"
    WORKFLOW = "workflow"
    REPORT = "report"
    TEMPLATE = "template"
    UNKNOWN = "unknown"


# ---------------------------------------------------------------------------
# Data Models (frozen dataclasses)
# ---------------------------------------------------------------------------
@dataclass(frozen=True, slots=True)
class CanonFrontmatter:
    """Parsed/generated frontmatter for a canon document."""

    title: str
    status: CanonStatus
    type: CanonDocType
    domain: CanonDomain
    source: str
    original_path: str
    date_created: str
    date_catalogued: str
    entity_hints: tuple[str, ...]
    word_count: int
    line_count: int
    has_original_frontmatter: bool
    canon_id: str


@dataclass(frozen=True, slots=True)
class CanonFileRecord:
    """Record for a single canon file after classification."""

    original_path: str
    new_path: str
    new_filename: str
    frontmatter: CanonFrontmatter
    body_preview: str
    chunk_count: int
    needs_chunking: bool


@dataclass(frozen=True, slots=True)
class PathMapping:
    """Maps original path to new path with canon_id."""

    original_path: str
    new_path: str
    canon_id: str
    timestamp: str


@dataclass(frozen=True, slots=True)
class LibrarianReport:
    """Complete report from a catalogue run."""

    total_files_scanned: int
    files_with_frontmatter: int
    files_without_frontmatter: int
    files_classified_junk: int
    files_needing_chunking: int
    domains_found: tuple[str, ...]
    records: tuple[CanonFileRecord, ...]
    path_mappings: tuple[PathMapping, ...]
    timestamp: str


# ---------------------------------------------------------------------------
# Frontmatter regex
# ---------------------------------------------------------------------------
_FM_PATTERN = re.compile(
    r"\A---(?:\s*yaml)?\s*\n(.*?)\n---\s*\n",
    re.DOTALL,
)

# Bold-term extractor: **SomeTerm**
_BOLD_PATTERN = re.compile(r"\*\*([A-Z][A-Za-z0-9_ ]{2,40})\*\*")


# ---------------------------------------------------------------------------
# Engine
# ---------------------------------------------------------------------------
class LibrarianEngine:
    """The Librarian of the Canon.

    Scans, classifies, frontmatters, and catalogues all Markdown files
    under the `.canon/` directory.
    """

    NAME: Final[str] = NAME
    VERSION: Final[str] = VERSION
    TIER: Final[int] = TIER

    def __init__(self, root_path: Path | None = None) -> None:
        self.root = (root_path or Path(".")).resolve()
        self.canon_dir = (self.root / "anomalon_kernel" / ".canon").resolve()
        self.vault_dir = (self.root / ".vault").resolve()

    # ------------------------------------------------------------------
    # Phase 1: Scan
    # ------------------------------------------------------------------
    def scan(self) -> Result[list[Path], str]:
        """Find all .md files under .canon/ at any depth."""
        if not self.canon_dir.exists():
            return Err(f"Canon directory not found: {self.canon_dir}")

        md_files = sorted(self.canon_dir.rglob("*.md"))
        if not md_files:
            return Err("No .md files found in .canon/")

        logger.info("Scan found %d .md files in %s", len(md_files), self.canon_dir)
        return Ok(md_files)

    def _scan_json_and_txt(self) -> tuple[list[Path], list[Path]]:
        """Find all .json and .txt files under .canon/ (for delete / rename-or-delete)."""
        if not self.canon_dir.exists():
            return [], []
        json_files = sorted(self.canon_dir.rglob("*.json"))
        txt_files = sorted(self.canon_dir.rglob("*.txt"))
        return json_files, txt_files

    def _file_has_diamond_status(self, path: Path) -> bool:
        """Return True if the file has frontmatter/status indicating Diamond (must not be deleted)."""
        try:
            text = path.read_text(encoding="utf-8", errors="replace")
        except OSError:
            return False
        suf = path.suffix.lower()
        if suf == ".json":
            try:
                data = json.loads(text)
                return isinstance(data, dict) and data.get("status") == "Diamond"
            except (json.JSONDecodeError, TypeError):
                return False
        # .txt or .md: check YAML frontmatter
        match = _FM_PATTERN.match(text)
        if not match:
            return False
        fm = self._parse_yaml_lite(match.group(1))
        return fm.get("status", "").strip() == "Diamond"

    # ------------------------------------------------------------------
    # Phase 2: Parse
    # ------------------------------------------------------------------
    def parse_frontmatter(
        self, path: Path
    ) -> Result[tuple[dict[str, Any], str], str]:
        """Extract existing YAML frontmatter and body from a file.

        Returns (frontmatter_dict, body_text). If no frontmatter is
        present, returns ({}, full_text).
        """
        try:
            text = path.read_text(encoding="utf-8", errors="replace")
        except OSError as exc:
            return Err(f"Cannot read {path}: {exc}")

        match = _FM_PATTERN.match(text)
        if match:
            raw_fm = match.group(1)
            body = text[match.end() :]
            fm_dict = self._parse_yaml_lite(raw_fm)
            return Ok((fm_dict, body))

        return Ok(({}, text))

    @staticmethod
    def _parse_yaml_lite(raw: str) -> dict[str, Any]:
        """Minimal YAML-like key: value parser (no dependency on PyYAML)."""
        result: dict[str, Any] = {}
        current_key: str | None = None
        list_key: str | None = None

        for line in raw.splitlines():
            stripped = line.strip()
            if not stripped or stripped.startswith("#"):
                continue

            # List item under a key
            if stripped.startswith("- ") and list_key:
                result.setdefault(list_key, []).append(stripped[2:].strip())
                continue

            # key: value
            if ":" in stripped:
                key, _, val = stripped.partition(":")
                key = key.strip()
                val = val.strip()
                if val == "" or val == "|":
                    # Could be a list or multiline — mark for list collection
                    list_key = key
                    if key not in result:
                        result[key] = []
                    continue
                list_key = None
                # Strip surrounding quotes
                if len(val) >= 2 and val[0] == val[-1] and val[0] in ('"', "'"):
                    val = val[1:-1]
                result[key] = val
                current_key = key
            elif current_key and list_key is None:
                # Continuation of previous value
                prev = result.get(current_key, "")
                result[current_key] = (prev + " " + stripped).strip()

        return result

    # ------------------------------------------------------------------
    # Phase 3: Classify
    # ------------------------------------------------------------------
    def classify(
        self,
        path: Path,
        fm: dict[str, Any],
        body: str,
    ) -> Result[CanonFrontmatter, str]:
        """Assign domain, type, status to a canon file."""
        filename = path.name
        rel_path = str(path.relative_to(self.root))
        word_count = len(body.split())
        line_count = body.count("\n") + 1

        domain = self._detect_domain(path, body)
        doc_type = self._detect_doc_type(path, body)
        entity_hints = self._extract_entity_hints(body)

        # Determine status
        existing_status = fm.get("status", "").strip()
        if existing_status in {s.value for s in CanonStatus}:
            status = CanonStatus(existing_status)
        else:
            status = CanonStatus.GOO

        # Junk detection (only if not already Diamond/Crystallized and not safeguarded)
        if (
            status not in (CanonStatus.DIAMOND, CanonStatus.CRYSTALLIZED)
            and filename.lower() not in SAFEGUARD_FILES
        ):
            junk_score = self._detect_junk(path, body, fm)
            if junk_score >= 4:
                status = CanonStatus.JUNK_666

        # Title: preserve existing or derive from first heading / filename
        title = fm.get("title", "").strip()
        if not title:
            heading_match = re.search(r"^#\s+(.+)$", body, re.MULTILINE)
            if heading_match:
                title = heading_match.group(1).strip()
            else:
                title = filename.replace("_", " ").replace(".md", "").strip()

        now_iso = datetime.now(timezone.utc).isoformat()
        date_created = fm.get("date_created", fm.get("date", now_iso))
        canon_id = fm.get("canon_id", uuid_mod.uuid4().hex[:8])

        frontmatter = CanonFrontmatter(
            title=title,
            status=status,
            type=doc_type,
            domain=domain,
            source=filename,
            original_path=rel_path,
            date_created=str(date_created),
            date_catalogued=now_iso,
            entity_hints=tuple(entity_hints),
            word_count=word_count,
            line_count=line_count,
            has_original_frontmatter=bool(fm),
            canon_id=str(canon_id),
        )
        return Ok(frontmatter)

    # ------------------------------------------------------------------
    # 3a: Domain detection
    # ------------------------------------------------------------------
    @staticmethod
    def _detect_domain(path: Path, body: str) -> CanonDomain:
        """Infer domain from path patterns and content keywords."""
        name_lower = path.name.lower()
        parts_lower = str(path).lower()
        body_lower = body[:3000].lower()  # sample first 3000 chars

        # Path-based signals
        if "red_team" in parts_lower or "red_team" in name_lower:
            return CanonDomain.RED_TEAM
        if "green_team" in parts_lower or "green_team" in name_lower:
            return CanonDomain.GREEN_TEAM
        if "blue_team" in parts_lower or "blue_team" in name_lower:
            return CanonDomain.BLUE_TEAM
        if "kill_report" in name_lower or "kill_report" in parts_lower:
            return CanonDomain.KILL_REPORT
        if "saga" in name_lower:
            return CanonDomain.SAGA
        if "gym" in parts_lower:
            return CanonDomain.GYM
        if "diamond_press" in name_lower or "dp_" in name_lower or "/dp_" in parts_lower or "\\dp_" in parts_lower:
            return CanonDomain.DIAMOND_PRESS
        if "ops_audit" in parts_lower:
            return CanonDomain.OPERATIONS
        if "convo" in name_lower or "agent_conversation" in parts_lower:
            return CanonDomain.AGENT_CONVERSATION
        if "governance" in name_lower or "council" in name_lower:
            return CanonDomain.GOVERNANCE
        if "curriculum" in name_lower or "teaching" in name_lower:
            return CanonDomain.CURRICULUM

        # Content-based signals
        if "category" in body_lower and ("functor" in body_lower or "monad" in body_lower):
            return CanonDomain.CATEGORY_THEORY
        if "profunctor" in body_lower or "adjunction" in body_lower:
            return CanonDomain.CATEGORY_THEORY
        if "kill report" in body_lower or "severity" in body_lower and "finding" in body_lower:
            return CanonDomain.KILL_REPORT
        if "red team" in body_lower or "adversarial" in body_lower:
            return CanonDomain.RED_TEAM
        if "green team" in body_lower or "synthesis" in body_lower and "diamond" in body_lower:
            return CanonDomain.GREEN_TEAM
        if "blue team" in body_lower or "woland" in body_lower and "investigation" in body_lower:
            return CanonDomain.BLUE_TEAM
        if "architecture" in body_lower or "sovereign" in body_lower:
            return CanonDomain.ARCHITECTURE
        if "governance" in body_lower or "council" in body_lower:
            return CanonDomain.GOVERNANCE

        return CanonDomain.UNKNOWN

    # ------------------------------------------------------------------
    # 3b: Doc type detection
    # ------------------------------------------------------------------
    @staticmethod
    def _detect_doc_type(path: Path, body: str) -> CanonDocType:
        """Infer document type from content patterns."""
        name_lower = path.name.lower()
        body_lower = body[:3000].lower()

        if "manifest" in name_lower:
            return CanonDocType.MANIFEST
        if "audit" in name_lower or "kill_report" in name_lower:
            return CanonDocType.AUDIT_REPORT
        if "convo" in name_lower or "conversation" in name_lower:
            return CanonDocType.CONVERSATION
        if "workflow" in name_lower or "pipeline" in name_lower:
            return CanonDocType.WORKFLOW
        if "template" in name_lower:
            return CanonDocType.TEMPLATE
        if "saga" in name_lower:
            return CanonDocType.REPORT

        # Content-based
        if "## findings" in body_lower or "## severity" in body_lower:
            return CanonDocType.AUDIT_REPORT
        if "## specification" in body_lower or "## requirements" in body_lower:
            return CanonDocType.SPECIFICATION
        if "## workflow" in body_lower or "## pipeline" in body_lower:
            return CanonDocType.WORKFLOW
        if "report" in name_lower:
            return CanonDocType.REPORT

        return CanonDocType.UNKNOWN

    # ------------------------------------------------------------------
    # 3c: Junk detection
    # ------------------------------------------------------------------
    @staticmethod
    def _detect_junk(path: Path, body: str, fm: dict[str, Any]) -> int:
        """Score-based junk detection. >= 4 points = junk."""
        score = 0
        word_count = len(body.split())
        name_lower = path.name.lower()
        parts_lower = str(path).lower()
        lines = body.strip().splitlines()
        has_headers = any(line.startswith("#") for line in lines)

        # Empty or near-empty
        if word_count < 10:
            score += 5

        # Ephemeral filenames
        ephemeral_names = {
            "start_time",
            "sim_complete",
            "file_list",
            "headers",
            "prompt_header",
            "council_debug",
            "timestamp",
        }
        stem = path.stem.lower()
        if stem in ephemeral_names:
            score += 5

        # .txt masquerading as .md is suspicious but we only scan .md
        # Stub content
        body_stripped = body.strip()
        if body_stripped in ("", "# Next Run", "# TODO", "---"):
            score += 4

        # No headers and very short
        if not has_headers and word_count < 50:
            score += 3

        # Short conversation dump
        if word_count < 500 and ("convo" in name_lower or "conversation" in name_lower):
            score += 2

        # In interference/ or test_observability/ with no substance
        if ("interference" in parts_lower or "test_observability" in parts_lower) and word_count < 100:
            score += 2

        return score

    # ------------------------------------------------------------------
    # 3d: Entity hint extraction
    # ------------------------------------------------------------------
    @staticmethod
    def _extract_entity_hints(body: str) -> list[str]:
        """Extract bold terms and known system names from body."""
        hints: set[str] = set()

        # Bold terms: **SomeTerm**
        for match in _BOLD_PATTERN.finditer(body):
            hints.add(match.group(1).strip())

        # Known system names
        for name in KNOWN_SYSTEM_NAMES:
            if name.lower() in body.lower():
                hints.add(name)

        return sorted(hints)

    # ------------------------------------------------------------------
    # Phase 4: Build
    # ------------------------------------------------------------------
    @staticmethod
    def build_frontmatter_yaml(fm: CanonFrontmatter) -> str:
        """Serialize CanonFrontmatter to a YAML --- block."""
        lines = [
            "---",
            f'title: "{fm.title}"',
            f"status: {fm.status.value}",
            f"type: {fm.type.value}",
            f"domain: {fm.domain.value}",
            f"source: {fm.source}",
            f"original_path: {fm.original_path}",
            f'date_created: "{fm.date_created}"',
            f'date_catalogued: "{fm.date_catalogued}"',
        ]
        if fm.entity_hints:
            lines.append("entity_hints:")
            for hint in fm.entity_hints:
                lines.append(f"  - {hint}")
        else:
            lines.append("entity_hints: []")
        lines.extend(
            [
                f"word_count: {fm.word_count}",
                f"line_count: {fm.line_count}",
                f"has_original_frontmatter: {str(fm.has_original_frontmatter).lower()}",
                f'canon_id: "{fm.canon_id}"',
                "---",
            ]
        )
        return "\n".join(lines) + "\n"

    @staticmethod
    def generate_new_filename(canon_id: str | None = None, ext: str = "md") -> str:
        """Generate canonical filename: canon_yyyymmddhhmmss_uuid.<ext>"""
        now = datetime.now(timezone.utc)
        ts = now.strftime("%Y%m%d%H%M%S")
        uid = canon_id or uuid_mod.uuid4().hex[:8]
        return f"canon_{ts}_{uid}.{ext.lstrip('.')}"

    # ------------------------------------------------------------------
    # Phase 5: Execute (catalogue)
    # ------------------------------------------------------------------
    def catalogue(self, *, dry_run: bool = True) -> Result[LibrarianReport, str]:
        """Full pipeline: scan -> parse -> classify -> rename -> manifest.

        Args:
            dry_run: If True, only report what would happen. If False,
                     write files with frontmatter and generate manifest.
        """
        scan_result = self.scan()
        if scan_result.is_err:
            return Err(scan_result.unwrap_err())

        md_files = scan_result.unwrap()
        if not dry_run:
            logger.info(
                "librarian_execute: file ops enabled (rename + move to .vault, remove empty subdirs) canon_dir=%s vault_dir=%s",
                self.canon_dir,
                self.vault_dir,
            )
        # Top to bottom: root first, then subdirs by depth then path
        md_files = sorted(
            md_files,
            key=lambda p: (len(p.relative_to(self.canon_dir).parts), str(p)),
        )
        json_files_pre, txt_files_pre = self._scan_json_and_txt()
        if json_files_pre or txt_files_pre:
            logger.info(
                "librarian_non_md: %d .json, %d .txt (will move to .vault)",
                len(json_files_pre),
                len(txt_files_pre),
            )
        records: list[CanonFileRecord] = []
        path_mappings: list[PathMapping] = []
        domains_seen: set[str] = set()
        files_with_fm = 0
        files_without_fm = 0
        files_junk = 0
        now_iso = datetime.now(timezone.utc).isoformat()

        for md_path in md_files:
            parse_result = self.parse_frontmatter(md_path)
            if parse_result.is_err:
                logger.warning("Skip %s: %s", md_path, parse_result.unwrap_err())
                continue

            fm_dict, body = parse_result.unwrap()
            if fm_dict:
                files_with_fm += 1
            else:
                files_without_fm += 1

            classify_result = self.classify(md_path, fm_dict, body)
            if classify_result.is_err:
                logger.warning("Skip %s: %s", md_path, classify_result.unwrap_err())
                continue

            frontmatter = classify_result.unwrap()
            domains_seen.add(frontmatter.domain.value)

            if frontmatter.status == CanonStatus.JUNK_666:
                files_junk += 1

            # Rename when possible (non-Diamond, non-safeguard); else keep original name
            can_rename = (
                frontmatter.status != CanonStatus.DIAMOND
                and md_path.name.lower() not in SAFEGUARD_FILES
            )
            new_filename = (
                self.generate_new_filename(frontmatter.canon_id)
                if can_rename
                else md_path.name
            )
            new_path = str(self.vault_dir / new_filename)
            rel_original = str(md_path.relative_to(self.root))

            record = CanonFileRecord(
                original_path=rel_original,
                new_path=new_path,
                new_filename=new_filename,
                frontmatter=frontmatter,
                body_preview=body[:200].replace("\n", " ").strip(),
                chunk_count=1,
                needs_chunking=False,
            )
            records.append(record)

            mapping = PathMapping(
                original_path=rel_original,
                new_path=new_path,
                canon_id=frontmatter.canon_id,
                timestamp=now_iso,
            )
            path_mappings.append(mapping)

            if not dry_run:
                self.vault_dir.mkdir(parents=True, exist_ok=True)
                dest_path = (self.vault_dir / new_filename).resolve()
                write_result = self._write_file_with_frontmatter(
                    dest_path, frontmatter, body
                )
                if write_result.is_err:
                    logger.error(
                        "Failed to write %s: %s",
                        new_path,
                        write_result.unwrap_err(),
                    )
                else:
                    src = md_path.resolve()
                    if not src.exists():
                        logger.warning(
                            "librarian_skip_unlink: source_no_longer_exists path=%s",
                            src,
                        )
                    elif os.path.normcase(src) == os.path.normcase(dest_path):
                        logger.debug(
                            "librarian_skip_unlink: same_path path=%s",
                            src,
                        )
                    else:
                        try:
                            src.unlink()
                            logger.info(
                                "librarian_moved_to_vault: %s -> %s",
                                md_path,
                                dest_path,
                            )
                        except OSError as exc:
                            logger.error(
                                "Failed to remove original %s: %s",
                                src,
                                exc,
                            )

        if not dry_run:
            self.vault_dir.mkdir(parents=True, exist_ok=True)
            json_files, txt_files = self._scan_json_and_txt()
            for p in json_files:
                if self._file_has_diamond_status(p):
                    dest_name = p.name
                else:
                    dest_name = self.generate_new_filename(ext="json")
                dest_path = (self.vault_dir / dest_name).resolve()
                try:
                    content = p.read_text(encoding="utf-8", errors="replace")
                    dest_path.write_text(content, encoding="utf-8")
                    p.unlink()
                    logger.info("librarian_moved_to_vault: %s -> %s", p, dest_path)
                except OSError as exc:
                    logger.warning("librarian_json_move_failed: %s error=%s", p, exc)
            txt_sorted = sorted(
                txt_files,
                key=lambda q: (len(q.relative_to(self.canon_dir).parts), str(q)),
            )
            for p in txt_sorted:
                src = p.resolve()
                if not src.exists():
                    continue
                if self._file_has_diamond_status(p):
                    dest_name = p.name
                else:
                    dest_name = self.generate_new_filename(ext="txt")
                dest_path = (self.vault_dir / dest_name).resolve()
                try:
                    content = src.read_text(encoding="utf-8", errors="replace")
                    dest_path.write_text(content, encoding="utf-8")
                    src.unlink()
                    logger.info("librarian_moved_to_vault: %s -> %s", p, dest_path)
                except OSError as exc:
                    logger.warning("librarian_txt_move_failed: %s error=%s", p, exc)

        report = LibrarianReport(
            total_files_scanned=len(md_files),
            files_with_frontmatter=files_with_fm,
            files_without_frontmatter=files_without_fm,
            files_classified_junk=files_junk,
            files_needing_chunking=0,
            domains_found=tuple(sorted(domains_seen)),
            records=tuple(records),
            path_mappings=tuple(path_mappings),
            timestamp=now_iso,
        )

        if not dry_run:
            self._remove_empty_subdirs(self.canon_dir)
            manifest_result = self.write_manifest(report)
            if manifest_result.is_err:
                logger.error("Manifest write failed: %s", manifest_result.unwrap_err())

        logger.info(
            "Catalogue complete: %d scanned, %d junk, moved to %s",
            report.total_files_scanned,
            report.files_classified_junk,
            self.vault_dir,
        )
        return Ok(report)

    # ------------------------------------------------------------------
    # 5a: Remove empty subdirectories under .canon (after flatten)
    # ------------------------------------------------------------------
    @staticmethod
    def _remove_empty_subdirs(canon_dir: Path) -> None:
        """Remove every empty subdirectory under canon_dir (bottom-up)."""
        subdirs = [p for p in canon_dir.rglob("*") if p.is_dir()]
        subdirs.sort(key=lambda p: (-len(p.relative_to(canon_dir).parts), str(p)))
        for p in subdirs:
            if p.exists() and not any(p.iterdir()):
                try:
                    p.rmdir()
                    logger.info("librarian_removed_empty_dir: %s", p)
                except OSError as exc:
                    logger.warning(
                        "librarian_rmdir_failed: %s error=%s",
                        p,
                        exc,
                    )

    # ------------------------------------------------------------------
    # 5b: Write file with frontmatter
    # ------------------------------------------------------------------
    def _write_file_with_frontmatter(
        self,
        dest_path: Path,
        frontmatter: CanonFrontmatter,
        body: str,
    ) -> Result[Path, str]:
        """Write file with frontmatter to dest_path (canon_yyyymmddhhmmss_uuid.md)."""
        try:
            dest_path.parent.mkdir(parents=True, exist_ok=True)
            yaml_block = self.build_frontmatter_yaml(frontmatter)
            content = yaml_block + "\n" + body
            dest_path.write_text(content, encoding="utf-8")
            logger.info("librarian_wrote: %s", dest_path)
            return Ok(dest_path)
        except OSError as exc:
            return Err(f"Write failed for {dest_path}: {exc}")

    # ------------------------------------------------------------------
    # 5c: Write manifest
    # ------------------------------------------------------------------
    def write_manifest(self, report: LibrarianReport) -> Result[Path, str]:
        """Write librarian_manifest.json to .canon/ root."""
        manifest_path = self.canon_dir / "librarian_manifest.json"
        try:
            data = {
                "engine": NAME,
                "version": VERSION,
                "timestamp": report.timestamp,
                "total_files_scanned": report.total_files_scanned,
                "files_with_frontmatter": report.files_with_frontmatter,
                "files_without_frontmatter": report.files_without_frontmatter,
                "files_classified_junk": report.files_classified_junk,
                "files_needing_chunking": report.files_needing_chunking,
                "domains_found": list(report.domains_found),
                "records": [
                    {
                        "original_path": r.original_path,
                        "new_filename": r.new_filename,
                        "canon_id": r.frontmatter.canon_id,
                        "title": r.frontmatter.title,
                        "status": r.frontmatter.status.value,
                        "domain": r.frontmatter.domain.value,
                        "type": r.frontmatter.type.value,
                        "word_count": r.frontmatter.word_count,
                        "needs_chunking": r.needs_chunking,
                        "chunk_count": r.chunk_count,
                    }
                    for r in report.records
                ],
                "path_mappings": [
                    {
                        "original_path": m.original_path,
                        "new_path": m.new_path,
                        "canon_id": m.canon_id,
                    }
                    for m in report.path_mappings
                ],
            }
            manifest_path.write_text(
                json.dumps(data, indent=2, ensure_ascii=False),
                encoding="utf-8",
            )
            logger.info("Manifest written to %s", manifest_path)
            return Ok(manifest_path)
        except OSError as exc:
            return Err(f"Manifest write failed: {exc}")

    # ------------------------------------------------------------------
    # CLI helpers
    # ------------------------------------------------------------------
    def print_report(self, report: LibrarianReport) -> None:
        """Print a human-readable summary of a catalogue report."""
        print(f"\n{'=' * 60}")
        print(f"  Librarian of the Canon - {VERSION}")
        print(f"{'=' * 60}")
        print(f"  Scanned:            {report.total_files_scanned}")
        print(f"  With frontmatter:   {report.files_with_frontmatter}")
        print(f"  Without frontmatter:{report.files_without_frontmatter}")
        print(f"  Classified junk:    {report.files_classified_junk}")
        print(f"  Domains found:      {', '.join(report.domains_found)}")
        print(f"  Timestamp:          {report.timestamp}")
        print(f"{'=' * 60}\n")

        # Domain breakdown
        domain_counts: dict[str, int] = {}
        status_counts: dict[str, int] = {}
        for rec in report.records:
            d = rec.frontmatter.domain.value
            s = rec.frontmatter.status.value
            domain_counts[d] = domain_counts.get(d, 0) + 1
            status_counts[s] = status_counts.get(s, 0) + 1

        print("  Domain breakdown:")
        for dom, count in sorted(domain_counts.items(), key=lambda x: -x[1]):
            print(f"    {dom:30s} {count}")

        print("\n  Status breakdown:")
        for st, count in sorted(status_counts.items(), key=lambda x: -x[1]):
            print(f"    {st:30s} {count}")

        # Junk files
        junk = [r for r in report.records if r.frontmatter.status == CanonStatus.JUNK_666]
        if junk:
            print(f"\n  Junk files ({len(junk)}):")
            for r in junk[:20]:
                print(f"    - {r.original_path}")


# ---------------------------------------------------------------------------
# CLI Entry Point
# ---------------------------------------------------------------------------
def main() -> None:
    """CLI entry point for the Librarian engine."""
    import argparse

    try:
        from dotenv import load_dotenv
        root = Path(__file__).resolve().parents[4]
        load_dotenv(root / ".env")
    except ImportError:
        pass

    parser = argparse.ArgumentParser(
        prog="librarian",
        description="The Librarian of the Canon - scan, classify, catalogue .canon/ files",
    )
    subparsers = parser.add_subparsers(dest="command")

    # catalogue
    cat_parser = subparsers.add_parser("catalogue", help="Scan and catalogue .canon/ files")
    cat_parser.add_argument(
        "--dry-run",
        action="store_true",
        default=False,
        help="Only report, do not write files",
    )
    cat_parser.add_argument(
        "--root",
        type=str,
        default=".",
        help="Project root directory (default: .)",
    )

    args = parser.parse_args()

    logging.basicConfig(
        level=logging.INFO,
        format="%(asctime)s [%(levelname)s] %(name)s: %(message)s",
    )

    if args.command == "catalogue":
        engine = LibrarianEngine(root_path=Path(args.root))
        dry_run = args.dry_run
        if dry_run:
            print("  [DRY-RUN] No files will be written, renamed, or deleted. Omit --dry-run to execute.\n")
        else:
            print("  [EXECUTE] File operations enabled: write → rename (unlink original) → remove empty subdirs.\n")
        result = engine.catalogue(dry_run=dry_run)
        if result.is_ok:
            report = result.unwrap()
            engine.print_report(report)
            if dry_run:
                print("  (dry-run: no files were modified)\n")
        else:
            print(f"ERROR: {result.unwrap_err()}")
    else:
        parser.print_help()


if __name__ == "__main__":
    main()
