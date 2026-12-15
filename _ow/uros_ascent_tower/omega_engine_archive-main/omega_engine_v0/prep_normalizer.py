"""
--- yaml
title: Prep Area Normalizer
file_name: prep_normalizer.py
status: Active
invariance_level: Tier 1 (Tools)
substrate: Python
---

PREP AREA NORMALIZER
====================

Normalizes dirty input files (JSON, broken JSON, mixed formats) into clean
headed markdown that the external_knowledge_parser can chunk well.

Principle: everything becomes headed markdown before it hits the chunker.
Markdown with ## headers is the best format for paragraph-boundary chunking
because headers create natural chunk boundaries, each section carries its
own context label, and YAML frontmatter survives as metadata.

Three rules:
  1. JSON -> headed markdown (flatten nested structures into ### sections)
  2. Broken files -> detect and repair, then convert
  3. Every section must be self-contained (carry parent context)

Pipeline position:
  raw files (JSON, broken MD, etc.)
      |
  prep_area/ -- THIS SCRIPT normalizes to clean headed markdown
      |
  external_knowledge_parser.py -- chunk + JSONL
      |
  .external_knowledge/*.jsonl -- ready for embedding

Usage:
  python -m anomalon_kernel.application.services.prep_normalizer
  python -m anomalon_kernel.application.services.prep_normalizer --dry-run
  python -m anomalon_kernel.application.services.prep_normalizer --file path/to/file.json
"""

from __future__ import annotations

import argparse
import json
import re
import sys
import uuid
from datetime import datetime, timezone
from pathlib import Path
from typing import Any


# ── Path Resolution ──────────────────────────────────────────────

def _kernel_root() -> Path:
    p = Path(__file__).resolve().parent
    while p.name != "anomalon_kernel" and p != p.parent:
        p = p.parent
    return p


KERNEL_ROOT = _kernel_root()
PREP_AREA = KERNEL_ROOT / ".cognition" / "prep_area"
NORMALIZED_DIR = KERNEL_ROOT / ".cognition" / ".external_knowledge_raw_data_source"


# ── Format Detection ─────────────────────────────────────────────

class FileFormat:
    VALID_JSON = "valid_json"
    BROKEN_JSON = "broken_json"
    CLEAN_MARKDOWN = "clean_markdown"
    HEADLESS_MARKDOWN = "headless_markdown"
    UNKNOWN = "unknown"


def detect_format(text: str, extension: str) -> str:
    """Detect actual format by trying to parse, not trusting the extension."""
    stripped = text.strip()

    # Try valid JSON first — but only if it actually starts with { or [
    # (not YAML frontmatter which starts with ---)
    if stripped.startswith(("{", "[")):
        try:
            json.loads(stripped)
            return FileFormat.VALID_JSON
        except json.JSONDecodeError:
            pass

    # Check for markdown with headers BEFORE broken-JSON heuristic.
    # Files with YAML frontmatter containing quoted strings can false-trigger
    # the JSON detector, so markdown takes priority if headers exist.
    has_headers = bool(re.search(r'^#{1,6}\s+\S', stripped, re.MULTILINE))
    has_frontmatter = stripped.startswith("---")
    if has_headers or has_frontmatter:
        return FileFormat.CLEAN_MARKDOWN

    # Check for broken JSON: looks like JSON but won't parse
    # Only reaches here if no markdown headers or frontmatter found
    if _looks_like_json(stripped):
        return FileFormat.BROKEN_JSON

    # Text content without headers
    if stripped:
        return FileFormat.HEADLESS_MARKDOWN

    return FileFormat.UNKNOWN


def _looks_like_json(text: str) -> bool:
    """Heuristic: does this text look like it was meant to be JSON?"""
    indicators = 0
    if '"' in text and ':' in text:
        indicators += 1
    if '{' in text or '[' in text:
        indicators += 1
    if re.search(r'"[a-z_]+"\s*:', text):
        indicators += 1
    # Lines that look like JSON object fragments: "key": "value"}
    json_line_pattern = re.compile(r'^\s*"[^"]+"\s*:\s*".+[}\]],?\s*$', re.MULTILINE)
    if len(json_line_pattern.findall(text)) >= 2:
        indicators += 1
    return indicators >= 3


# ── JSON Repair ──────────────────────────────────────────────────

def repair_json(text: str) -> dict | list | None:
    """Attempt to repair broken JSON. Returns parsed object or None."""
    stripped = text.strip()

    # Strategy 1: wrap in braces if missing outer object
    if not stripped.startswith("{") and not stripped.startswith("["):
        for wrapper in ["{%s}", "[%s]"]:
            try:
                return json.loads(wrapper % stripped)
            except json.JSONDecodeError:
                pass

    # Strategy 2: fix missing braces on array items
    # Pattern: lines like "key": "val", "key2": "val2"} without opening {
    lines = stripped.split("\n")
    fixed_lines = []
    for line in lines:
        s = line.strip()
        if not s:
            fixed_lines.append(s)
            continue
        # Line ends with } or }, but doesn't start with { and has quoted keys
        if (s.endswith("}") or s.endswith("},")) and not s.startswith("{") and '":' in s:
            s = "{" + s
        fixed_lines.append(s)
    fixed = "\n".join(fixed_lines)

    # Ensure outer wrapper
    fixed_stripped = fixed.strip()
    if not fixed_stripped.startswith(("{", "[")):
        fixed_stripped = "{" + fixed_stripped
    if not fixed_stripped.endswith(("}", "]")):
        # Count braces to decide
        opens = fixed_stripped.count("{") + fixed_stripped.count("[")
        closes = fixed_stripped.count("}") + fixed_stripped.count("]")
        for _ in range(opens - closes):
            if fixed_stripped.count("{") > fixed_stripped.count("}"):
                fixed_stripped += "}"
            elif fixed_stripped.count("[") > fixed_stripped.count("]"):
                fixed_stripped += "]"

    try:
        return json.loads(fixed_stripped)
    except json.JSONDecodeError:
        pass

    # Strategy 2b: the file may have top-level key:value pairs outside any object
    # plus an array of broken objects. Try to parse the top scalars as one object
    # and extract array items separately.
    top_obj: dict[str, Any] = {}
    array_items: list[dict] = []
    array_key: str | None = None

    for line in lines:
        s = line.strip().rstrip(",")
        if not s:
            continue
        # Detect array opening: "key": [
        m = re.match(r'^"([^"]+)"\s*:\s*\[$', s)
        if m:
            array_key = m.group(1)
            continue
        # Detect standalone object — may already have { or may need wrapping
        candidate = s.rstrip(",")
        if not candidate.startswith("{"):
            candidate = "{" + candidate
        if candidate.startswith("{") and candidate.endswith("}"):
            try:
                obj = json.loads(candidate)
                if array_key:
                    array_items.append(obj)
                else:
                    top_obj.update(obj)
                continue
            except json.JSONDecodeError:
                pass
        # Detect simple "key": "value" pairs
        m2 = re.match(r'^"([^"]+)"\s*:\s*"([^"]*)"$', s)
        if m2:
            top_obj[m2.group(1)] = m2.group(2)
            continue
        m3 = re.match(r'^"([^"]+)"\s*:\s*(\d+(?:\.\d+)?|true|false|null)$', s)
        if m3:
            raw = m3.group(2)
            top_obj[m3.group(1)] = json.loads(raw)
            continue

    if array_key and array_items:
        top_obj[array_key] = array_items
    if top_obj:
        return top_obj

    # Strategy 3: extract individual JSON objects with regex
    objects = []
    for m in re.finditer(r'\{[^{}]+\}', stripped):
        try:
            objects.append(json.loads(m.group()))
        except json.JSONDecodeError:
            pass
    if objects:
        return objects

    return None


# ── JSON to Markdown Conversion ──────────────────────────────────

def json_to_markdown(data: dict | list, source_name: str) -> str:
    """Convert a parsed JSON structure to headed markdown."""
    lines: list[str] = []

    # YAML frontmatter
    lines.append("---")
    lines.append(f"source_file: {source_name}")
    lines.append("source_format: json")
    lines.append(f"normalized_at: \"{datetime.now(timezone.utc).isoformat()}\"")

    # Extract top-level metadata for frontmatter
    if isinstance(data, dict):
        for key in ("domain", "audit_type", "agent", "target", "timestamp", "verdict"):
            if key in data:
                val = data[key]
                if isinstance(val, str):
                    lines.append(f"{key}: \"{val}\"")
    lines.append("---")
    lines.append("")

    # Title from filename or content
    title = _derive_title(data, source_name)
    lines.append(f"# {title}")
    lines.append("")

    # Render body
    if isinstance(data, dict):
        _render_dict(data, lines, depth=2)
    elif isinstance(data, list):
        _render_list(data, lines, depth=2, parent_key="items")
    else:
        lines.append(str(data))

    return "\n".join(lines)


def _derive_title(data: Any, source_name: str) -> str:
    """Pull a reasonable title from the data or filename."""
    if isinstance(data, dict):
        # Try common title fields
        for key in ("title", "name", "audit_type", "agent"):
            if key in data and isinstance(data[key], str):
                if key == "audit_type":
                    agent = data.get("agent", "")
                    return f"{data[key]} Audit" + (f" -- {agent}" if agent else "")
                return data[key]
    return Path(source_name).stem.replace("_", " ").replace("-", " ").title()


def _render_dict(d: dict, lines: list[str], depth: int) -> None:
    """Recursively render a dict as headed markdown sections."""
    hdr = "#" * min(depth, 6)

    # Separate scalar fields from complex fields
    scalars: list[tuple[str, Any]] = []
    complex_fields: list[tuple[str, Any]] = []

    for key, val in d.items():
        if isinstance(val, (dict, list)) and val:
            complex_fields.append((key, val))
        else:
            scalars.append((key, val))

    # Render scalars as a metadata block or key-value pairs
    if scalars:
        for key, val in scalars:
            nice_key = _nice_key(key)
            if isinstance(val, str) and len(val) > 120:
                # Long strings get their own paragraph
                lines.append(f"**{nice_key}:**")
                lines.append(f"{val}")
                lines.append("")
            else:
                lines.append(f"- **{nice_key}:** {val}")
        lines.append("")

    # Render complex fields as subsections
    for key, val in complex_fields:
        nice_key = _nice_key(key)
        lines.append(f"{hdr} {nice_key}")
        lines.append("")
        if isinstance(val, dict):
            _render_dict(val, lines, depth + 1)
        elif isinstance(val, list):
            _render_list(val, lines, depth + 1, parent_key=key)


def _render_list(items: list, lines: list[str], depth: int, parent_key: str = "") -> None:
    """Render a list as markdown. Uses subsections for complex items, bullets for simple."""
    hdr = "#" * min(depth, 6)

    if not items:
        lines.append("*(empty)*")
        lines.append("")
        return

    # Check if items are complex (dicts with multiple keys)
    if all(isinstance(item, dict) for item in items):
        for i, item in enumerate(items):
            # Try to derive a heading from the item
            item_title = _item_heading(item, i, parent_key)
            lines.append(f"{hdr} {item_title}")
            lines.append("")
            _render_dict(item, lines, depth + 1)
    else:
        # Simple list -> bullets
        for item in items:
            if isinstance(item, dict):
                # Compact dict as single bullet
                parts = [f"{_nice_key(k)}: {v}" for k, v in item.items()]
                lines.append(f"- {' | '.join(parts)}")
            else:
                lines.append(f"- {item}")
        lines.append("")


def _item_heading(item: dict, index: int, parent_key: str) -> str:
    """Derive a heading for a list item."""
    # Try ID-like fields first
    for id_key in ("id", "fix_id", "violation_id", "name", "title"):
        if id_key in item and isinstance(item[id_key], str):
            # Append type/severity if available
            suffix_parts = []
            for s_key in ("type", "severity"):
                if s_key in item and isinstance(item[s_key], str):
                    suffix_parts.append(item[s_key])
            suffix = f" ({', '.join(suffix_parts)})" if suffix_parts else ""
            return f"{item[id_key]}{suffix}"

    # Fall back to parent_key + index
    singular = parent_key.rstrip("s") if parent_key.endswith("s") else parent_key
    return f"{_nice_key(singular)} {index + 1}"


def _nice_key(key: str) -> str:
    """Convert snake_case or camelCase key to Title Case."""
    # snake_case
    s = key.replace("_", " ").replace("-", " ")
    # camelCase -> spaces
    s = re.sub(r'([a-z])([A-Z])', r'\1 \2', s)
    return s.title()


# ── Markdown Normalization ───────────────────────────────────────

def normalize_markdown(text: str, source_name: str) -> str:
    """Ensure markdown has proper headers and frontmatter."""
    lines = text.strip().split("\n")
    result: list[str] = []

    has_frontmatter = lines[0].strip() == "---"
    has_h1 = any(line.strip().startswith("# ") and not line.strip().startswith("##") for line in lines)

    # Add frontmatter if missing
    if not has_frontmatter:
        result.append("---")
        result.append(f"source_file: {source_name}")
        result.append("source_format: md")
        result.append(f"normalized_at: \"{datetime.now(timezone.utc).isoformat()}\"")
        result.append("---")
        result.append("")

    # Add H1 if missing
    if not has_h1:
        title = Path(source_name).stem.replace("_", " ").replace("-", " ").title()
        result.append(f"# {title}")
        result.append("")

    result.extend(lines)
    return "\n".join(result)


def add_headers_to_headless(text: str, source_name: str) -> str:
    """Add structure to text that has no markdown headers at all."""
    lines: list[str] = []
    title = Path(source_name).stem.replace("_", " ").replace("-", " ").title()

    lines.append("---")
    lines.append(f"source_file: {source_name}")
    lines.append("source_format: md")
    lines.append(f"normalized_at: \"{datetime.now(timezone.utc).isoformat()}\"")
    lines.append("---")
    lines.append("")
    lines.append(f"# {title}")
    lines.append("")

    # Split on double-newlines into paragraphs, wrap long ones in sections
    paragraphs = re.split(r'\n\s*\n', text.strip())
    section_num = 0
    for para in paragraphs:
        para = para.strip()
        if not para:
            continue
        # If paragraph is long, give it a section header
        if len(para) > 800:
            section_num += 1
            lines.append(f"## Section {section_num}")
            lines.append("")
        lines.append(para)
        lines.append("")

    return "\n".join(lines)


# ── Main Pipeline ────────────────────────────────────────────────

def normalize_file(path: Path, verbose: bool = True) -> tuple[str | None, str]:
    """Normalize a single file. Returns (markdown_content, format_detected) or (None, reason)."""
    try:
        text = path.read_text(encoding="utf-8")
    except UnicodeDecodeError:
        try:
            text = path.read_text(encoding="latin-1")
        except Exception:
            return None, "unreadable"

    if not text.strip():
        return None, "empty"

    fmt = detect_format(text, path.suffix.lower())

    if verbose:
        print(f"  [{fmt:>18}]  {path.name}")

    if fmt == FileFormat.VALID_JSON:
        data = json.loads(text.strip())
        md = json_to_markdown(data, path.name)
        return md, fmt

    if fmt == FileFormat.BROKEN_JSON:
        repaired = repair_json(text)
        if repaired is not None:
            md = json_to_markdown(repaired, path.name)
            if verbose:
                print(f"  {'':>20}  -> repaired JSON ({type(repaired).__name__})")
            return md, fmt
        # Repair failed -- treat as raw text
        if verbose:
            print(f"  {'':>20}  -> repair failed, treating as raw text")
        md = add_headers_to_headless(text, path.name)
        return md, "broken_json_as_text"

    if fmt == FileFormat.CLEAN_MARKDOWN:
        md = normalize_markdown(text, path.name)
        return md, fmt

    if fmt == FileFormat.HEADLESS_MARKDOWN:
        md = add_headers_to_headless(text, path.name)
        return md, fmt

    return None, fmt


def run_normalizer(
    dry_run: bool = False,
    verbose: bool = True,
    single_file: str | None = None,
) -> dict[str, Any]:
    """Normalize all files in prep_area, write clean markdown to raw source dir."""
    scan_root = PREP_AREA  # track where we're scanning from

    if single_file:
        p = Path(single_file)
        # If bare name (no separators), look in prep_area
        if not p.exists() and not p.is_absolute() and p.parent == Path("."):
            p = PREP_AREA / p.name

        if p.is_dir():
            # Recursive directory walk — grab every file
            scan_root = p
            files = sorted(
                f for f in p.rglob("*")
                if f.is_file() and f.name != ".gitkeep"
            )
            if not files:
                print(f"[INFO] No files found in {p}")
                return {"files_processed": 0}
        elif p.is_file():
            scan_root = p.parent
            files = [p]
        else:
            print(f"[ERROR] Not found: {single_file}")
            print(f"        (also checked: {PREP_AREA / Path(single_file).name})")
            return {"error": "file_not_found"}
    else:
        if not PREP_AREA.is_dir():
            print(f"[ERROR] Prep area not found: {PREP_AREA}")
            return {"error": "prep_area_missing"}
        # Default: recursive walk of prep_area
        files = sorted(
            f for f in PREP_AREA.rglob("*")
            if f.is_file() and f.name != ".gitkeep"
        )

    if not files:
        print("[INFO] No files to process.")
        return {"files_processed": 0}

    NORMALIZED_DIR.mkdir(parents=True, exist_ok=True)

    stats: dict[str, Any] = {
        "processed": 0,
        "written": 0,
        "failed": 0,
        "formats": {},
        "outputs": [],
    }

    print(f"[Normalizer] {len(files)} file(s) in {scan_root}")
    print(f"[Normalizer] Output -> {NORMALIZED_DIR}")
    if dry_run:
        print("[Normalizer] *** DRY RUN ***")
    print()

    for path in files:
        md, fmt = normalize_file(path, verbose=verbose)
        stats["formats"][fmt] = stats["formats"].get(fmt, 0) + 1
        stats["processed"] += 1

        if md is None:
            stats["failed"] += 1
            if verbose:
                print(f"  {'':>20}  -> FAILED ({fmt})")
            continue

        # UUID output name — no collisions, ever
        out_name = f"{uuid.uuid4().hex[:12]}.md"
        out_path = NORMALIZED_DIR / out_name

        if dry_run:
            total_lines = md.count("\n") + 1
            print(f"  -> {out_name}  ({len(md):,} chars, {total_lines} lines)")
        else:
            out_path.write_text(md, encoding="utf-8")
            if verbose:
                print(f"  {'':>20}  -> {out_name} ({len(md):,} chars)")

        stats["written"] += 1
        stats["outputs"].append(str(out_name))

    # Summary
    print(f"\n{'=' * 60}")
    print("[Normalizer] SUMMARY")
    print(f"  Processed: {stats['processed']} files")
    print(f"  Written:   {stats['written']} normalized markdown files")
    print(f"  Failed:    {stats['failed']}")
    print(f"  Formats detected:")
    for fmt, count in sorted(stats["formats"].items()):
        print(f"    {fmt}: {count}")
    if stats["outputs"]:
        print(f"  Outputs:")
        for o in stats["outputs"]:
            print(f"    {o}")
    print(f"{'=' * 60}")

    return stats


# ── CLI ──────────────────────────────────────────────────────────

def main():
    ap = argparse.ArgumentParser(
        description="Prep Area Normalizer -- dirty files to clean headed markdown",
    )
    ap.add_argument(
        "--file", "-f",
        default=None,
        help="Normalize a single file instead of the whole prep_area",
    )
    ap.add_argument(
        "--dry-run",
        action="store_true",
        help="Preview output without writing files",
    )
    ap.add_argument(
        "--quiet",
        action="store_true",
        help="Suppress per-file output",
    )
    args = ap.parse_args()
    run_normalizer(dry_run=args.dry_run, verbose=not args.quiet, single_file=args.file)


if __name__ == "__main__":
    main()
