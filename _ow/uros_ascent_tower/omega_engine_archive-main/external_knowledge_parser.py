"""
--- yaml
title: External Knowledge Parser
file_name: external_knowledge_parser.py
status: Active
invariance_level: Tier 1 (Tools)
substrate: Python
---

EXTERNAL KNOWLEDGE PARSER
==========================

Walks .cognition/.external_knowledge_raw_data_source/ and converts every
parseable file into JSONL entries in .intelligence/.knowledge/.external_knowledge/.

Design rules (design_rules_document_v000 §4):
  RAW SOURCE  → .cognition/.external_knowledge_raw_data_source/
  PARSED JSONL → .intelligence/.knowledge/.external_knowledge/
  COMBINED    → .intelligence/.knowledge/.universal_basis/  (downstream)

Contract:
  - If a file CAN be parsed → extract text → write JSONL → DELETE source file
  - If a file CANNOT be parsed → retry up to 3 times → then DELETE IT
  - Every file is deleted. The raw directory is drained each run.
  - No exceptions. No skipping. Parse or destroy.

Usage:
  python -m anomalon_kernel.application.services.external_knowledge_parser
  python -m anomalon_kernel.application.services.external_knowledge_parser --dry-run
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import sys
from datetime import datetime, timezone
from html.parser import HTMLParser
from pathlib import Path
from typing import Any


# ── Path Resolution ──────────────────────────────────────────────

def _kernel_root() -> Path:
    """Walk up from this file to find the anomalon_kernel directory."""
    p = Path(__file__).resolve().parent
    while p.name != "anomalon_kernel" and p != p.parent:
        p = p.parent
    return p


KERNEL_ROOT = _kernel_root()
RAW_SOURCE_DIR = KERNEL_ROOT / ".cognition" / ".external_knowledge_raw_data_source"
OUTPUT_DIR = KERNEL_ROOT / ".intelligence" / ".knowledge" / ".external_knowledge"

MAX_RETRIES = 3  # Retry parse this many times before deleting


# ── Text-based extensions (read as UTF-8) ────────────────────────

TEXT_EXTENSIONS = frozenset({
    ".md", ".txt", ".html", ".htm", ".sql", ".csv", ".py",
    ".xml", ".json", ".yaml", ".yml", ".toml", ".cfg", ".ini",
    ".rst", ".tex", ".r", ".sh", ".bat", ".ps1", ".rb",
    ".java", ".c", ".cpp", ".h", ".hpp", ".cs", ".go", ".rs",
    ".ts", ".tsx", ".jsx", ".php",
})

# Extensions that need special binary parsing
BINARY_PARSEABLE = frozenset({".pdf"})


# ── HTML Stripper ────────────────────────────────────────────────

class _HTMLTextExtractor(HTMLParser):
    """Strip HTML tags, keep text content."""

    def __init__(self):
        super().__init__()
        self._pieces: list[str] = []
        self._skip = False

    def handle_starttag(self, tag, attrs):
        if tag in ("script", "style", "noscript"):
            self._skip = True

    def handle_endtag(self, tag):
        if tag in ("script", "style", "noscript"):
            self._skip = False

    def handle_data(self, data):
        if not self._skip:
            self._pieces.append(data)

    def get_text(self) -> str:
        return " ".join(self._pieces)


def strip_html(html: str) -> str:
    """Extract text from HTML, stripping tags and scripts."""
    extractor = _HTMLTextExtractor()
    try:
        extractor.feed(html)
        return extractor.get_text().strip()
    except Exception:
        # If HTML parsing fails, just strip tags with regex
        text = re.sub(r'<[^>]+>', ' ', html)
        return re.sub(r'\s+', ' ', text).strip()


# ── PDF Parser ───────────────────────────────────────────────────

def parse_pdf(path: Path) -> str | None:
    """Extract text from a PDF using PyMuPDF (fitz). Returns None on failure."""
    try:
        import fitz  # PyMuPDF
    except ImportError:
        return None

    try:
        doc = fitz.open(str(path))
        pages: list[str] = []
        for page in doc:
            text = page.get_text("text")
            if text and text.strip():
                pages.append(text.strip())
        doc.close()
        result = "\n\n".join(pages)
        return result if result.strip() else None
    except Exception:
        return None


# ── Text File Reader ─────────────────────────────────────────────

def read_text_file(path: Path) -> str | None:
    """Read a text file with encoding fallback. Returns None on failure."""
    for encoding in ("utf-8", "utf-8-sig", "latin-1", "cp1252"):
        try:
            text = path.read_text(encoding=encoding)
            return text.strip() if text.strip() else None
        except (UnicodeDecodeError, UnicodeError):
            continue
        except OSError:
            return None
    return None


# ── Content Chunker ──────────────────────────────────────────────

def chunk_content(text: str, max_chars: int = 4000) -> list[str]:
    """Split text into chunks, preferring paragraph boundaries.

    Each chunk is at most max_chars characters, split on paragraph breaks
    (double newlines) when possible, falling back to sentence boundaries.
    """
    if len(text) <= max_chars:
        return [text]

    chunks: list[str] = []
    paragraphs = re.split(r'\n\s*\n', text)

    current = ""
    for para in paragraphs:
        para = para.strip()
        if not para:
            continue
        if len(current) + len(para) + 2 <= max_chars:
            current = f"{current}\n\n{para}" if current else para
        else:
            if current:
                chunks.append(current)
            # If a single paragraph exceeds max_chars, split on sentences
            if len(para) > max_chars:
                sentences = re.split(r'(?<=[.!?])\s+', para)
                sub = ""
                for sent in sentences:
                    if len(sub) + len(sent) + 1 <= max_chars:
                        sub = f"{sub} {sent}" if sub else sent
                    else:
                        if sub:
                            chunks.append(sub)
                        sub = sent[:max_chars] if len(sent) > max_chars else sent
                if sub:
                    current = sub
                else:
                    current = ""
            else:
                current = para
    if current:
        chunks.append(current)

    return chunks if chunks else [text[:max_chars]]


# ── Domain Classifier ────────────────────────────────────────────

def classify_domain(path: Path, content: str) -> str:
    """Infer a domain tag from the file path and content."""
    rel = str(path.relative_to(RAW_SOURCE_DIR)).replace("\\", "/").lower()
    name = path.stem.lower()

    # Directory-based classification
    if "qm" in rel or "quantum" in name:
        return "physics.quantum_mechanics"
    if "russian" in rel or "russian" in name:
        return "language.russian"
    if "csharp" in rel or "c#" in name:
        return "programming.csharp"
    if "python" in rel:
        return "programming.python"
    if "sql" in rel or path.suffix == ".sql":
        return "programming.sql"
    if "12.000" in rel or "mit" in rel:
        return "education.mit_ocw"
    if "math" in name or "algebra" in name or "categor" in name:
        return "mathematics"
    if "physic" in name or "thermo" in name:
        return "physics"
    if "buddha" in name or "bhagavan" in name or "religion" in name:
        return "philosophy.religion"
    if "adhd" in name or "ellis" in name or "psycho" in name:
        return "psychology"
    if "civil" in name or "politic" in name or "govern" in name:
        return "politics"
    if "ai" in name or "llm" in name or "machine" in name:
        return "artificial_intelligence"
    if "anomalon" in name or "lambda" in name or "meta" in name:
        return "anomalon.architecture"

    return "general"


# ── Core Parser ──────────────────────────────────────────────────

def parse_file(path: Path) -> tuple[str | None, str]:
    """Parse a single file. Returns (content, format) or (None, reason)."""
    ext = path.suffix.lower()

    if ext in TEXT_EXTENSIONS:
        content = read_text_file(path)
        if content is None:
            return None, "unreadable"
        if ext in (".html", ".htm"):
            content = strip_html(content)
            if not content:
                return None, "empty_after_strip"
            return content, "html"
        return content, ext.lstrip(".")

    if ext == ".pdf":
        content = parse_pdf(path)
        if content is None:
            return None, "pdf_extraction_failed"
        return content, "pdf"

    return None, f"unsupported_extension:{ext}"


def make_jsonl_entry(
    path: Path,
    content: str,
    fmt: str,
    chunk_idx: int,
    total_chunks: int,
) -> dict[str, Any]:
    """Build a single JSONL entry."""
    rel_path = str(path.relative_to(RAW_SOURCE_DIR)).replace("\\", "/")
    content_hash = hashlib.sha256(content.encode("utf-8")).hexdigest()[:16]

    return {
        "uid": f"ext_{content_hash}_{chunk_idx}",
        "source_file": rel_path,
        "source_format": fmt,
        "domain": classify_domain(path, content),
        "chunk_index": chunk_idx,
        "total_chunks": total_chunks,
        "content": content,
        "char_count": len(content),
        "ingested_at": datetime.now(timezone.utc).isoformat(),
    }


# ── Main Pipeline ────────────────────────────────────────────────

def run_parser(dry_run: bool = False, verbose: bool = True) -> dict[str, Any]:
    """Walk the raw source directory, parse files, write JSONL, delete unparseable.

    Returns a summary report.
    """
    if not RAW_SOURCE_DIR.is_dir():
        print(f"[ERROR] Raw source directory does not exist: {RAW_SOURCE_DIR}")
        return {"error": "source_dir_missing"}

    OUTPUT_DIR.mkdir(parents=True, exist_ok=True)

    stats = {
        "parsed": 0,
        "deleted": 0,
        "entries_written": 0,
        "errors": [],
        "deleted_files": [],
        "parsed_files": [],
        "domains": {},
    }

    # Collect all files
    all_files = sorted(RAW_SOURCE_DIR.rglob("*"))
    all_files = [f for f in all_files if f.is_file() and f.name != ".gitkeep"]

    print(f"[Parser] Found {len(all_files)} files in {RAW_SOURCE_DIR}")
    print(f"[Parser] Output → {OUTPUT_DIR}")
    if dry_run:
        print("[Parser] *** DRY RUN — no files will be written or deleted ***")
    print()

    # Group entries by domain for output files
    domain_entries: dict[str, list[dict]] = {}

    for path in all_files:
        rel = path.relative_to(RAW_SOURCE_DIR)

        # ── Try parsing up to MAX_RETRIES times ──
        content = None
        fmt = ""
        for attempt in range(1, MAX_RETRIES + 1):
            content, fmt = parse_file(path)
            if content is not None:
                break
            if attempt < MAX_RETRIES and verbose:
                print(f"  ⟳ RETRY {attempt}/{MAX_RETRIES}  {rel}  ({fmt})")

        if content is None:
            # All retries exhausted → DELETE
            if verbose:
                print(f"  ✗ DELETE  {rel}  ({fmt}, {MAX_RETRIES} attempts failed)")
            stats["deleted"] += 1
            stats["deleted_files"].append(str(rel))
            if not dry_run:
                try:
                    path.unlink()
                except OSError as e:
                    stats["errors"].append(f"delete_failed:{path.name}:{e}")
            continue

        # ── Successful parse → write JSONL entries ──
        chunks = chunk_content(content)
        domain = classify_domain(path, content)

        if verbose:
            print(f"  ✓ PARSED  {rel}  ({fmt}, {len(content)} chars, {len(chunks)} chunks → {domain})")

        stats["parsed"] += 1
        stats["parsed_files"].append(str(rel))
        stats["domains"][domain] = stats["domains"].get(domain, 0) + 1

        for i, chunk in enumerate(chunks):
            entry = make_jsonl_entry(path, chunk, fmt, i, len(chunks))
            domain_entries.setdefault(domain, []).append(entry)
            stats["entries_written"] += 1

        # ── Delete source file after successful parse ──
        if not dry_run:
            try:
                path.unlink()
            except OSError as e:
                stats["errors"].append(f"post_parse_delete_failed:{path.name}:{e}")

    # Write JSONL output files (one per domain)
    if not dry_run:
        for domain, entries in domain_entries.items():
            safe_name = domain.replace(".", "_").replace("/", "_")
            out_path = OUTPUT_DIR / f"ext_{safe_name}.jsonl"
            with open(out_path, "w", encoding="utf-8") as f:
                for entry in entries:
                    f.write(json.dumps(entry, ensure_ascii=False) + "\n")
            if verbose:
                print(f"\n  → Wrote {len(entries)} entries to {out_path.name}")

    # Clean up empty directories
    if not dry_run:
        for dirpath, dirnames, filenames in os.walk(str(RAW_SOURCE_DIR), topdown=False):
            dp = Path(dirpath)
            if dp == RAW_SOURCE_DIR:
                continue
            remaining = [f for f in dp.iterdir() if f.name != ".gitkeep"]
            if not remaining:
                # Remove .gitkeep too if directory is otherwise empty
                for f in dp.iterdir():
                    f.unlink()
                try:
                    dp.rmdir()
                except OSError:
                    pass

    # Summary
    print(f"\n{'='*60}")
    print(f"[Parser] SUMMARY")
    print(f"  Parsed:  {stats['parsed']} files → {stats['entries_written']} JSONL entries (source files deleted)")
    print(f"  Failed:  {stats['deleted']} unparseable files (deleted after {MAX_RETRIES} retries)")
    print(f"  Total:   {stats['parsed'] + stats['deleted']} files processed, raw directory drained")
    print(f"  Domains: {len(stats['domains'])}")
    for d, c in sorted(stats["domains"].items()):
        print(f"    {d}: {c} files")
    if stats["errors"]:
        print(f"  Errors:  {len(stats['errors'])}")
        for e in stats["errors"]:
            print(f"    {e}")
    print(f"{'='*60}")

    return stats


# ── CLI ──────────────────────────────────────────────────────────

def convert_single_file(file_path: str, output_path: str | None = None) -> None:
    """Parse a single file and print/write the extracted content."""
    p = Path(file_path)
    if not p.is_file():
        print(f"Error: {file_path} not found", file=sys.stderr)
        sys.exit(1)

    content, fmt = parse_file(p)
    if content is None:
        print(f"Error: could not parse {p.name} ({fmt})", file=sys.stderr)
        sys.exit(1)

    if output_path:
        out = Path(output_path)
        out.write_text(content, encoding="utf-8")
        print(f"[OK] {p.name} ({fmt}, {len(content):,} chars) → {out}", file=sys.stderr)
    else:
        print(content)


def main():
    ap = argparse.ArgumentParser(
        description="External Knowledge Parser — single-file or batch mode",
        usage="%(prog)s [FILE] [--output OUT] | %(prog)s --batch [--dry-run] [--quiet]",
    )
    ap.add_argument(
        "file",
        nargs="?",
        default=None,
        help="Single file to parse (PDF, HTML, text, etc). Prints to stdout.",
    )
    ap.add_argument(
        "--output", "-o",
        default=None,
        help="Write single-file output here instead of stdout",
    )
    ap.add_argument(
        "--batch",
        action="store_true",
        help="Run bulk pipeline: scan raw directory, parse all, write JSONL",
    )
    ap.add_argument(
        "--dry-run",
        action="store_true",
        help="(batch) Preview what would be parsed/deleted without modifying files",
    )
    ap.add_argument(
        "--quiet",
        action="store_true",
        help="(batch) Suppress per-file output",
    )
    args = ap.parse_args()

    if args.file:
        convert_single_file(args.file, args.output)
    elif args.batch:
        run_parser(dry_run=args.dry_run, verbose=not args.quiet)
    else:
        # Default: if no args, run batch (backward compatible)
        run_parser(dry_run=args.dry_run, verbose=not args.quiet)


if __name__ == "__main__":
    main()
