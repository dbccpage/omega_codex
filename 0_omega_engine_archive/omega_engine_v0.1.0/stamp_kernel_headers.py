"""
--- yaml
title: stamp_kernel_headers
file_name: stamp_kernel_headers.py
file_location: ~/anomalon/scripts/
status: Mature
invariance_level: Tier 1
logic_system: SHA3-256 Content Addressing
substrate: Python
---

Stamp sovereign headers with content_hash (SHA3-256) into all .md, .py,
.rs, and .atp files in anomalon_kernel/. Builds the file_manifest.jsonl lookup table.

Usage:
    python scripts/stamp_kernel_headers.py                  # dry run
    python scripts/stamp_kernel_headers.py --execute        # stamp for real
    python scripts/stamp_kernel_headers.py --execute --md   # only markdown
    python scripts/stamp_kernel_headers.py --execute --py   # only python
    python scripts/stamp_kernel_headers.py --execute --rs   # only rust
    python scripts/stamp_kernel_headers.py --execute --atp  # only atp
"""

from __future__ import annotations

import hashlib
import json
import re
import sys
from datetime import datetime, timezone
from pathlib import Path

# ---------------------------------------------------------------------------
# Constants
# ---------------------------------------------------------------------------

REPO_ROOT = Path(__file__).resolve().parent.parent
KERNEL_ROOT = REPO_ROOT / "anomalon_kernel"
MANIFEST_PATH = KERNEL_ROOT / ".intelligence" / ".knowledge" / "file_manifest.jsonl"

SKIP_DIRS: frozenset[str] = frozenset({
    "__pycache__", ".git", "node_modules", ".venv", "venv",
    "_archived", ".lake", "build", "dist",
})

# Directories whose files should not have headers injected (build artifacts)
SKIP_ARTIFACT_DIRS: frozenset[str] = frozenset({
    ".lake",
})

NOW = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _write_lf(path: Path, content: str) -> None:
    """Write content with LF line endings (compatible with Python 3.8+)."""
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write(content)


# ---------------------------------------------------------------------------
# Hashing
# ---------------------------------------------------------------------------

def compute_sha3_body(body: str) -> str:
    """SHA3-256 of the body content (below frontmatter closer)."""
    return hashlib.sha3_256(body.encode("utf-8")).hexdigest()


def normalize(content: str) -> str:
    return content.replace("\r\n", "\n").replace("\r", "\n")


# ---------------------------------------------------------------------------
# Markdown stamping
# ---------------------------------------------------------------------------

MD_FRONTMATTER_RE = re.compile(
    r"^--- yaml\n(.*?)\n---\n",
    re.DOTALL,
)

# Matches any standard YAML frontmatter (--- ... ---) that is NOT our --- yaml format.
# Used to strip legacy/duplicate headers before stamping.
LEGACY_FRONTMATTER_RE = re.compile(
    r"^---\n(.*?)\n---\n",
    re.DOTALL,
)

MD_CONTENT_HASH_RE = re.compile(r"^content_hash:\s*\S+\s*$", re.MULTILINE)
MD_VERSION_RE = re.compile(r"^version:\s*\d+\s*$", re.MULTILINE)


def _strip_legacy_frontmatter(content: str) -> str:
    """Strip any leading --- ... --- frontmatter blocks that are NOT --- yaml.

    Handles chained blocks (e.g. old header followed by agent metadata block).
    """
    while content.startswith("---\n"):
        m = LEGACY_FRONTMATTER_RE.match(content)
        if m:
            content = content[m.end():]
        else:
            break
    return content


def extract_md_body(content: str) -> str:
    """Get body below frontmatter closer."""
    if not content.startswith("--- yaml\n"):
        return content
    m = MD_FRONTMATTER_RE.match(content)
    if m:
        return content[m.end():]
    return content


def _deduplicate_fm_fields(fm: str) -> str:
    """Remove duplicate YAML fields from frontmatter, keeping the last occurrence."""
    seen: dict[str, str] = {}
    order: list[str] = []
    for line in fm.splitlines():
        m = re.match(r"^(\w[\w_]*):\s", line)
        if m:
            key = m.group(1)
            if key not in seen:
                order.append(key)
            seen[key] = line
        else:
            # Non-field line (blank, continuation) — keep as-is via a unique key
            uid = f"__raw_{len(order)}"
            order.append(uid)
            seen[uid] = line
    return "\n".join(seen[k] for k in order)


def _normalize_file_location(fm: str, path: Path) -> str:
    """Ensure file_location uses forward slashes only."""
    def _fix_loc(m: re.Match) -> str:
        loc = m.group(1).replace("\\", "/")
        return f"file_location: {loc}"
    return re.sub(r"file_location:\s*(.+)", _fix_loc, fm)


def stamp_md_file(path: Path) -> dict | None:
    """Stamp a markdown file. Returns manifest entry or None if skipped."""
    content = normalize(path.read_text(encoding="utf-8", errors="replace"))

    if content.startswith("--- yaml\n"):
        # Has our frontmatter — check if content_hash already present
        m = MD_FRONTMATTER_RE.match(content)
        if not m:
            return None

        frontmatter = m.group(1)
        body = content[m.end():]

        # Strip any legacy --- ... --- blocks sitting below our header
        body = _strip_legacy_frontmatter(body)

        body_hash = compute_sha3_body(body)

        # Deduplicate fields (e.g. double version:) and fix file_location slashes
        frontmatter = _deduplicate_fm_fields(frontmatter)
        frontmatter = _normalize_file_location(frontmatter, path)

        if MD_CONTENT_HASH_RE.search(frontmatter):
            # Already has content_hash — update it
            old_hash = re.search(r"content_hash:\s*(\S+)", frontmatter).group(1)
            if old_hash == body_hash:
                # Already correct — just return manifest entry
                version = 1
                vm = re.search(r"version:\s*(\d+)", frontmatter)
                if vm:
                    version = int(vm.group(1))
                status = "Goo"
                sm = re.search(r"status:\s*(\S+)", frontmatter)
                if sm:
                    status = sm.group(1)
                # Still rewrite if file_location was fixed or fields were deduped
                new_content = f"--- yaml\n{frontmatter}\n---\n{body}"
                _write_lf(path, new_content)
                return _make_entry(path, body_hash, version, status)
            # Hash changed — update
            new_fm = re.sub(
                r"content_hash:\s*\S+",
                f"content_hash: {body_hash}",
                frontmatter,
            )
            if MD_VERSION_RE.search(new_fm):
                old_ver = int(re.search(r"version:\s*(\d+)", new_fm).group(1))
                new_fm = re.sub(
                    r"version:\s*\d+",
                    f"version: {old_ver + 1}",
                    new_fm,
                )
                version = old_ver + 1
            else:
                new_fm += "\nversion: 1"
                version = 1
            new_content = f"--- yaml\n{new_fm}\n---\n{body}"
            _write_lf(path, new_content)
            status = "Goo"
            sm = re.search(r"status:\s*(\S+)", new_fm)
            if sm:
                status = sm.group(1)
            return _make_entry(path, body_hash, version, status)
        else:
            # Has frontmatter but no content_hash — inject it
            new_fm = frontmatter.rstrip() + f"\ncontent_hash: {body_hash}\nversion: 1"
            new_content = f"--- yaml\n{new_fm}\n---\n{body}"
            _write_lf(path, new_content)
            status = "Goo"
            sm = re.search(r"status:\s*(\S+)", new_fm)
            if sm:
                status = sm.group(1)
            return _make_entry(path, body_hash, 1, status)
    else:
        # No --- yaml header — strip any legacy frontmatter before injecting
        body = _strip_legacy_frontmatter(content)
        body_hash = compute_sha3_body(body)
        slug = path.stem.replace(" ", "_").replace("-", "_").lower()
        rel_dir = "~/" + str(path.parent.relative_to(REPO_ROOT)).replace("\\", "/") + "/"

        header = (
            f"--- yaml\n"
            f"title: {slug}\n"
            f"file_name: {path.name}\n"
            f"file_location: {rel_dir}\n"
            f"status: Goo\n"
            f"invariance_level: Tier 8\n"
            f"logic_system: Unclassified\n"
            f"substrate: Markdown\n"
            f"content_hash: {body_hash}\n"
            f"version: 1\n"
            f"---\n"
        )
        new_content = header + body
        _write_lf(path, new_content)
        return _make_entry(path, body_hash, 1, "Goo")


# ---------------------------------------------------------------------------
# Python stamping
# ---------------------------------------------------------------------------

PY_HEADER_RE = re.compile(
    r'^"""\n--- yaml\n(.*?)\n---\n"""',
    re.DOTALL,
)


def stamp_py_file(path: Path) -> dict | None:
    """Stamp a Python file. Returns manifest entry or None if skipped."""
    content = normalize(path.read_text(encoding="utf-8", errors="replace"))

    m = PY_HEADER_RE.match(content)
    if not m:
        # No sovereign header — compute hash of entire file for manifest-only tracking
        body_hash = compute_sha3_body(content)
        return _make_entry(path, body_hash, 1, "Goo")

    frontmatter = m.group(1)
    body = content[m.end():]
    body_hash = compute_sha3_body(body)

    if "content_hash:" in frontmatter:
        # Already has content_hash — verify/update
        old_hash = re.search(r"content_hash:\s*(\S+)", frontmatter).group(1)
        if old_hash == body_hash:
            version = 1
            vm = re.search(r"version:\s*(\d+)", frontmatter)
            if vm:
                version = int(vm.group(1))
            status = "Goo"
            sm = re.search(r"status:\s*(\S+)", frontmatter)
            if sm:
                status = sm.group(1)
            return _make_entry(path, body_hash, version, status)

        new_fm = re.sub(r"content_hash:\s*\S+", f"content_hash: {body_hash}", frontmatter)
        if re.search(r"version:\s*\d+", new_fm):
            old_ver = int(re.search(r"version:\s*(\d+)", new_fm).group(1))
            new_fm = re.sub(r"version:\s*\d+", f"version: {old_ver + 1}", new_fm)
            version = old_ver + 1
        else:
            new_fm += f"\nversion: 1"
            version = 1
        new_content = f'"""\n--- yaml\n{new_fm}\n---\n"""{body}'
        _write_lf(path, new_content)
        status = "Goo"
        sm = re.search(r"status:\s*(\S+)", new_fm)
        if sm:
            status = sm.group(1)
        return _make_entry(path, body_hash, version, status)
    else:
        # Has header but no content_hash — inject
        new_fm = frontmatter.rstrip() + f"\ncontent_hash: {body_hash}\nversion: 1"
        new_content = f'"""\n--- yaml\n{new_fm}\n---\n"""{body}'
        _write_lf(path, new_content)
        status = "Goo"
        sm = re.search(r"status:\s*(\S+)", new_fm)
        if sm:
            status = sm.group(1)
        return _make_entry(path, body_hash, 1, status)


# ---------------------------------------------------------------------------
# Rust stamping  (//! doc-comment headers)
# ---------------------------------------------------------------------------

RS_HEADER_RE = re.compile(
    r"^((?://! [^\n]*\n)+)",  # one or more //! lines at file start
)

RS_FRONTMATTER_RE = re.compile(
    r"^//! --- yaml\n((?://! [^\n]*\n)*?)//! ---\n",
)


def _parse_rs_frontmatter(block: str) -> str:
    """Strip leading '//! ' prefix from each frontmatter line."""
    lines = []
    for line in block.splitlines():
        stripped = line.removeprefix("//! ").removeprefix("//!")
        lines.append(stripped)
    return "\n".join(lines)


def _rebuild_rs_frontmatter(fm_text: str) -> str:
    """Re-wrap plain frontmatter text with //! prefixes."""
    lines = []
    for line in fm_text.splitlines():
        if line:
            lines.append(f"//! {line}")
        else:
            lines.append("//!")
    return "\n".join(lines) + "\n"


def stamp_rs_file(path: Path) -> dict | None:
    """Stamp a Rust file. Returns manifest entry or None if skipped."""
    content = normalize(path.read_text(encoding="utf-8", errors="replace"))

    m = RS_FRONTMATTER_RE.match(content)
    if not m:
        # No sovereign header — manifest-only (do NOT inject into .rs)
        body_hash = compute_sha3_body(content)
        return _make_entry(path, body_hash, 1, "Goo")

    fm_raw = m.group(1)
    frontmatter = _parse_rs_frontmatter(fm_raw)
    body = content[m.end():]
    body_hash = compute_sha3_body(body)

    if "content_hash:" in frontmatter:
        old_hash = re.search(r"content_hash:\s*(\S+)", frontmatter).group(1)
        if old_hash == body_hash:
            version = 1
            vm = re.search(r"version:\s*(\d+)", frontmatter)
            if vm:
                version = int(vm.group(1))
            status = "Goo"
            sm = re.search(r"status:\s*(\S+)", frontmatter)
            if sm:
                status = sm.group(1)
            return _make_entry(path, body_hash, version, status)
        # Hash changed — update
        new_fm = re.sub(r"content_hash:\s*\S+", f"content_hash: {body_hash}", frontmatter)
        if re.search(r"version:\s*\d+", new_fm):
            old_ver = int(re.search(r"version:\s*(\d+)", new_fm).group(1))
            new_fm = re.sub(r"version:\s*\d+", f"version: {old_ver + 1}", new_fm)
            version = old_ver + 1
        else:
            new_fm += "\nversion: 1"
            version = 1
        new_content = f"//! --- yaml\n{_rebuild_rs_frontmatter(new_fm)}//! ---\n{body}"
        _write_lf(path, new_content)
        status = "Goo"
        sm = re.search(r"status:\s*(\S+)", new_fm)
        if sm:
            status = sm.group(1)
        return _make_entry(path, body_hash, version, status)
    else:
        # Has header but no content_hash — inject
        new_fm = frontmatter.rstrip() + f"\ncontent_hash: {body_hash}\nversion: 1"
        new_content = f"//! --- yaml\n{_rebuild_rs_frontmatter(new_fm)}//! ---\n{body}"
        _write_lf(path, new_content)
        status = "Goo"
        sm = re.search(r"status:\s*(\S+)", new_fm)
        if sm:
            status = sm.group(1)
        return _make_entry(path, body_hash, 1, status)


# ---------------------------------------------------------------------------
# ATP stamping  (// comment headers)
# ---------------------------------------------------------------------------

ATP_FRONTMATTER_RE = re.compile(
    r"^// --- yaml\n((?:// [^\n]*\n)*?)// ---\n",
)


def _parse_atp_frontmatter(block: str) -> str:
    """Strip leading '// ' prefix from each frontmatter line."""
    lines = []
    for line in block.splitlines():
        stripped = line.removeprefix("// ").removeprefix("//")
        lines.append(stripped)
    return "\n".join(lines)


def _rebuild_atp_frontmatter(fm_text: str) -> str:
    """Re-wrap plain frontmatter text with // prefixes."""
    lines = []
    for line in fm_text.splitlines():
        if line:
            lines.append(f"// {line}")
        else:
            lines.append("//")
    return "\n".join(lines) + "\n"


def stamp_atp_file(path: Path) -> dict | None:
    """Stamp an .atp file. Returns manifest entry or None if skipped."""
    content = normalize(path.read_text(encoding="utf-8", errors="replace"))

    m = ATP_FRONTMATTER_RE.match(content)
    if not m:
        # No sovereign header — manifest-only (do NOT inject into .atp)
        body_hash = compute_sha3_body(content)
        return _make_entry(path, body_hash, 1, "Goo")

    fm_raw = m.group(1)
    frontmatter = _parse_atp_frontmatter(fm_raw)
    body = content[m.end():]
    body_hash = compute_sha3_body(body)

    if "content_hash:" in frontmatter:
        old_hash = re.search(r"content_hash:\s*(\S+)", frontmatter).group(1)
        if old_hash == body_hash:
            version = 1
            vm = re.search(r"version:\s*(\d+)", frontmatter)
            if vm:
                version = int(vm.group(1))
            status = "Goo"
            sm = re.search(r"status:\s*(\S+)", frontmatter)
            if sm:
                status = sm.group(1)
            return _make_entry(path, body_hash, version, status)
        new_fm = re.sub(r"content_hash:\s*\S+", f"content_hash: {body_hash}", frontmatter)
        if re.search(r"version:\s*\d+", new_fm):
            old_ver = int(re.search(r"version:\s*(\d+)", new_fm).group(1))
            new_fm = re.sub(r"version:\s*\d+", f"version: {old_ver + 1}", new_fm)
            version = old_ver + 1
        else:
            new_fm += "\nversion: 1"
            version = 1
        new_content = f"// --- yaml\n{_rebuild_atp_frontmatter(new_fm)}// ---\n{body}"
        _write_lf(path, new_content)
        status = "Goo"
        sm = re.search(r"status:\s*(\S+)", new_fm)
        if sm:
            status = sm.group(1)
        return _make_entry(path, body_hash, version, status)
    else:
        new_fm = frontmatter.rstrip() + f"\ncontent_hash: {body_hash}\nversion: 1"
        new_content = f"// --- yaml\n{_rebuild_atp_frontmatter(new_fm)}// ---\n{body}"
        _write_lf(path, new_content)
        status = "Goo"
        sm = re.search(r"status:\s*(\S+)", new_fm)
        if sm:
            status = sm.group(1)
        return _make_entry(path, body_hash, 1, status)


# ---------------------------------------------------------------------------
# Manifest
# ---------------------------------------------------------------------------

def _make_entry(path: Path, content_hash: str, version: int, status: str) -> dict:
    try:
        rel = str(path.relative_to(REPO_ROOT))
    except ValueError:
        rel = str(path)
    # Normalize to forward slashes
    rel = rel.replace("\\", "/")
    return {
        "path": rel,
        "content_hash": content_hash,
        "version": version,
        "timestamp": NOW,
        "status": status,
    }


def should_skip(path: Path) -> bool:
    parts = set(path.parts)
    return bool(parts & SKIP_DIRS)


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main() -> None:
    execute = "--execute" in sys.argv
    # If any type flag is given, only do those types; otherwise do all
    type_flags = {"--md", "--py", "--rs", "--atp"}
    any_type_flag = bool(type_flags & set(sys.argv))
    do_md = "--md" in sys.argv or not any_type_flag
    do_py = "--py" in sys.argv or not any_type_flag
    do_rs = "--rs" in sys.argv or not any_type_flag
    do_atp = "--atp" in sys.argv or not any_type_flag

    mode = "EXECUTE" if execute else "DRY RUN"
    print(f"[Stamper] Mode: {mode}")
    print(f"[Stamper] Kernel: {KERNEL_ROOT}")
    types_str = " ".join(
        t for t, on in [("MD", do_md), ("PY", do_py), ("RS", do_rs), ("ATP", do_atp)] if on
    )
    print(f"[Stamper] Types: {types_str}")

    entries: list[dict] = []
    stats = {
        "md_stamped": 0, "md_skipped": 0,
        "py_stamped": 0, "py_skipped": 0,
        "rs_stamped": 0, "rs_skipped": 0,
        "atp_stamped": 0, "atp_skipped": 0,
        "errors": 0,
    }

    # Collect files
    md_files = sorted(KERNEL_ROOT.rglob("*.md")) if do_md else []
    py_files = sorted(KERNEL_ROOT.rglob("*.py")) if do_py else []
    rs_files = sorted(KERNEL_ROOT.rglob("*.rs")) if do_rs else []
    atp_files = sorted(KERNEL_ROOT.rglob("*.atp")) if do_atp else []

    # Filter
    md_files = [f for f in md_files if not should_skip(f)]
    py_files = [f for f in py_files if not should_skip(f)]
    rs_files = [f for f in rs_files if not should_skip(f)]
    atp_files = [f for f in atp_files if not should_skip(f)]

    total = len(md_files) + len(py_files) + len(rs_files) + len(atp_files)
    print(
        f"[Stamper] Found {len(md_files)} .md + {len(py_files)} .py"
        f" + {len(rs_files)} .rs + {len(atp_files)} .atp = {total} files"
    )

    for path in md_files:
        try:
            if execute:
                entry = stamp_md_file(path)
            else:
                # Dry run — just compute what would happen
                content = normalize(path.read_text(encoding="utf-8", errors="replace"))
                body = extract_md_body(content)
                body_hash = compute_sha3_body(body)
                entry = _make_entry(path, body_hash, 1, "Goo")

            if entry:
                entries.append(entry)
                stats["md_stamped"] += 1
            else:
                stats["md_skipped"] += 1
        except Exception as e:
            stats["errors"] += 1
            print(f"  [ERR] {path}: {e}")

    for path in py_files:
        try:
            if execute:
                entry = stamp_py_file(path)
            else:
                content = normalize(path.read_text(encoding="utf-8", errors="replace"))
                body_hash = compute_sha3_body(content)
                entry = _make_entry(path, body_hash, 1, "Goo")

            if entry:
                entries.append(entry)
                stats["py_stamped"] += 1
            else:
                stats["py_skipped"] += 1
        except Exception as e:
            stats["errors"] += 1
            print(f"  [ERR] {path}: {e}")

    for path in rs_files:
        try:
            if execute:
                entry = stamp_rs_file(path)
            else:
                content = normalize(path.read_text(encoding="utf-8", errors="replace"))
                body_hash = compute_sha3_body(content)
                entry = _make_entry(path, body_hash, 1, "Goo")

            if entry:
                entries.append(entry)
                stats["rs_stamped"] += 1
            else:
                stats["rs_skipped"] += 1
        except Exception as e:
            stats["errors"] += 1
            print(f"  [ERR] {path}: {e}")

    for path in atp_files:
        try:
            if execute:
                entry = stamp_atp_file(path)
            else:
                content = normalize(path.read_text(encoding="utf-8", errors="replace"))
                body_hash = compute_sha3_body(content)
                entry = _make_entry(path, body_hash, 1, "Goo")

            if entry:
                entries.append(entry)
                stats["atp_stamped"] += 1
            else:
                stats["atp_skipped"] += 1
        except Exception as e:
            stats["errors"] += 1
            print(f"  [ERR] {path}: {e}")

    # Write manifest
    if execute and entries:
        MANIFEST_PATH.parent.mkdir(parents=True, exist_ok=True)
        with open(MANIFEST_PATH, "w", encoding="utf-8", newline="\n") as f:
            for entry in entries:
                f.write(json.dumps(entry, separators=(",", ":")) + "\n")
        print(f"[Stamper] Wrote {len(entries)} entries to {MANIFEST_PATH}")

    print(f"\n{'='*60}")
    print(f"[Stamper] SUMMARY ({mode})")
    print(f"  MD stamped:   {stats['md_stamped']}")
    print(f"  MD skipped:   {stats['md_skipped']}")
    print(f"  PY stamped:   {stats['py_stamped']}")
    print(f"  PY skipped:   {stats['py_skipped']}")
    print(f"  RS stamped:   {stats['rs_stamped']}")
    print(f"  RS skipped:   {stats['rs_skipped']}")
    print(f"  ATP stamped:  {stats['atp_stamped']}")
    print(f"  ATP skipped:  {stats['atp_skipped']}")
    print(f"  Errors:       {stats['errors']}")
    print(f"  Manifest:     {len(entries)} entries")
    print(f"{'='*60}")


if __name__ == "__main__":
    main()
