"""Reconstruct the GR source inventory from the Git revision in the triage register."""

from __future__ import annotations

import argparse
import hashlib
import re
import subprocess
from pathlib import Path

EXPERIMENT = Path(__file__).resolve().parents[1]
REPO = EXPERIMENT.parents[2]
TRIAGE = EXPERIMENT / "SOURCE_TRIAGE_2026-11-28.md"
DEFAULT_OUTPUT = REPO / "code/rust/physics_inventory/gr_source_inventory_2026-11-28.md"


def inventory_text() -> str:
    """Enumerate and hash the pinned blobs, checking all per-path totals."""
    triage = TRIAGE.read_text(encoding="utf-8")
    base = re.search(r"\(branched from `origin/main` `([0-9a-f]{40})`\)", triage)
    if base is None:
        raise ValueError("Missing integration base in the source triage register")
    revision = base[1]
    sources = re.findall(
        r"^\| (\d+) \| `([^`]+)` \| (\d+) \| ([\d,]+) \|", triage, re.MULTILINE
    )
    if len(sources) != 11:
        raise ValueError(f"Expected 11 source paths, found {len(sources)}")

    files = sum(int(count) for _, _, count, _ in sources)
    size = sum(int(byte_count.replace(",", "")) for _, _, _, byte_count in sources)
    lines = [
        "# GR Physics Source Inventory (2026-11-28)",
        "",
        "**AuthorityEffect:** None.",
        "",
        f"Reconstructed from Git revision `{revision}` using the 11 paths in the triage register.",
        "File hashes and line counts were computed from the Git blob bytes.",
        "",
        "## 1. Source snapshot",
        "",
        f"Integration base recorded in `{TRIAGE.name}` at `{revision}`.",
        "",
        "## 2. Coverage",
        "",
        f"{files:,} files across {len(sources)} source paths, totaling {size:,} bytes.",
        "",
        "| # | Source path | Files | Bytes |",
        "|---:|---|---:|---:|",
    ]
    for number, source, count, byte_count in sources:
        lines.append(f"| {number} | `{source}` | {count} | {byte_count} |")

    lines.extend(["", "## 3. File inventory", ""])
    index = 0
    for number, source, count, byte_count in sources:
        rows = _source_rows(revision, source)
        expected_bytes = int(byte_count.replace(",", ""))
        if len(rows) != int(count) or sum(row[1] for row in rows) != expected_bytes:
            raise ValueError(f"Pinned Git counts disagree with the triage register for {source}")
        lines.extend([
            f"### 3.{number} `{source}`", "",
            "| # | Repository path | Bytes | Lines | SHA-256 |",
            "|---:|---|---:|---:|---|",
        ])
        for path, length, line_count, digest in rows:
            index += 1
            lines.append(f"| {index} | `{path}` | {length} | {line_count} | `{digest}` |")
        lines.append("")
    return "\n".join(lines)


def _source_rows(revision: str, source: str) -> list[tuple[str, int, int, str]]:
    tree = subprocess.check_output(
        ["git", "ls-tree", "-rz", revision, "--", source], cwd=REPO
    )
    entries = [row.split(b"\t", 1) for row in tree.split(b"\0") if row]
    object_ids = [meta.split()[2] for meta, _ in entries]
    result = subprocess.run(
        ["git", "cat-file", "--batch"],
        input=b"\n".join(object_ids) + b"\n",
        stdout=subprocess.PIPE,
        cwd=REPO,
        check=True,
    )
    rows = []
    offset = 0
    for oid, (_, raw_path) in zip(object_ids, entries, strict=True):
        end = result.stdout.index(b"\n", offset)
        object_id, kind, size = result.stdout[offset:end].split()
        if object_id != oid or kind != b"blob":
            raise ValueError(f"Expected a blob for {raw_path!r}")
        offset = end + 1
        data = result.stdout[offset : offset + int(size)]
        offset += len(data) + 1
        line_count = data.count(b"\n") + int(bool(data) and not data.endswith(b"\n"))
        rows.append((raw_path.decode(), len(data), line_count, hashlib.sha256(data).hexdigest()))
    return rows


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=DEFAULT_OUTPUT)
    output = parser.parse_args().output
    text = inventory_text()
    with output.open("x", encoding="utf-8", newline="\n") as handle:
        handle.write(text)
    print(output)


if __name__ == "__main__":
    main()
