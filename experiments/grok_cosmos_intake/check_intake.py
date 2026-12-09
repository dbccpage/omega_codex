"""Check the intake outputs against git, not against copied counts."""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = Path(__file__).resolve().parent
ROOTS = [
    "atlas/papers/000_anomalon_cosmos",
    "dag/derivations",
    "fm/lean/AnomalonCosmos",
    "code/rust/wdp",
]
REQUIRED = [
    "path",
    "revision",
    "content_id",
    "source_identity",
    "review_role",
    "coverage",
    "key_findings",
    "map_placement",
]
SCALES = {"galactic", "constellation", "system", "stellar", "molecular", "quark"}
KINDS = {
    "derivation",
    "supplied_terms",
    "formalization",
    "implementation",
    "checking",
    "transport",
    "composition",
    "counterexample",
    "historical_provenance",
    "proposed_connection",
}
FIVE = [
    "Statement",
    "Holds On",
    "Discharges / Extends",
    "Counterexamples / Excluded Scope",
    "Lean / Rust / Receipt Pointers",
]


def git(*args: str) -> str:
    return subprocess.check_output(
        ["git", "-C", str(ROOT), *args],
        text=True,
        encoding="utf-8",
        errors="replace",
    )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--revision",
        default=None,
        help="Git revision to check against (defaults to STAR_MAP.json pinned revision).",
    )
    args = parser.parse_args()
    star = json.loads((OUT / "STAR_MAP.json").read_text(encoding="utf-8"))
    revision = args.revision or star["revision"]
    resolved = git("rev-parse", "--verify", revision).strip()
    if resolved != revision:
        raise SystemExit(f"revision {revision} resolved to {resolved}")
    listed = [
        line.replace("\\", "/")
        for line in git("ls-tree", "-r", "--name-only", revision, "--", *ROOTS).splitlines()
        if line.strip()
    ]
    raw_lines = (OUT / "CORPUS_REVIEW.jsonl").read_text(encoding="utf-8").splitlines()
    rows = [json.loads(line) for line in raw_lines if line.strip()]
    paths = [row["path"] for row in rows]
    if len(paths) != len(set(paths)):
        raise SystemExit("duplicate corpus paths")
    if set(paths) != set(listed):
        missing = set(listed) - set(paths)
        extra = set(paths) - set(listed)
        raise SystemExit(f"path mismatch missing={len(missing)} extra={len(extra)}")
    for row in rows:
        for key in REQUIRED:
            if key not in row:
                raise SystemExit(f"{row.get('path')} missing {key}")
        if row["revision"] != revision:
            raise SystemExit(f"revision mismatch on {row['path']}")
        if not isinstance(row["key_findings"], str):
            raise SystemExit(f"key_findings not a string on {row['path']}")
    if set(star["scales"]) != SCALES:
        raise SystemExit(f"scales {star['scales']}")
    if set(star["link_kinds"]) != KINDS:
        raise SystemExit(f"link kinds {star['link_kinds']}")
    statuses = set()
    used = set()
    for link in star["links"]:
        if link["kind"] not in KINDS:
            raise SystemExit(f"bad kind {link['kind']}")
        if link["status"] not in {"existing", "proposed"}:
            raise SystemExit(f"bad status {link['status']}")
        if link.get("citation_is_derivation") is not False:
            raise SystemExit("a link treated a citation as a derivation")
        statuses.add(link["status"])
        used.add(link["kind"])
    if statuses != {"existing", "proposed"}:
        raise SystemExit(f"need both link statuses, got {statuses}")
    if used != KINDS:
        raise SystemExit(f"unused kinds {KINDS - used}")
    if star["revision"] != revision:
        raise SystemExit("star map revision mismatch")
    claim_lines = (OUT / "CLAIM_AND_INTERFACE_INDEX.jsonl").read_text(encoding="utf-8").splitlines()
    claims = [json.loads(line) for line in claim_lines if line.strip()]
    five = 0
    for row in claims:
        if row.get("format") == "five_field":
            five += 1
            for key in FIVE:
                if not row.get(key):
                    raise SystemExit(f"{row.get('claim_id')} missing {key}")
    if five == 0:
        raise SystemExit("no five-field claims")
    handoff = (OUT / "GROK_COSMOS_HANDOFF.md").read_text(encoding="utf-8")
    queue = (OUT / "CONSTRUCTION_QUEUE.md").read_text(encoding="utf-8")
    blob = (handoff + "\n" + queue).casefold()
    for label in (
        "what the cosmos already contains",
        "best existing implementations",
        "shortest working assembly route",
        "exact interfaces",
        "existing checks",
        "new glue",
        "first-hour",
        "next useful extensions",
        "owe-05",
        revision,
    ):
        if label.casefold() not in blob:
            raise SystemExit(f"missing handoff/queue element {label}")
    if revision not in handoff:
        raise SystemExit("handoff does not cite HEAD")
    print(
        f"revision={revision} paths={len(listed)} rows={len(rows)} "
        f"claims={len(claims)} five_field={five} links={len(star['links'])} "
        f"nodes={len(star['nodes'])}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
