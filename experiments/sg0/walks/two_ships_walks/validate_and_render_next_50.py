#!/usr/bin/env python3
"""Validator and deterministic Markdown renderer for Two Ships Next 50.

This tool is strictly a schema validator and renderer for `004_next_50.yaml`
-> `003_next_50.md`. It is NOT a walk runner and makes zero model calls.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path
from typing import Any

import yaml

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[3]  # experiments/sg0/walks/two_ships_walks -> repo root

YAML_PATH = HERE / "004_next_50.yaml"
MD_PATH = HERE / "003_next_50.md"
CLAIM_LEDGER_PATH = HERE / "002_claim_ledger.json"
CONSOLIDATION_PATH = HERE / "005_source_consolidation.json"
RECORD_PATH = HERE / "001_research_record.md"

REQUIRED_STEP_FIELDS = [
    "id",
    "title",
    "parent_demand",
    "atlas_references",
    "prerequisite_claims",
    "supplied_terms",
    "forcing_demand",
    "principal_research_question",
    "proposed_operads",
    "relevant_antibodies",
    "expected_obstruction",
    "competing_approaches",
    "evidence_required",
    "admissible_lifts",
    "success_criterion",
    "failure_criterion",
    "basin_exit",
    "continuation",
    "verification_scope",
]

ALLOWED_BASINS = {"Symbol Game", "Antibody", "Operad", "Cross-examination"}
RETIRED_SUBDIRS = ["two_ships_walks_0", "two_ships_walks_ii", "two_ships_walks_iii"]

# Unjustified hype vocabulary check (matches prose words; excludes quotes/filenames/status tokens)
FORBIDDEN_WORDS_RE = re.compile(
    r"\b(proves|guarantees|mathematically\s+verifies|fundamentally|true\s+intelligence|"
    r"flawless|perfectly|obviously|weaponized)\b",
    re.IGNORECASE,
)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def load_yaml(path: Path) -> dict[str, Any]:
    with path.open("r", encoding="utf-8") as f:
        data = yaml.safe_load(f)
    if not isinstance(data, dict):
        raise ValueError(f"{path.name}: expected top-level mapping")
    return data


def load_json(path: Path) -> dict[str, Any]:
    with path.open("r", encoding="utf-8") as f:
        data = json.load(f)
    if not isinstance(data, dict):
        raise ValueError(f"{path.name}: expected top-level object")
    return data


def validate_all(doc: dict[str, Any]) -> list[str]:
    errors: list[str] = []

    ledger = load_json(CLAIM_LEDGER_PATH)
    consolidation = load_json(CONSOLIDATION_PATH)

    known_claims = {c["id"] for c in ledger.get("claims", [])}
    known_claims.update(r["id"] for r in ledger.get("refuted_claims_and_counterexamples", []))
    known_claims.update(o["id"] for o in ledger.get("operads", []))
    known_claims.update(a["id"] for a in ledger.get("antibodies", []))
    # Allow explicit atlas claim IDs and retained script filenames
    atlas_claim_re = re.compile(
        r"^(ANM|LGGR|TRC|OP|TS|TFQM|TFQ|CAW|QC|R\d|RN|IMG|MAJ|MSP|GIN|NF|CODA|OE|SG|ANA\d|CMP|CH|A-\d|P\d|BB-|[A-Za-z0-9_]+\.(py|lean))"
    )

    canonical_seats = set(doc.get("woland_seat_policy", {}).get("canonical_22_seats", []))
    if len(canonical_seats) != 22:
        errors.append(f"Expected 22 canonical Woland seats, found {len(canonical_seats)}")

    steps = doc.get("steps", [])
    if len(steps) != 50:
        errors.append(f"Expected exactly 50 steps, found {len(steps)}")
        return errors

    seen_ids: dict[str, int] = {}
    basin_streak = 0
    prev_basin = None

    for idx, step in enumerate(steps, start=1):
        expected_id = f"TS-NEXT-{idx:03d}"
        sid = step.get("id")
        if sid != expected_id:
            errors.append(f"Step {idx}: expected id {expected_id}, got {sid}")
        if step.get("step_number") != idx:
            errors.append(f"{sid}: expected step_number {idx}, got {step.get('step_number')}")
        seen_ids[sid] = idx

        # Required 19 contract fields
        for field in REQUIRED_STEP_FIELDS:
            val = step.get(field)
            if val is None or (isinstance(val, (str, list, dict)) and len(val) == 0):
                errors.append(f"{sid}: missing or empty required field '{field}'")

        # DAG check: strictly backward references only (guarantees acyclicity + valid IDs)
        for dep in step.get("depends_on_steps", []):
            if dep not in seen_ids:
                errors.append(f"{sid}: dependency '{dep}' is missing or forward-referencing")

        # Prerequisite claim check
        for cid in step.get("prerequisite_claims", []):
            if cid not in known_claims and not atlas_claim_re.match(cid):
                errors.append(f"{sid}: unknown prerequisite_claim '{cid}'")

        # Atlas path existence check
        for ref in step.get("atlas_references", []):
            if not (REPO_ROOT / ref).exists():
                errors.append(f"{sid}: atlas_reference does not exist: {ref}")

        # Source packet path existence check
        for sp in step.get("source_packet", []):
            if not (REPO_ROOT / sp).exists():
                errors.append(f"{sid}: source_packet path does not exist: {sp}")

        # Canonical Woland seats check
        seats = step.get("woland_seats", [])
        if not seats:
            errors.append(f"{sid}: woland_seats is empty")
        for seat in seats:
            if seat not in canonical_seats:
                errors.append(f"{sid}: non-canonical Woland seat '{seat}'")

        # Nano projection checks
        np = step.get("nano_projection", {})
        basin = np.get("basin")
        if basin not in ALLOWED_BASINS:
            errors.append(f"{sid}: invalid nano_projection.basin '{basin}'")
        if basin == prev_basin:
            basin_streak += 1
        else:
            basin_streak = 1
            prev_basin = basin
        if basin_streak > 3:
            errors.append(f"{sid}: basin streak {basin_streak} exceeds Nano max of 3 ({basin})")

    # Retired subdirectories must be gone
    for d in RETIRED_SUBDIRS:
        if (HERE / d).exists():
            errors.append(f"Retired subdirectory still exists: {d}")

    # Verify consolidation SHA-256 hashes for every retained/untouched file
    for entry in consolidation.get("files", []):
        loc = entry.get("canonical_location")
        expected_sha = entry.get("canonical_sha256")
        if loc is None:
            continue
        p = REPO_ROOT / loc
        if not p.exists():
            errors.append(f"Consolidation file missing at canonical_location: {loc}")
        else:
            actual_sha = sha256_file(p)
            if actual_sha != expected_sha:
                errors.append(f"SHA-256 mismatch for {loc}: expected {expected_sha}, got {actual_sha}")

    # Forbidden hype word scan on authored specs (excluding quoted lines)
    for target in (RECORD_PATH, YAML_PATH):
        text = target.read_text(encoding="utf-8")
        for lineno, line in enumerate(text.splitlines(), start=1):
            m = FORBIDDEN_WORDS_RE.search(line)
            if m:
                errors.append(f"Claim-hygiene word '{m.group(0)}' in {target.name}:{lineno}")

    return errors


def render_markdown(doc: dict[str, Any]) -> str:
    lines: list[str] = []
    lines.append("# Two Ships — The Next 50 (Generated View)")
    lines.append("")
    lines.append(
        "> **GENERATED FILE — DO NOT EDIT BY HAND.** "
        "Authoritative source: [`004_next_50.yaml`](004_next_50.yaml). "
        "Render/verify with `py -3.12 validate_and_render_next_50.py --render` / `--check`."
    )
    lines.append("")
    lines.append(f"**AuthorityEffect:** `{doc['authority_effect']}`  ")
    lines.append(f"**Execution Status:** `{doc['execution_status']}`  ")
    lines.append(f"**Base `origin/main` SHA:** `{doc['base_origin_main_sha']}`  ")
    lines.append(f"**Principal Research Question:** {doc['principal_research_question']}")
    lines.append("")
    lines.append("## 1. Ten-Block Expedition Overview")
    lines.append("")
    lines.append("| Block | Steps | Principal Objective |")
    lines.append("|---:|---|---|")
    for b in doc["blocks"]:
        lines.append(f"| {b['block']} | `{b['steps']}` | {b['title']} |")
    lines.append("")

    lines.append("## 2. Standing Fences")
    lines.append("")
    for f in doc["standing_fences"]:
        lines.append(f"- {f}")
    lines.append("")

    lines.append("## 3. Prerequisite and Obstruction Dependency Graph")
    lines.append("")
    lines.append("```mermaid")
    lines.append("flowchart TD")
    for b in doc["blocks"]:
        bid = f"B{b['block']}"
        label = f"Block {b['block']}: {b['title']} ({b['steps']})"
        lines.append(f'    {bid}["{label}"]')
    lines.append("    B1 --> B2")
    lines.append("    B2 --> B3")
    lines.append("    B2 --> B5")
    lines.append("    B3 --> B4")
    lines.append("    B3 --> B6")
    lines.append("    B5 --> B6")
    lines.append("    B6 --> B7")
    lines.append("    B7 --> B8")
    lines.append("    B8 --> B9")
    lines.append("    B4 --> B10")
    lines.append("    B9 --> B10")
    lines.append("    B2 -.->|\"anti-basin & stride\"| B9")
    lines.append("```")
    lines.append("")

    lines.append("## 4. Adaptive-Stride, Basin-Escape, and Milestone Contracts")
    lines.append("")
    asc = doc["adaptive_stride_contract"]
    lines.append(f"- **Adaptive stride:** `{asc['notation']}` (max unqualified `k = {asc['max_unqualified_stride_k']}`). {asc['rule']}")
    lines.append(f"  - Separate required fields: {', '.join(f'`{x}`' for x in asc['required_separate_records'])}.")
    bec = doc["basin_escape_contract"]
    lines.append(f"- **Basin-escape trigger:** {bec['trigger']}")
    lines.append(f"  - Hard rule: {bec['hard_rule']}")
    for opt in bec["escape_options"]:
        lines.append(f"  - Option: {opt}")
    mac = doc["milestone_audit_contract"]
    lines.append(f"- **5-step milestone audits:** {', '.join(f'`{s}`' for s in mac['audit_steps'])}.")
    lines.append(f"  - Independent dimensions: {', '.join(f'`{d}`' for d in mac['independent_dimensions'])}.")
    lines.append(f"  - Rule: {mac['rule']}")
    lines.append("")

    lines.append("## 5. SG0 / Omega Engine Nano 4-Column Projection")
    lines.append("")
    lines.append("| number | Basin | assignment | deliverable |")
    lines.append("|---:|---|---|---|")
    for s in doc["steps"]:
        np = s["nano_projection"]
        blind_tag = " [BLIND]" if np.get("blind") else ""
        assign = f"{s['id']}: {s['title']}{blind_tag} (`check={np['check_kind']}`, `k={s['stride_k']}`)"
        deliv = np["deliverable"].replace("|", "/")
        lines.append(f"| {s['step_number']} | {np['basin']} | {assign} | {deliv} |")
    lines.append("")

    lines.append("## 6. All 50 Step Specifications (`TS-NEXT-001` through `TS-NEXT-050`)")
    lines.append("")
    for s in doc["steps"]:
        lines.append(f"### {s['id']} — {s['title']}")
        lines.append("")
        lines.append(f"- **Block / Stride / Debts:** Block {s['block']} | `k={s['stride_k']}` | Debts: {', '.join(f'`{d}`' for d in s['debt_types'])}")
        lines.append(f"- **Parent demand:** {s['parent_demand']}")
        lines.append(f"- **Current frontier:** {s['current_frontier']}")
        lines.append(f"- **Depends on steps:** {', '.join(f'`{d}`' for d in s['depends_on_steps']) if s['depends_on_steps'] else 'none (root)'}")
        lines.append(f"- **Atlas references:** {', '.join(f'`{r}`' for r in s['atlas_references'])}")
        lines.append(f"- **Prerequisite claims:** {', '.join(f'`{c}`' for c in s['prerequisite_claims'])}")
        lines.append(f"- **Supplied terms:** {', '.join(f'`{t}`' for t in s['supplied_terms'])}")
        lines.append(f"- **Forcing demand:** {s['forcing_demand']}")
        lines.append(f"- **Principal research question:** {s['principal_research_question']}")
        lines.append(f"- **Expected information gain:** {s['expected_information_gain']}")
        lines.append(f"- **Reuse results:** {', '.join(f'`{r}`' for r in s['reuse_results'])}")
        lines.append(f"- **Proposed operads:** {', '.join(f'`{o}`' for o in s['proposed_operads'])}")
        lines.append(f"- **Relevant antibodies:** {', '.join(f'`{a}`' for a in s['relevant_antibodies'])}")
        lines.append(f"- **Expected obstruction:** {s['expected_obstruction']}")
        lines.append(f"- **Competing approaches:** {'; '.join(s['competing_approaches'])}")
        lines.append(f"- **Evidence required:** {s['evidence_required']}")
        lines.append(f"- **Admissible lifts:** {'; '.join(s['admissible_lifts'])}")
        lines.append(f"- **Success criterion:** {s['success_criterion']}")
        lines.append(f"- **Failure criterion:** {s['failure_criterion']}")
        lines.append(f"- **Basin exit:** {s['basin_exit']}")
        lines.append(f"- **Continuation:** {s['continuation']}")
        lines.append(f"- **Verification scope:** {s['verification_scope']}")
        lines.append(f"- **Source packet:** {', '.join(f'`{p}`' for p in s['source_packet'])}")
        lines.append(f"- **Woland seats:** {', '.join(s['woland_seats'])}")
        np = s["nano_projection"]
        lines.append(f"- **Nano projection:** Basin=`{np['basin']}`, check=`{np['check_kind']}`, blind=`{np.get('blind', False)}`")
        lines.append("")

    return "\n".join(lines).rstrip() + "\n"


def main() -> int:
    parser = argparse.ArgumentParser(description="Validate 004_next_50.yaml and render/check 003_next_50.md")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--render", action="store_true", help="Validate and write 003_next_50.md")
    mode.add_argument("--check", action="store_true", help="Validate and verify 003_next_50.md matches byte-for-byte")
    args = parser.parse_args()

    doc = load_yaml(YAML_PATH)
    errors = validate_all(doc)
    if errors:
        print(f"VALIDATION FAILED ({len(errors)} error(s)):", file=sys.stderr)
        for e in errors:
            print(f"  - {e}", file=sys.stderr)
        return 1

    rendered = render_markdown(doc)
    if args.render:
        MD_PATH.write_text(rendered, encoding="utf-8", newline="\n")
        print(f"PASS: validated 50 steps, ledgers, SHA-256 custody, and claim hygiene; rendered {MD_PATH.name} ({len(rendered.encode('utf-8'))} bytes)")
        return 0

    if not MD_PATH.exists():
        print(f"FAIL: {MD_PATH.name} does not exist; run --render first", file=sys.stderr)
        return 1
    actual = MD_PATH.read_text(encoding="utf-8")
    if actual != rendered:
        print(f"FAIL: {MD_PATH.name} diverges from {YAML_PATH.name}; re-run --render", file=sys.stderr)
        return 1

    print(f"PASS: {YAML_PATH.name}, {MD_PATH.name}, {CLAIM_LEDGER_PATH.name}, and {CONSOLIDATION_PATH.name} all validated cleanly (50/50 steps, byte-identical render).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
