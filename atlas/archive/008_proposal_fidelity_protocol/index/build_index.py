"""Build the Atlas 008 claim index from the checkout's PFP deposit.

Reads experiments/pfp. Does not rewrite the deposit. Writes claim_index.json
and INDEX.md beside this script.
"""

from __future__ import annotations

import hashlib
import json
import subprocess
from collections import Counter
from pathlib import Path

PROPOSAL_PIN = "f457e3accaafc44495c1251b64d11ae4df61f668"
PINNED_PATHS = [
    "experiments/pfp/IMPORT.md",
    "experiments/pfp/atlas/atlas_claim_ledger.json",
    "experiments/pfp/atlas/atlas_claim_matches.json",
    "experiments/pfp/atlas/atlas_manuscript_claims.json",
    "experiments/pfp/workflows/README.md",
]
PROPOSAL_COUNTS = {
    "manuscripts": 38,
    "ledger_entries": 1558,
    "research_workflows": 56,
    "manuscript_claims": 607,
    "matched": 250,
    "partial": 99,
    "gap": 258,
}

OMEGA_LINKS = [
    {
        "id": "DER-155",
        "relation": "proposed_bridge",
        "ledger": "atlas/atlas_claim_ledger.md#der-155",
        "lean": "lean4/WitnessedDifference/SignedGraphBalance.lean",
        "note": "cycle_parity_iff is the same XOR on one cycle. The omitted-summary distinction is not that theorem. No dossier path is mapped for DER-155.",
    },
    {
        "id": "DER-367",
        "relation": "proposed_bridge",
        "path": "dag/derivations/06_wdp/woland_final_candidate/README.md",
        "ledger": "atlas/atlas_claim_ledger.md#der-367",
        "note": "A report that drops one comparison does not decide two endings. Different objects from the triangle.",
    },
    {
        "id": "DER-368",
        "relation": "proposed_bridge",
        "path": "dag/derivations/06_wdp/woland_acceptance_successor/README.md",
        "ledger": "atlas/atlas_claim_ledger.md#der-368",
    },
    {
        "id": "DER-369",
        "relation": "proposed_bridge",
        "path": "dag/derivations/06_wdp/woland_successor_recheck/README.md",
        "ledger": "atlas/atlas_claim_ledger.md#der-369",
    },
    {
        "id": "DER-370",
        "relation": "proposed_bridge",
        "path": "dag/derivations/06_wdp/woland_newest_recheck/README.md",
        "ledger": "atlas/atlas_claim_ledger.md#der-370",
    },
    {
        "id": "DER-371",
        "relation": "proposed_bridge",
        "path": "dag/derivations/06_wdp/woland_selected_recheck_verdict/README.md",
        "ledger": "atlas/atlas_claim_ledger.md#der-371",
    },
    {
        "id": "DER-372",
        "relation": "proposed_bridge",
        "path": "dag/derivations/06_wdp/woland_first_binding_mismatch/README.md",
        "ledger": "atlas/atlas_claim_ledger.md#der-372",
    },
    {
        "id": "DER-14852",
        "relation": "proposed_bridge",
        "path": "dag/derivations/witnessed_difference/der_14850_learning_swarm_stage9.md",
        "lean": "lean4/WitnessedDifference/SwarmClaimLedgerContract.lean",
        "ledger": "atlas/atlas_claim_ledger.md#der-14852",
        "note": "Missing receipt refuses elevation. This run does not derive that contract.",
    },
]


def repo_root() -> Path:
    here = Path(__file__).resolve()
    for parent in here.parents:
        if (parent / "experiments" / "pfp" / "atlas" / "atlas_claim_ledger.json").is_file():
            return parent
    raise SystemExit("pfp ledger not found above the script")


def git(root: Path, *args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["git", *args],
        cwd=root,
        check=False,
        capture_output=True,
        text=True,
    )


def load(path: Path) -> dict:
    with path.open(encoding="utf-8") as handle:
        return json.load(handle)


def source_view(value: object) -> dict | None:
    if not isinstance(value, dict):
        return None
    return {key: value.get(key) for key in ("path", "line", "sha256", "kind")}


def match_view(value: object) -> dict | None:
    if not isinstance(value, dict):
        return None
    proposed = value.get("proposed_derivation")
    if proposed is None:
        proposed = value.get("proposed_derivation_file")
    return {
        "verdict": value.get("verdict"),
        "nodes": value.get("nodes") or [],
        "relation": value.get("relation"),
        "note": value.get("note"),
        "partial_evidence": value.get("partial_evidence"),
        "proposed_derivation": proposed,
    }


def manuscript_passage(pfp_root: Path, source: object) -> str | None:
    if not isinstance(source, dict) or source.get("kind") != "manuscript":
        return None
    rel = source.get("path")
    line = source.get("line")
    cited = source.get("sha256")
    if not isinstance(rel, str) or not isinstance(line, int) or line < 1:
        return None
    if not isinstance(cited, str) or len(cited) != 64:
        return None
    raw = Path(rel)
    if raw.is_absolute() or raw.drive or raw.root:
        return None
    root = pfp_root.resolve()
    try:
        path = (root / raw).resolve()
    except (OSError, ValueError, RuntimeError):
        return None
    if not path.is_relative_to(root) or not path.is_file():
        return None
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != cited.lower():
        return None
    try:
        rows = data.decode("utf-8").splitlines()
    except UnicodeDecodeError:
        return None
    if line > len(rows):
        return None
    return rows[line - 1].strip()


def archive_claim(row: dict, pfp_root: Path) -> dict:
    source = row.get("source")
    return {
        "atlas_id": row.get("atlas_id"),
        "kind": "archive_claim",
        "local_id": row.get("local_id"),
        "statement": row.get("statement"),
        "source_passage": manuscript_passage(pfp_root, source),
        "section": row.get("section"),
        "status_text": row.get("status_text"),
        "evidence_text": row.get("evidence_text"),
        "limit_text": row.get("limit_text"),
        "other_text": row.get("other_text"),
        "status": row.get("status"),
        "source": source_view(source),
        "paper": row.get("paper"),
        "dag_node": row.get("dag_node"),
        "dependencies": match_view(row.get("match")),
        "omega_correspondence": "not_inferred",
    }


def dag_claim(row: dict) -> dict:
    return {
        "atlas_id": row.get("atlas_id"),
        "kind": "dag_claim",
        "statement": row.get("statement"),
        "source_passage": None,
        "section": None,
        "status_text": row.get("status_text"),
        "evidence_text": None,
        "limit_text": None,
        "other_text": None,
        "status": row.get("status_text"),
        "dag_kind": row.get("kind"),
        "paper": row.get("paper"),
        "dag_node": row.get("dag_node"),
        "area": row.get("area"),
        "source": None,
        "dependencies": [],
        "omega_correspondence": "not_inferred",
    }


def command_text(result: subprocess.CompletedProcess[str]) -> str | None:
    if result.returncode != 0:
        return None
    text = result.stdout.strip()
    return text or None


def numbered_dirs(path: Path) -> list[str]:
    if not path.is_dir():
        return []
    return sorted(
        child.name
        for child in path.iterdir()
        if child.is_dir() and len(child.name) > 4 and child.name[:3].isdigit() and child.name[3] == "_"
    )


def workflow_dirs(path: Path) -> list[str]:
    if not path.is_dir():
        return []
    names = []
    for child in path.iterdir():
        if not child.is_dir() or not child.name.startswith("wf"):
            continue
        digits = child.name[2:4]
        if digits.isdigit():
            names.append(child.name)
    return sorted(names, key=lambda name: int(name[2:4]))


def gap(name: str, proposal: int, measured: int) -> dict | None:
    if proposal == measured:
        return None
    return {"item": name, "proposal": proposal, "measured": measured}


def assemble_gaps(measured: dict, head: str | None, head_error: str) -> list:
    gaps = [
        item
        for item in (
            gap("manuscripts", PROPOSAL_COUNTS["manuscripts"], measured["manuscripts_in_ledger"]),
            gap("ledger_entries", PROPOSAL_COUNTS["ledger_entries"], measured["ledger_entries"]),
            gap("manuscript_claims", PROPOSAL_COUNTS["manuscript_claims"], measured["archive_claims"]),
            gap("matched", PROPOSAL_COUNTS["matched"], measured["matched"]),
            gap("partial", PROPOSAL_COUNTS["partial"], measured["partial"]),
            gap("gap", PROPOSAL_COUNTS["gap"], measured["gap"]),
            gap("research_workflows", PROPOSAL_COUNTS["research_workflows"], measured["research_workflows"]),
        )
        if item is not None
    ]
    ledger_verdicts = {
        "matched": measured["matched"],
        "partial": measured["partial"],
        "gap": measured["gap"],
    }
    if measured["match_file"] != ledger_verdicts:
        gaps.append(
            {
                "item": "match_file_vs_ledger",
                "proposal": "ledger verdicts",
                "measured": measured["match_file"],
            }
        )
    if head is None:
        gaps.append({"item": "git_rev_parse", "proposal": "HEAD", "measured": head_error})
    return gaps


def main() -> None:
    root = repo_root()
    pfp = root / "experiments" / "pfp"
    ledger = load(pfp / "atlas" / "atlas_claim_ledger.json")
    matches = load(pfp / "atlas" / "atlas_claim_matches.json")
    manuscript = load(pfp / "atlas" / "atlas_manuscript_claims.json")
    head_proc = git(root, "rev-parse", "HEAD")
    head = command_text(head_proc)
    pin_kind = command_text(git(root, "cat-file", "-t", PROPOSAL_PIN))
    ancestor = git(root, "merge-base", "--is-ancestor", PROPOSAL_PIN, "HEAD")
    pinned_diffs = []
    for rel in PINNED_PATHS:
        diff = git(root, "diff", "--quiet", PROPOSAL_PIN, "HEAD", "--", rel)
        pinned_diffs.append({"path": rel, "matches_pin": diff.returncode == 0})
    deposit_stat = git(root, "diff", "--shortstat", PROPOSAL_PIN, "HEAD", "--", "experiments/pfp").stdout.strip()
    readme = (pfp / "workflows" / "README.md").read_text(encoding="utf-8")
    workflows = workflow_dirs(pfp / "workflows")
    maintenance = [name for name in workflows if name.startswith("wf50")]
    research = [name for name in workflows if name not in maintenance]
    if "WF50 is a maintenance workflow" not in readme:
        maintenance_note = "README does not call WF50 maintenance"
    else:
        maintenance_note = "workflows/README.md calls WF50 a maintenance workflow"
    archive = ledger["archive_claims"]
    dag_rows = ledger["dag_claims"]
    verdicts = Counter(
        (row.get("match") or {}).get("verdict") if isinstance(row.get("match"), dict) else None
        for row in archive
    )
    match_file = Counter(row.get("verdict") for row in matches["results"])
    papers = ledger["papers"]
    disk_manuscripts = numbered_dirs(pfp / "atlas" / "archive" / "pfp") + numbered_dirs(
        pfp / "atlas" / "archive" / "non_pfp"
    )
    measured = {
        "manuscripts_in_ledger": len(papers),
        "numbered_manuscript_dirs": len(disk_manuscripts),
        "ledger_entries": len(archive) + len(dag_rows),
        "archive_claims": len(archive),
        "dag_claims": len(dag_rows),
        "correspondence_ledger_rows": ledger.get("correspondence", {}).get("ledger_rows"),
        "matched": verdicts.get("matched", 0),
        "partial": verdicts.get("partial", 0),
        "gap": verdicts.get("gap", 0),
        "match_file_rows": len(matches["results"]),
        "match_file": dict(match_file),
        "research_workflows": len(research),
        "maintenance_workflows": maintenance,
        "workflow_dirs": len(workflows),
        "hand_extracted_manuscript_papers": len(manuscript.get("papers", [])),
    }
    gaps = assemble_gaps(measured, head, head_proc.stderr.strip())
    claims = [archive_claim(row, pfp) for row in archive]
    claims.extend(dag_claim(row) for row in dag_rows)
    out_dir = Path(__file__).resolve().parent
    index = {
        "schema": "atlas008.pfp-claim-index.v1",
        "AuthorityEffect": "None",
        "proposal_pin": PROPOSAL_PIN,
        "measured_commit": head,
        "proposal_pin_object": pin_kind,
        "proposal_pin_is_ancestor_of_head": ancestor.returncode == 0,
        "checkout_byte_identical_to_pin": head == PROPOSAL_PIN,
        "pinned_source_files": pinned_diffs,
        "experiments_pfp_diff_shortstat": deposit_stat,
        "maintenance_note": maintenance_note,
        "measured": measured,
        "proposal_counts": PROPOSAL_COUNTS,
        "gaps": gaps,
        "omega_review": "separate_from_pfp_verdicts",
        "omega_links": OMEGA_LINKS,
        "workflows": {
            "research": research,
            "maintenance": maintenance,
        },
        "papers": [
            {
                "paper": paper.get("paper"),
                "series": paper.get("series"),
                "number": paper.get("number"),
                "prefix": paper.get("prefix"),
                "claims": paper.get("claims"),
                "ledgers": paper.get("ledgers"),
            }
            for paper in papers
        ],
        "claims": claims,
    }
    json_path = out_dir / "claim_index.json"
    json_path.write_text(json.dumps(index, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    lines = [
        "# Claim index",
        "",
        "AuthorityEffect: None.",
        "",
        "Generated from the checkout's `experiments/pfp` ledger. PFP match verdicts are correspondence inside that deposit. They are not Omega DAG statuses.",
        "",
        f"- Proposal pin: `{PROPOSAL_PIN}`",
        f"- Measured commit: `{head}`",
        f"- Checkout byte-identical to the pin: {str(head == PROPOSAL_PIN).lower()}",
        f"- Pin is an ancestor of HEAD: {str(ancestor.returncode == 0).lower()}",
        f"- `experiments/pfp` diff against the pin: {deposit_stat or 'empty'}",
        "- Pinned ledger files compared with the pin: "
        + ", ".join(f"{row['path'].split('/')[-1]}={'match' if row['matches_pin'] else 'diff'}" for row in pinned_diffs),
        "",
        "## Counts",
        "",
        "| Item | Proposal | Measured |",
        "| --- | ---: | ---: |",
        f"| Manuscripts in the ledger | {PROPOSAL_COUNTS['manuscripts']} | {measured['manuscripts_in_ledger']} |",
        f"| Ledger rows (archive + dag) | {PROPOSAL_COUNTS['ledger_entries']} | {measured['ledger_entries']} |",
        f"| Manuscript claims | {PROPOSAL_COUNTS['manuscript_claims']} | {measured['archive_claims']} |",
        f"| Matched | {PROPOSAL_COUNTS['matched']} | {measured['matched']} |",
        f"| Partial | {PROPOSAL_COUNTS['partial']} | {measured['partial']} |",
        f"| Gap | {PROPOSAL_COUNTS['gap']} | {measured['gap']} |",
        f"| Research workflows | {PROPOSAL_COUNTS['research_workflows']} | {measured['research_workflows']} |",
        f"| Maintenance | WF50 | {', '.join(maintenance) or 'none'} |",
        "",
        f"Numbered manuscript directories on disk: {measured['numbered_manuscript_dirs']}. Hand-extracted manuscript papers: {measured['hand_extracted_manuscript_papers']}. Those six papers are already inside the archive claims; they are not extra ledger rows.",
        "",
        f"Gaps: {len(gaps)}.",
    ]
    if gaps:
        for item in gaps:
            lines.append(f"- {item['item']}: proposal {item['proposal']}, measured {item['measured']}")
    else:
        lines.append("No numeric gap against the proposal counts above. WF50 is indexed separately and is not one of the 56 research workflows.")
    lines.extend(
        [
            "",
            "## Regenerate",
            "",
            "From the Omega Codex root:",
            "",
            "```sh",
            "python -B atlas/archive/008_proposal_fidelity_protocol/index/build_index.py",
            "```",
            "",
            "The JSON index keeps each original atlas id, statement, section, status text, evidence text, limit text, other text, source path, line, and sha256 when the ledger has them. A manuscript row keeps the cited line as `source_passage` only when that path stays inside the deposit and the file bytes match the cited sha256. Match notes and `partial_evidence` stay on the dependency object. Dag rows with no manuscript source keep `source: null`.",
            "",
        ]
    )
    (out_dir / "INDEX.md").write_text("\n".join(lines), encoding="utf-8")
    print(f"wrote {json_path}")
    print(f"claims {len(claims)} gaps {len(gaps)} head {head}")


if __name__ == "__main__":
    main()
