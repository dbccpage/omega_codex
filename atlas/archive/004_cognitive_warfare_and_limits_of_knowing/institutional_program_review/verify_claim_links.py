"""Check catalogue coverage and local document links; semantic review is in REVIEW.md."""
import json
from pathlib import Path
import re

ARCHIVE = Path(__file__).resolve().parents[1]
ROOT = ARCHIVE.parents[2]
DARK = ARCHIVE / "institutional_darkening"
IK = ARCHIVE / "institutional_knowledge_transfer"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    dark = (DARK / "paper_claim_ledger.md").read_text()
    canonical = re.findall(r"^\| \*\*(IDA-[A-Z]+[0-9]+)\*\*", dark, re.M)
    index = re.findall(r"^\| (IDA-[A-Z]+[0-9]+) \|", dark, re.M)
    require(len(canonical) == len(set(canonical)) == 57, "Darkening IDs changed")
    require(sorted(index) == sorted(canonical), "Darkening evidence index omissions/duplicates")
    mentioned = set(re.findall(r"IDA-[A-Z]+[0-9]+", (DARK / "paper.md").read_text()))
    require(mentioned <= set(canonical), "Unknown manuscript ID")
    claims = json.loads((IK / "claims.yaml").read_text())
    doc = (IK / "paper_claim_ledger.md").read_text()
    inventory = re.findall(r"^\| (IK-CLM-[0-9]+) / ([A-Z]+) \|", doc, re.M)
    require(sorted(inventory) == sorted((c["claim_id"], c["status"]) for c in claims),
            "Knowledge-transfer catalogue omissions/duplicates/status drift")
    for c in claims:
        line = next(s for s in doc.splitlines() if s.startswith("| " + c["claim_id"] + " / "))
        for decl in c["lean_declarations"]:
            require(decl["name"] in line, f"Missing declaration: {c['claim_id']} {decl['name']}")
        for rid in c["receipt_ids"]:
            require(rid in line, f"Missing receipt: {c['claim_id']} {rid}")
    docs = [DARK / "paper.md", DARK / "paper_claim_ledger.md", DARK / "synthesis_report.md",
            IK / "paper_claim_ledger.md", IK / "paper.md", IK / "README.md",
            IK / "research_report.md", IK / "synthesis_report.md", Path(__file__).parent / "REVIEW.md"]
    docs.extend(IK / "audit" / topic / "paper.md" for topic in ("protocol", "encounters", "adversary", "lggr"))
    links = 0
    for p in docs:
        for ref in re.findall(r"\]\(([^)]+)\)", p.read_text()):
            if "://" in ref or ref.startswith("#"):
                continue
            require((p.parent / ref.split("#")[0]).is_file(), f"Broken link in {p}: {ref}")
            links += 1
    print(json.dumps({"darkening_ids": len(canonical), "transfer_ids": len(claims),
                      "local_links_checked": links, "scope": "Structural coverage and path checks; scientific interpretation is manually reviewed."}))


if __name__ == "__main__":
    main()
