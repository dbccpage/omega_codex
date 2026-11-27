"""Read the Darkening and knowledge-transfer manuscripts and fail on a broken account.

The counts, links, test names, interface fields, owners, quantifiers, and table
labels are taken from the files. This script does not treat a hard-coded pass
as the result.
"""

from __future__ import annotations

import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
IDA = ROOT / "experiments" / "institutional_dark_age"
KT = ROOT / "experiments" / "institutional_knowledge_transfer"
NOTE = IDA / "receipts" / "promotion" / "maintained_differences.md"
CHANGED = [
    IDA / "paper.md",
    IDA / "paper_claim_ledger.md",
    IDA / "docs" / "integration_candidates.md",
    KT / "paper.md",
    KT / "paper_claim_ledger.md",
    KT / "research_report.md",
    NOTE,
]
INTERFACE = (
    "carrier",
    "target",
    "complete observation",
    "legal action",
    "decoder",
    "cost",
    "time window",
)
DARK_DISTINCTIONS = ("information", "warrant", "permission", "performed write")
KT_DISTINCTIONS = (
    "installed interpreter",
    "paid labels",
    "public metadata",
    "held-out task",
)
LIMITATION = re.compile(
    r"no |not |open|remains|finite|historical|python: none|zero collected|unmeasured",
    re.IGNORECASE,
)
LINK = re.compile(r"\[[^\]]*\]\(([^)\s]+)")
TEST_CITE = re.compile(r"`(test_[a-z0-9_]+)`")
FN = re.compile(r"\bfn\s+([A-Za-z0-9_]+)\s*\(")
HEX40 = re.compile(r"\b([0-9a-f]{40})\b")
SHA256 = re.compile(r"\b([0-9a-f]{64})\b")


def read(path: Path) -> str:
    return path.read_text(encoding="utf-8")


def fail(errors: list[str], message: str) -> None:
    errors.append(message)


def strip_fences(text: str) -> str:
    return re.sub(r"```.*?```", "", text, flags=re.DOTALL)


def local_links(path: Path, text: str) -> list[str]:
    broken = []
    for url in LINK.findall(strip_fences(text)):
        if url.startswith(("http://", "https://", "mailto:")):
            continue
        target = url.split("#", 1)[0]
        if not target:
            continue
        if not (path.parent / target).resolve().exists():
            broken.append(f"{path.relative_to(ROOT)} -> {url}")
    return broken


def performance_tables(text: str) -> list[tuple[int, str, str]]:
    lines = text.splitlines()
    found = []
    index = 0
    while index < len(lines) - 1:
        header = lines[index]
        separator = lines[index + 1]
        if header.startswith("|") and re.fullmatch(r"\|[\s:\-|]+\|", separator):
            header_l = header.lower()
            if "chain" in header_l and "star" in header_l:
                window = "\n".join(lines[max(0, index - 8) : index]).lower()
                found.append((index + 1, header, window))
            index += 2
            while index < len(lines) and lines[index].startswith("|"):
                index += 1
            continue
        index += 1
    return found


def rust_test_names() -> set[str]:
    names: set[str] = set()
    tests = ROOT / "code" / "rust" / "cognitive_warfare" / "tests"
    for path in tests.glob("*.rs"):
        names.update(FN.findall(path.read_text(encoding="utf-8")))
    return names


def main() -> int:
    errors: list[str] = []
    for path in CHANGED:
        if not path.is_file():
            fail(errors, f"missing changed manuscript {path.relative_to(ROOT)}")
    if errors:
        print("\n".join(errors))
        return 1

    ledger = read(IDA / "paper_claim_ledger.md")
    paper = read(IDA / "paper.md")
    candidates = read(IDA / "docs" / "integration_candidates.md")
    kt_paper = read(KT / "paper.md")
    kt_ledger = read(KT / "paper_claim_ledger.md")
    report = read(KT / "research_report.md")
    note = read(NOTE)
    claims = read(KT / "claims.yaml")
    inventory = json.loads((IDA / "receipts" / "promotion" / "rust_inputs.json").read_text(encoding="utf-8"))

    dark_ids = re.findall(r"\*\*(IDA-[A-Z]+\d+)\*\*", ledger)
    print(f"darkening identifiers: {len(set(dark_ids))} unique, {len(dark_ids)} bold rows")
    if len(set(dark_ids)) != 57 or len(dark_ids) != 57:
        fail(errors, f"expected 57 Darkening identifiers, found {len(set(dark_ids))}")

    claim_ids = re.findall(r'"claim_id": "(IK-CLM-\d+)"', claims)
    print(f"knowledge-transfer identifiers: {len(set(claim_ids))} claim_id rows")
    if len(set(claim_ids)) != 110 or len(claim_ids) != 110:
        fail(errors, f"expected 110 knowledge-transfer identifiers, found {len(set(claim_ids))}")
    missing_from_markdown = [item for item in claim_ids if item not in kt_ledger]
    if missing_from_markdown:
        fail(errors, f"markdown ledger misses {len(missing_from_markdown)} claim ids")
    else:
        print("knowledge-transfer markdown ledger contains every claims.yaml claim_id")

    broken = []
    for path in CHANGED:
        broken.extend(local_links(path, read(path)))
    print(f"broken local links among changed manuscripts: {len(broken)}")
    for item in broken:
        fail(errors, f"broken link {item}")

    test_names = rust_test_names()
    cited = sorted(set(TEST_CITE.findall("\n".join(read(path) for path in CHANGED))))
    missing_tests = [name for name in cited if name not in test_names]
    print(f"cited Rust test names: {len(cited)}")
    print(f"cited Rust test names missing from inquiry-boundary: {len(missing_tests)}")
    for name in missing_tests:
        fail(errors, f"missing test {name}")

    for label, text in (
        ("darkening paper", paper),
        ("knowledge-transfer paper", kt_paper),
        ("knowledge-transfer research report", report),
    ):
        lower = text.lower()
        absent = [field for field in INTERFACE if field not in lower]
        print(f"interface box {label}: {', '.join(INTERFACE)}")
        if absent:
            fail(errors, f"{label} missing interface fields: {', '.join(absent)}")

    dark_lower = paper.lower()
    absent = [item for item in DARK_DISTINCTIONS if item not in dark_lower]
    print("darkening distinctions: information, warrant, permission, performed write")
    if absent:
        fail(errors, f"darkening paper missing distinctions: {', '.join(absent)}")
    kt_lower = (kt_paper + "\n" + report).lower()
    absent = [item for item in KT_DISTINCTIONS if item not in kt_lower]
    print("knowledge-transfer distinctions: installed interpreter, paid labels, public metadata, held-out task")
    if absent:
        fail(errors, f"knowledge-transfer text missing distinctions: {', '.join(absent)}")

    owner_rows = []
    for line in candidates.splitlines():
        if not line.startswith("|"):
            continue
        owners = re.findall(r"DER-\d+", line)
        if owners:
            owner_rows.append((line.split("|")[1].strip(), owners))
            if len(owners) != 1:
                fail(errors, f"candidate row has {len(owners)} owners: {owners}")
    print(f"one owner per promoted candidate result: {len(owner_rows)} rows")
    for name, owners in owner_rows:
        print(f"  {name}: {owners[0]}")
    for owner, phrase in (
        ("DER-11", "finite lookup in DER-11"),
        ("DER-209", "full-data bound in DER-209"),
        ("DER-11010", "decoder in DER-11010"),
        ("DER-16107", "DER-16107 for least palettes"),
    ):
        if phrase not in report:
            fail(errors, f"research report does not give {owner} one result: {phrase}")
        else:
            print(f"  {owner}: {phrase}")
    if "DER-10608 and DER-10609 keep their existing narrow results" not in paper:
        fail(errors, "darkening paper does not keep one owner for DER-10608 and one for DER-10609")

    quantifiers = {
        "C10 every report": "every report `r : α → Option α`",
        "C11 listed reports warrant the anchor": "every report in a supplied list warrants the anchor",
        "C12 one refinement step": "For one step",
    }
    for label, phrase in quantifiers.items():
        print(f"preserved {label}: {phrase in paper}")
        if phrase not in paper:
            fail(errors, f"missing quantifier {label}")
    windows = (
        "before the final review",
        "recorded final outcome",
    )
    for phrase in windows:
        present = phrase in paper and phrase in ledger
        print(f"retry observation window: {phrase}: {present}")
        if not present:
            fail(errors, f"missing retry window {phrase}")
    token = "Accepted token fields agree with the pinned row"
    print(f"pinned-row token claim: {token in paper and token in ledger}")
    if token not in paper or token not in ledger:
        fail(errors, "missing pinned-row token claim")

    tables = performance_tables(report) + performance_tables(paper) + performance_tables(kt_paper)
    print(f"performance tables: {len(tables)}")
    if not tables:
        fail(errors, "no performance table found")
    for line_no, header, window in tables:
        has_class = "comparison class" in window
        has_label = any(label in window for label in ("scheduled result", "attained optimum", "bound"))
        print(f"  line {line_no}: comparison class={has_class}; scheduled result, attained optimum, or bound={has_label}")
        print(f"    header: {header}")
        if not has_class or not has_label:
            fail(errors, f"performance table at line {line_no} lacks comparison class or result label")
    benchmark = "Comparison class:" in paper and "scheduled results" in paper and "attained optimum" in paper and "not a bound" in paper
    print(f"darkening benchmark statement labels comparison class, scheduled result, attained optimum, and bound: {benchmark}")
    if not benchmark:
        fail(errors, "darkening section 10 benchmark statement lacks its labels")

    revision_match = re.search(r"source revision: ([0-9a-f]{40})", note)
    if revision_match is None:
        fail(errors, "difference note has no source revision")
        revision = ""
    else:
        revision = revision_match.group(1)
        print(f"source revision: {revision}")
        for label, text in (
            ("darkening paper", paper),
            ("darkening ledger", ledger),
            ("integration register", candidates),
            ("knowledge-transfer ledger", kt_ledger),
        ):
            if revision not in text:
                fail(errors, f"{label} does not name source revision {revision}")
            else:
                print(f"  named in {label}")

    crosswalk = [line for line in ledger.splitlines() if re.match(r"^\| IDA-[A-Z]+\d+ \|", line)]
    print(f"affected ledger rows checked: {len(crosswalk)}")
    thin = []
    for line in crosswalk:
        has_check = "`" in line or "](" in line
        has_limit = LIMITATION.search(line) is not None
        if not has_check or not has_limit:
            thin.append(line.split("|")[1].strip())
    if thin:
        fail(errors, f"ledger rows missing a declaration, check, receipt, or limitation: {', '.join(thin)}")
    elif len(crosswalk) != 57:
        fail(errors, f"crosswalk has {len(crosswalk)} rows, catalogue has 57")
    else:
        print("each ledger row names a declaration, executable check, or receipt, and a remaining limitation")

    archive = IDA / "receipts" / "promotion" / "rust_inputs.zip"
    archive_sha = hashlib.sha256(archive.read_bytes()).hexdigest()
    print(f"submitted rust_inputs.zip sha256: {archive_sha}")
    if archive_sha != inventory["archive_sha256"]:
        fail(errors, "rust_inputs.zip bytes differ from the recorded archive hash")
    else:
        print("historical ZIP bytes match the recorded archive hash")

    for member, record in inventory["files"].items():
        if record["base_sha256"] is None:
            continue
        maintained_rel = {
            "code/cognitive_warfare/src/blind_source.rs": "code/rust/cognitive_warfare/blind_source.rs",
            "code/cognitive_warfare/src/institutional_dark_age.rs": "code/rust/cognitive_warfare/institutional_dark_age.rs",
            "code/cognitive_warfare/tests/institutional_dark_age.rs": "code/rust/cognitive_warfare/tests/institutional_dark_age.rs",
            "code/cognitive_warfare/tests/papers_009_011.rs": "code/rust/cognitive_warfare/tests/papers_009_011.rs",
        }[member]
        digest = hashlib.sha256((ROOT / maintained_rel).read_bytes()).hexdigest()
        print(f"{member}: base {record['base_sha256']}")
        print(f"  overlay {record['sha256']}")
        print(f"  maintained {digest}")
        if digest == record["sha256"]:
            fail(errors, f"{member} is byte-identical to its overlay")
        if digest not in note or record["sha256"] not in note or record["base_sha256"] not in note:
            fail(errors, f"difference note does not record hashes for {member}")
        for phrase in {
            "code/cognitive_warfare/src/blind_source.rs": "strong_control",
            "code/cognitive_warfare/src/institutional_dark_age.rs": "clear_carried_evidence",
            "code/cognitive_warfare/tests/institutional_dark_age.rs": "clear_carried_evidence",
            "code/cognitive_warfare/tests/papers_009_011.rs": "run_strong_comparison",
        }[member]:
            if phrase not in note:
                fail(errors, f"difference note does not explain {member} via {phrase}")

    for receipt_name, key in (("single_turn.json", "single"), ("multi_turn.json", "multi")):
        receipt = json.loads((IDA / "receipts" / "promotion" / receipt_name).read_text(encoding="utf-8"))
        expected = receipt["first_execution"]["stdout_sha256"]
        recorded = re.search(rf"{key} stdout sha256: ([0-9a-f]{{64}})", note)
        if recorded is None:
            fail(errors, f"difference note has no {key} stdout sha256")
            continue
        print(f"{key} producer stdout sha256: {recorded.group(1)}")
        print(f"{key} edition receipt stdout sha256: {expected}")
        print(f"{key} stdout matches edition receipt: {recorded.group(1) == expected}")
        if recorded.group(1) != expected and "intentional" not in note.lower():
            fail(errors, f"{key} stdout differs from the edition receipt without an explanation")

    if errors:
        print("FAIL")
        print("\n".join(errors))
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
