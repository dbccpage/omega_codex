"""Check the ANA-000..003 Aleph claim crosswalk.

A declaration name found in a file is only evidence that the name occurs.
It is not evidence that two theorems are the same statement.
"""

from __future__ import annotations

import argparse
import hashlib
import re
import subprocess
import sys
from pathlib import Path

DISPOSITIONS = {
    "EXACT",
    "SPECIALIZATION",
    "GENERALIZATION",
    "CONDITIONAL",
    "COUNTEREXAMPLE",
    "HISTORICAL",
    "EXTERNAL",
    "NOT_PORTED",
    "REFUTED",
    "WITHDRAWN",
    "OPEN",
}

PROSE_STATUS = {
    "explained",
    "historical",
    "open",
    "refuted",
    "conditional",
    "not-ported",
    "external",
}

COLUMNS = [
    "ana_level",
    "claim_id",
    "historical_source_path",
    "historical_source_revision",
    "historical_declaration",
    "aleph_source_path",
    "aleph_declaration",
    "relationship",
    "statement_excerpt",
    "required_terms",
    "axiom_footprint",
    "countermodel",
    "python_rust_control",
    "verification_receipt",
    "disposition",
    "remaining_obligation",
    "audit",
    "prose_status",
    "statement_sha256",
]

NEEDS_ALEPH = {"EXACT", "SPECIALIZATION", "GENERALIZATION"}
EXACT_AUDIT = "statement-quantifiers-universes-hypotheses-type"
DECL_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_«.».]*$")
NAME_KINDS = ("theorem", "def", "abbrev", "structure", "inductive")

PAPER_PHRASES = {
    "ANA-000-PREGEN/paper.md": [
        "Aleph.Mark.Presentation",
        "Requirement A",
        "Requirement B",
        "UniqueFibers",
        "Denotes",
        "OWE-05",
        "OPEN",
        "reading order is not a proof dependency",
        "does not generate",
    ],
    "ANA-001-SN/paper.md": [
        "Q-01",
        "Q-07",
        "not a consequence of the S(n) arithmetic ladder",
        "max_arity",
        "reading order is not a proof dependency",
    ],
    "ANA-002-MSSN/paper.md": [
        "D = 0",
        "MSS-2",
        "SameReportTree",
        "NOT_PORTED",
        "MSS-8",
        "MSS-18",
        "reading order is not a proof dependency",
    ],
    "ANA-003-GEN/paper.md": [
        "not automatic Aleph owners",
        "Chapters 1-3 active",
        "Chapters 4-8 deferred",
        "reading order is not a proof dependency",
    ],
    "ANA-003-GEN/README.md": [
        "ANA-003-GEN",
        "000_genesis",
        "not automatic Aleph owners",
    ],
}


def repo_root(start: Path) -> Path:
    for candidate in [start, *start.parents]:
        if (candidate / "fm" / "lean" / "Aleph.lean").is_file():
            return candidate
    raise SystemExit("repo root not found from " + str(start))


def load_tsv(path: Path) -> list[dict[str, str]]:
    text = path.read_text(encoding="utf-8")
    lines = [line for line in text.splitlines() if line.strip()]
    if not lines:
        raise SystemExit(f"{path} is empty")
    header = lines[0].split("\t")
    if header != COLUMNS:
        raise SystemExit("crosswalk header mismatch")
    rows = []
    for index, line in enumerate(lines[1:], start=2):
        cells = line.split("\t")
        if len(cells) != len(COLUMNS):
            raise SystemExit(f"line {index} has {len(cells)} columns")
        rows.append(dict(zip(COLUMNS, cells)))
    return rows


def git_ok(root: Path, rev: str) -> bool:
    if rev == "not-in-git":
        return True
    if not re.fullmatch(r"[0-9a-f]{40}", rev):
        return False
    probe = subprocess.run(
        ["git", "cat-file", "-e", rev + "^{commit}"],
        cwd=root,
        capture_output=True,
        text=True,
    )
    return probe.returncode == 0


def tracked(root: Path, rel: str) -> bool:
    probe = subprocess.run(
        ["git", "ls-files", "--error-unmatch", "--", rel],
        cwd=root,
        capture_output=True,
        text=True,
    )
    return probe.returncode == 0


def declaration_present(text: str, fqn: str) -> bool:
    name = fqn.rsplit(".", 1)[-1]
    if not name or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", name):
        return False
    pattern = r"(?:theorem|def|abbrev|structure|inductive)\s+" + re.escape(name) + r"\b"
    return re.search(pattern, text) is not None


def validate(rows: list[dict[str, str]], root: Path) -> list[str]:
    errors: list[str] = []
    seen: set[str] = set()
    for row in rows:
        claim = row["claim_id"] or "<blank>"
        if claim in seen:
            errors.append(f"{claim}: duplicate claim_id")
        seen.add(claim)
        disposition = row["disposition"]
        if disposition not in DISPOSITIONS:
            errors.append(f"{claim}: invalid disposition {disposition}")
            continue
        prose = row["prose_status"]
        if prose not in PROSE_STATUS:
            errors.append(f"{claim}: prose_status {prose} is not a permitted label")
        if prose == "derived":
            errors.append(f"{claim}: derived is not computed from a proof")
        if disposition in {"OPEN", "REFUTED"} and prose == "explained":
            errors.append(f"{claim}: {disposition} is not an explained result")
        if disposition == "OPEN" and prose != "open":
            errors.append(f"{claim}: OPEN requires prose_status open")
        if disposition == "REFUTED" and prose != "refuted":
            errors.append(f"{claim}: REFUTED requires prose_status refuted")
        if disposition == "HISTORICAL" and prose != "historical":
            errors.append(f"{claim}: HISTORICAL requires prose_status historical")
        if disposition == "NOT_PORTED" and prose != "not-ported":
            errors.append(f"{claim}: NOT_PORTED requires prose_status not-ported")
        if disposition == "CONDITIONAL" and prose != "conditional":
            errors.append(f"{claim}: CONDITIONAL requires prose_status conditional")
        if not row["relationship"] or not row["verification_receipt"]:
            errors.append(f"{claim}: relationship and verification_receipt are required")
        if not git_ok(root, row["historical_source_revision"]):
            errors.append(f"{claim}: bad historical_source_revision")
        hist = row["historical_source_path"]
        if hist:
            if row["historical_source_revision"] == "not-in-git" and tracked(root, hist):
                errors.append(f"{claim}: {hist} is tracked, so not-in-git is stale")
            if row["historical_source_revision"] != "not-in-git" and not (root / hist).is_file():
                errors.append(f"{claim}: missing historical file {hist}")
        aleph_path = row["aleph_source_path"]
        if disposition in NEEDS_ALEPH:
            if not aleph_path or not row["aleph_declaration"]:
                errors.append(f"{claim}: {disposition} needs an Aleph path and declaration")
            elif not (root / aleph_path).is_file():
                errors.append(f"{claim}: missing Aleph file {aleph_path}")
            else:
                fqn = row["aleph_declaration"]
                if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.«»]*", fqn):
                    errors.append(f"{claim}: invalid fully qualified name")
                text = (root / aleph_path).read_text(encoding="utf-8")
                if not declaration_present(text, fqn):
                    errors.append(f"{claim}: {fqn} is not declared in {aleph_path}")
                excerpt = row["statement_excerpt"]
                if excerpt and excerpt not in text:
                    errors.append(f"{claim}: excerpt is not a substring of {aleph_path}")
                digest = hashlib.sha256(excerpt.encode("utf-8")).hexdigest() if excerpt else ""
                if row["statement_sha256"] != digest:
                    errors.append(f"{claim}: statement_sha256 does not match the excerpt")
        elif aleph_path and (root / aleph_path).is_file():
            text = (root / aleph_path).read_text(encoding="utf-8")
            if row["aleph_declaration"] and not declaration_present(text, row["aleph_declaration"]):
                errors.append(f"{claim}: {row['aleph_declaration']} is not declared in {aleph_path}")
            if row["statement_excerpt"] and row["statement_excerpt"] not in text:
                errors.append(f"{claim}: excerpt is not a substring of {aleph_path}")
            if row["statement_excerpt"]:
                digest = hashlib.sha256(row["statement_excerpt"].encode("utf-8")).hexdigest()
                if row["statement_sha256"] != digest:
                    errors.append(f"{claim}: statement_sha256 does not match the excerpt")
        elif row["statement_excerpt"]:
            digest = hashlib.sha256(row["statement_excerpt"].encode("utf-8")).hexdigest()
            if row["statement_sha256"] != digest:
                errors.append(f"{claim}: statement_sha256 does not match the excerpt")
        else:
            if row["statement_sha256"]:
                errors.append(f"{claim}: empty excerpt cannot carry a hash")
        if disposition == "EXACT":
            if row["audit"] != EXACT_AUDIT:
                errors.append(f"{claim}: EXACT requires audit {EXACT_AUDIT}")
            if not row["statement_excerpt"]:
                errors.append(f"{claim}: EXACT requires a statement excerpt")
            footprint = row["axiom_footprint"]
            if "not-printed" in footprint or "pending" in footprint:
                errors.append(f"{claim}: EXACT cannot use an unprinted axiom footprint")
            if "does not depend on any axioms" not in footprint and "[" not in footprint:
                errors.append(f"{claim}: EXACT needs a printed axiom footprint")
        if disposition == "CONDITIONAL" and not row["required_terms"]:
            errors.append(f"{claim}: CONDITIONAL needs the extra terms")
        if disposition in {"REFUTED", "COUNTEREXAMPLE"} and not row["countermodel"]:
            errors.append(f"{claim}: {disposition} needs the inference's countermodel")
        if disposition in {"OPEN", "NOT_PORTED"} and not row["remaining_obligation"]:
            errors.append(f"{claim}: {disposition} needs a remaining obligation")
        if row["aleph_declaration"] and not DECL_RE.match(row["aleph_declaration"].rsplit(".", 1)[-1].replace("«", "").replace("»", "")):
            errors.append(f"{claim}: declaration token is not a Lean name")
    return errors


def phrase_errors(root: Path) -> list[str]:
    base = root / "atlas" / "documentation" / "anomalon_cosmos"
    errors = []
    for rel, phrases in PAPER_PHRASES.items():
        path = base / rel
        if not path.is_file():
            errors.append(f"missing paper {rel}")
            continue
        text = path.read_text(encoding="utf-8").casefold()
        for phrase in phrases:
            if phrase.casefold() not in text:
                errors.append(f"{rel} lacks {phrase}")
    readme = base / "README.md"
    if readme.is_file():
        body = readme.read_text(encoding="utf-8").casefold()
        if "reading order is not a proof dependency".casefold() not in body:
            errors.append("cosmos README lacks the reading-order sentence")
        if "fm/lean/aleph" not in body:
            errors.append("cosmos README does not name fm/lean/Aleph")
    return errors


def mutate(rows: list[dict[str, str]]) -> list[str]:
    """Selected corruptions must be rejected. Copies stay in memory."""
    failures = []

    def expect(label: str, changed: list[dict[str, str]], root: Path) -> None:
        found = validate(changed, root)
        if not found:
            failures.append(label)

    root = repo_root(Path(__file__).resolve())
    exact = next(row for row in rows if row["disposition"] == "EXACT")
    opened = next(row for row in rows if row["disposition"] == "OPEN")
    refuted = next(row for row in rows if row["disposition"] == "REFUTED")

    bad_excerpt = [dict(row) for row in rows]
    for row in bad_excerpt:
        if row["claim_id"] == exact["claim_id"]:
            row["statement_excerpt"] = "theorem this_excerpt_is_not_in_the_source"
            row["statement_sha256"] = hashlib.sha256(row["statement_excerpt"].encode()).hexdigest()
    expect("corrupted excerpt", bad_excerpt, root)

    bad_hash = [dict(row) for row in rows]
    for row in bad_hash:
        if row["claim_id"] == exact["claim_id"]:
            row["statement_sha256"] = "0" * 64
    expect("corrupted hash", bad_hash, root)

    bad_audit = [dict(row) for row in rows]
    for row in bad_audit:
        if row["claim_id"] == exact["claim_id"]:
            row["audit"] = "name-match"
    expect("name-match audit", bad_audit, root)

    promoted = [dict(row) for row in rows]
    for row in promoted:
        if row["claim_id"] == opened["claim_id"]:
            row["prose_status"] = "derived"
            row["disposition"] = "EXACT"
            row["audit"] = EXACT_AUDIT
    expect("open promoted to exact", promoted, root)

    lost_model = [dict(row) for row in rows]
    for row in lost_model:
        if row["claim_id"] == refuted["claim_id"]:
            row["countermodel"] = ""
    expect("refuted without countermodel", lost_model, root)

    missing = [dict(row) for row in rows]
    for row in missing:
        if row["claim_id"] == exact["claim_id"]:
            row["aleph_declaration"] = "Aleph.PointedRelations.not_a_real_theorem"
    expect("missing declaration", missing, root)

    stale = [dict(row) for row in rows]
    for row in stale:
        if row["claim_id"] == exact["claim_id"]:
            row["aleph_source_path"] = "fm/lean/Aleph/no_such_module.lean"
    expect("stale path", stale, root)
    return failures


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args(argv)
    root = repo_root(Path(__file__).resolve())
    tsv = root / "atlas" / "documentation" / "anomalon_cosmos" / "canonical_aleph_claim_crosswalk.tsv"
    rows = load_tsv(tsv)
    errors = validate(rows, root)
    errors.extend(phrase_errors(root))
    if args.self_test:
        errors.extend("mutation accepted: " + item for item in mutate(rows))
    if errors:
        for item in errors:
            print(item)
        print(f"FAIL {len(errors)}")
        return 1
    print(f"PASS rows={len(rows)} self_test={args.self_test}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
