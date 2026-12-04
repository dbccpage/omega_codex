"""Claim-level support seed for the one live computation monograph.

Each row names a section, a declaration, a limit, and a path in the file
register. Rows are seeded from the accepted vision ledger and the declaration
table in the vision verification note. A host outside the register uses a
registered evidence file only when one line identifies the verification-table
module and the declaration together. Otherwise the row uses the verification
note, which holds the pinned link. A file class and a chapter number do
not make a row. The seed is not the whole book. Dropped ledger ids are absent.
No new proof is stated here.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

import monograph_disposition as disposition

REPO = disposition.REPO
COMP = disposition.COMP
LEDGER = COMP + "computation_vision_ledger.json"
VERIFICATION = COMP + "computation_vision_verification.md"
SUPPORT = disposition.SUPPORT_MAP
REQUIRED = ("ledger_id", "section", "declaration_or_test", "limit", "path")
CONTROL = "infinitely_often"
CONTROL_AXIOMS = ("Classical.choice", "Quot.sound", "propext")
OF_MAP = "of_map_needs_injective"
OF_MAP_LIMIT = (
    "Reach.map_reach transports reachability forward along every letter map. "
    "Injectivity lets Reach.of_map recover source reachability from image reachability. "
    "With no rewrite rules, the constant map sends [true] and [false] to the same word, "
    "so their images are reachable by reflexivity, while [true] and [false] are distinct "
    "and [true] does not reach [false]."
)
TWO_SLOT = "toBool_counterpart_needs_two_slot"
TWO_SLOT_LIMIT = (
    "Counterexample. Successor on Nat sends n to n + 1. "
    "It is fixed-point-free, it is not an involution, and it has no two-slot coverage. "
    "With reference 0, the readings of 1 and 2 coincide, so the reading of successor 1 "
    "is not the negation of the reading of 1."
)
_AXIOM_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_.]*")
_QUAL_CHAR = re.compile(r"[A-Za-z0-9_./\\:-]")
_DECL = re.compile(
    r"\[`([^`]+)`\]\(https://github\.com/dbccpage/omega_codex/blob/[0-9a-f]+/([^)#]+)[^)]*\)"
)
_NAME = r"(?<![A-Za-z0-9_]){name}(?![A-Za-z0-9_])"


def _cells(line: str) -> list[str]:
    return [part.strip() for part in line.strip().strip("|").split("|")]


def _table_rows(text: str, header_marks: tuple[str, ...]) -> list[list[str]]:
    lines = text.splitlines()
    rows: list[list[str]] = []
    found = False
    index = 0
    while index < len(lines):
        line = lines[index]
        cells = _cells(line) if line.startswith("|") else []
        if cells and all(mark in cells for mark in header_marks):
            found = True
            index += 2
            while index < len(lines) and lines[index].startswith("|"):
                cells = _cells(lines[index])
                index += 1
                if cells and set(cells[0]) <= {"-", ":"}:
                    continue
                rows.append(cells)
            continue
        index += 1
    if not found:
        raise ValueError(f"missing table {header_marks}")
    return rows


def load_ledger(repo: Path = REPO) -> dict:
    return json.loads((repo / LEDGER).read_text(encoding="utf-8"))


def program_items(text: str) -> dict[str, list[str]]:
    items = {}
    for cells in _table_rows(text, ("Item", "Ledger")):
        item = cells[0]
        ids = [part.strip() for part in cells[1].split(",") if part.strip()]
        if not item or not ids:
            raise ValueError(f"program row has no item or ledger id: {cells[:2]}")
        items[item] = ids
    return items


def declaration_rows(text: str) -> list[dict]:
    found = []
    for cells in _table_rows(text, ("Item", "Source declarations")):
        if len(cells) < 4:
            raise ValueError(f"declaration row is short: {cells}")
        links = list(_DECL.finditer(cells[2]))
        if not links:
            raise ValueError(f"declaration row has no link: {cells[0]}")
        axioms = cells[3].strip().strip("`")
        module = cells[1].strip().strip("`")
        for link in links:
            found.append(
                {
                    "section": cells[0],
                    "module": module,
                    "declaration_or_test": link.group(1),
                    "host": link.group(2),
                    "axioms": axioms,
                }
            )
    return found


def _names(entry: dict, declaration: str) -> bool:
    pattern = _NAME.format(name=re.escape(declaration))
    haystack = "\n".join(entry.get(key, "") for key in ("citation", "claim", "quoted", "lean_reason"))
    return re.search(pattern, haystack) is not None


def ledger_ids_for(declaration: str, section: str, items: dict[str, list[str]], by_id: dict) -> list[str]:
    candidates: list[str] = []
    for item in [part.strip() for part in section.split(",")]:
        if item not in items:
            raise ValueError(f"section {section!r} is not in the program table")
        for ledger_id in items[item]:
            if ledger_id not in candidates:
                candidates.append(ledger_id)
    matched = [ledger_id for ledger_id in candidates if _names(by_id[ledger_id], declaration)]
    if matched:
        return matched
    if len(candidates) == 1:
        return candidates
    raise ValueError(f"{declaration} in section {section} is not named by {candidates}")


def parse_axioms(cell: str) -> tuple[str, ...]:
    text = cell.strip().strip("`").strip()
    if text == "[]":
        return ()
    if len(text) < 2 or text[0] != "[" or text[-1] != "]":
        raise ValueError(f"axiom cell is not a dependency list: {cell}")
    inner = text[1:-1].strip()
    if not inner:
        return ()
    names = tuple(part.strip() for part in inner.split(","))
    if any(_AXIOM_NAME.fullmatch(name) is None for name in names):
        raise ValueError(f"axiom cell has an unreadable dependency: {cell}")
    return names


def control_limit(axioms: str) -> str:
    found = parse_axioms(axioms)
    if found != CONTROL_AXIOMS:
        raise ValueError(
            "infinitely_often axioms ["
            + ", ".join(found)
            + "] are not ["
            + ", ".join(CONTROL_AXIOMS)
            + "]"
        )
    return (
        "Control only. Adds Classical.choice. "
        "Not the length-zero obstruction and not the proved prefix-absorption bound. "
        "Axioms: [" + ", ".join(found) + "]."
    )


def _misstates_letter_map(term: str) -> bool:
    return "letter map" in term and "injective" in term


def _has_marker(line: str, marker: str) -> bool:
    if not marker:
        return False
    return re.search(_NAME.format(name=re.escape(marker)), line) is not None


def _qualifier_before(line: str, start: int) -> str | None:
    if start >= 2 and line[start - 2 : start] == "::":
        end = start - 2
    elif start >= 1 and line[start - 1] == ".":
        end = start - 1
    else:
        return None
    begin = end
    while begin > 0 and _QUAL_CHAR.fullmatch(line[begin - 1]):
        begin -= 1
    qualifier = line[begin:end]
    return qualifier or None


def _stem(qualifier: str) -> str:
    tail = qualifier.replace("\\", "/").rstrip("/").split("/")[-1]
    if tail.endswith(".lean"):
        tail = tail[: -len(".lean")]
    return tail.split(".")[-1]


def _in_backticks(line: str, start: int, end: int) -> bool:
    return start > 0 and end < len(line) and line[start - 1] == "`" and line[end] == "`"


def line_identifies(line: str, module: str, declaration: str, host: str) -> bool:
    """True when this line cites the verification module's declaration, not a same short name."""
    module = module.strip().strip("`")
    last = module.split(".")[-1] if module else ""
    host_norm = host.replace("\\", "/")
    bare_ok = (
        _has_marker(line, module)
        or _has_marker(line, last)
        or bool(host_norm and host_norm in line.replace("\\", "/"))
    )
    for hit in re.finditer(_NAME.format(name=re.escape(declaration)), line):
        qualifier = _qualifier_before(line, hit.start())
        if qualifier is not None:
            if _stem(qualifier) == last or (host_norm and host_norm in qualifier.replace("\\", "/")):
                return True
            continue
        if bare_ok and _in_backticks(line, hit.start(), hit.end()):
            return True
    return False


def _file_identifies(text: str, module: str, declaration: str, host: str) -> bool:
    return any(line_identifies(line, module, declaration, host) for line in text.splitlines())


def _normalize_comp_path(path: str) -> str:
    path = path.replace("experiments/computation/from_u0_to_computation/lean4/", COMP + "lean4/")
    path = path.replace("experiments/computation/lean/ComputationReview/", COMP + "lean4/")
    if path.startswith("experiments/computation/"):
        return COMP + path[len("experiments/computation/"):]
    return path


def choose_path(
    host: str,
    module: str,
    declaration: str,
    entries: list[dict],
    register_paths: set[str],
    repo: Path,
    cache: dict[str, str],
) -> str:
    # Pinned links name the source at its cited revision; the register names its working copy.
    host = _normalize_comp_path(host)
    if host in register_paths:
        return host
    for entry in entries:
        for raw_evidence in entry["evidence"]:
            evidence = _normalize_comp_path(raw_evidence)
            if evidence not in register_paths:
                continue
            if evidence not in cache:
                file_path = repo / evidence
                cache[evidence] = file_path.read_text(encoding="utf-8") if file_path.is_file() else ""
            if _file_identifies(cache[evidence], module, declaration, host):
                return evidence
    if VERIFICATION in register_paths:
        return VERIFICATION
    raise ValueError(f"no register path for {declaration}")


def limit_text(entries: list[dict], declaration: str, axioms: str) -> str:
    if declaration == CONTROL:
        return control_limit(axioms)
    if declaration == OF_MAP:
        return OF_MAP_LIMIT
    if declaration == TWO_SLOT:
        return TWO_SLOT_LIMIT
    terms: list[str] = []
    for entry in entries:
        for term in entry["terms"]:
            if _misstates_letter_map(term) or term in terms:
                continue
            terms.append(term)
    if not terms:
        raise ValueError(f"{declaration} has no ledger terms")
    text = "; ".join(terms)
    if any(entry.get("kind") == "open" for entry in entries):
        text += ". The open ledger entry stays open"
    return text


def seed_rows(
    repo: Path = REPO,
    register_paths: set[str] | None = None,
    verification_text: str | None = None,
) -> list[dict]:
    ledger = load_ledger(repo)
    by_id = {entry["id"]: entry for entry in ledger["accepted"]}
    dropped = {entry["id"] for entry in ledger["dropped"]}
    if set(by_id) & dropped:
        raise ValueError("an accepted ledger id is also dropped")
    if verification_text is None:
        text = (repo / VERIFICATION).read_text(encoding="utf-8")
    else:
        text = verification_text
    items = program_items(text)
    if register_paths is None:
        register_paths = {item["path"] for item in disposition.load_register(repo)}
    rows = []
    cache: dict[str, str] = {}
    for record in declaration_rows(text):
        ids = ledger_ids_for(record["declaration_or_test"], record["section"], items, by_id)
        if any(ledger_id in dropped for ledger_id in ids):
            raise ValueError(f"dropped ledger id seeded for {record['declaration_or_test']}")
        entries = [by_id[ledger_id] for ledger_id in ids]
        path = choose_path(
            record["host"],
            record["module"],
            record["declaration_or_test"],
            entries,
            register_paths,
            repo,
            cache,
        )
        rows.append(
            {
                "ledger_id": ", ".join(ids),
                "section": record["section"],
                "declaration_or_test": record["declaration_or_test"],
                "limit": limit_text(entries, record["declaration_or_test"], record["axioms"]),
                "path": path,
            }
        )
    return rows


def load_support(repo: Path = REPO) -> list[dict]:
    text = (repo / SUPPORT).read_text(encoding="utf-8")
    return [json.loads(line) for line in text.splitlines() if line.strip()]


def write_support(repo: Path = REPO) -> list[dict]:
    rows = seed_rows(repo)
    payload = "".join(json.dumps(item, ensure_ascii=False, separators=(", ", ": ")) + "\n" for item in rows)
    (repo / SUPPORT).write_text(payload, encoding="utf-8", newline="\n")
    return rows


def _only_class_and_chapter(item: dict) -> bool:
    keys = set(item)
    if keys <= {"class", "chapter"}:
        return True
    has_labels = "class" in item and "chapter" in item
    missing_claim = any(not isinstance(item.get(key), str) or not item.get(key, "").strip() for key in REQUIRED)
    return has_labels and missing_claim


def check_rows(
    rows: list[dict],
    expected: list[dict],
    register_paths: set[str],
    accepted_ids: set[str],
    dropped_ids: set[str],
) -> list[str]:
    errors: list[str] = []
    for item in rows:
        if _only_class_and_chapter(item):
            errors.append(
                "a row with only a class and a chapter number does not name a declaration, a limit, and a register path"
            )
            continue
        missing = next(
            (key for key in REQUIRED if not isinstance(item.get(key), str) or not str(item.get(key)).strip()),
            None,
        )
        if missing is not None:
            errors.append(f"missing {missing}")
            continue
        if item["path"] not in register_paths:
            errors.append(f"path not in the register: {item['path']}")
        for ledger_id in [part.strip() for part in item["ledger_id"].split(",") if part.strip()]:
            if ledger_id in dropped_ids:
                errors.append(f"dropped ledger id {ledger_id}")
            elif ledger_id not in accepted_ids:
                errors.append(f"unknown ledger id {ledger_id}")
    got_sections: dict[str, list] = {}
    for item in rows:
        name = item.get("declaration_or_test")
        if isinstance(name, str) and name.strip():
            got_sections.setdefault(name, []).append(item.get("section"))
    wanted_sections: dict[str, list] = {}
    for item in expected:
        wanted_sections.setdefault(item["declaration_or_test"], []).append(item["section"])
    for name, sections in wanted_sections.items():
        if name not in got_sections:
            errors.append(f"declaration missing from the support seed: {name}")
        elif got_sections[name] != sections:
            errors.append(f"section does not match the verification table for {name}")
    for name in got_sections:
        if name not in wanted_sections:
            errors.append(f"declaration is not in the verification table: {name}")
    if len(rows) != len(expected):
        errors.append(f"support row count {len(rows)} does not match the verification table {len(expected)}")
    elif rows != expected:
        for item, target in zip(rows, expected):
            if item != target:
                errors.append(f"support row does not match the vision-ledger seed for {target['declaration_or_test']}")
                break
    return errors


def check(repo: Path = REPO) -> list[str]:
    ledger = load_ledger(repo)
    accepted_ids = {entry["id"] for entry in ledger["accepted"]}
    dropped_ids = {entry["id"] for entry in ledger["dropped"]}
    register_paths = {item["path"] for item in disposition.load_register(repo)}
    try:
        expected = seed_rows(repo, register_paths)
    except ValueError as exc:
        return [str(exc)]
    return check_rows(load_support(repo), expected, register_paths, accepted_ids, dropped_ids)


def main(argv: list[str]) -> int:
    command = argv[1] if len(argv) > 1 else "check"
    if command == "write":
        rows = write_support()
        print(f"wrote {len(rows)} support rows to {SUPPORT}; seed is not the whole book")
        return 0
    if command != "check":
        print("use write or check", file=sys.stderr)
        return 2
    errors = check()
    if errors:
        print("\n".join(errors), file=sys.stderr)
        return 1
    rows = load_support()
    register_count = len(disposition.load_register())
    print(f"checked {len(rows)} support rows against {register_count} register files; seed is not the whole book")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
