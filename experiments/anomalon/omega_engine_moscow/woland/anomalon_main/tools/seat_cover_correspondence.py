"""Replay a finite seat-cover correspondence against the two named Git commits."""

from __future__ import annotations

import ast
import re
from itertools import product
from pathlib import Path
from typing import Any

from .inventory_git import GitBlob, read_blobs

PROPOSAL = "dag/derivations/integration/woland_seat_cover_2026-11-16/PROPOSAL.md"
LEAN = "lean4/WitnessedDifference/SeatCoverGluing.lean"
RUST = "code/rust/src/checks/checks_g09/tests/test_woland_seat_cover_proposal.rs"
COMPONENT = "lean4/WitnessedDifference/ComponentReports.lean"
F2 = "lean4/WitnessedDifference/F2WitnessTrichotomy.lean"
REVIEWED_CODEX_REVISION = "447152ae177badf34cf890346231051eee4df7b0"
# Independent inspection pins. Never derive these from the map being checked.
REVIEWED_BLOBS = {
    PROPOSAL: "cac4612474523db0d3aad6c3566d7494fd768250",
    LEAN: "4d8d6b9100d1e67a13331d2f82de1445f5be0a20",
    RUST: "bc779bb1f2b9dbcbea9dfcd68b56a446036c9d5d",
    COMPONENT: "27eacfa7c034e2130427985bdfddab6c128ac377",
    F2: "3fc8db56738833ee72230194e889385be7770bbb",
}
WSC_IDS = {f"WSC-{number:02d}" for number in range(1, 19)}
GAP_IDS = {f"G{number}" for number in range(1, 11)}
CRATES = "omega_engine/crates_rs/"
FUNCTIONS = CRATES + "omega_sheaf_theory/src/finite_report_gluing.rs"
GRAPH = CRATES + "omega_homology/src/graph_f2.rs"

# An existing declaration with compatible spelling in another owner cannot
# stand in for the selected interface. Reachability is checked in the RC scope.
BINDINGS = {
    "function_cover": (FUNCTIONS, "FunctionCover", "kernel"),
    "function_glue": (FUNCTIONS, "glue_on_union", "kernel"),
    "glue_decision": (FUNCTIONS, "FunctionGlueDecision", "kernel"),
    "glue_replay": (FUNCTIONS, "verify_function_glue", "kernel"),
    "presheaf_classification": (FUNCTIONS, "classify_presheaf_gluing", "adjacent model"),
    "presheaf_receipt": (FUNCTIONS, "PresheafGlueReceipt", "adjacent model"),
    "constant_claims": (CRATES + "omega_woland/src/gluing_wal.rs", "check_presheaf_gluing", "local claim check"),
    "nerve_solve": (GRAPH, "solve_coboundary", "kernel"),
    "separator": (GRAPH, "parity_certificate", "kernel"),
    "minimum_repair": (GRAPH, "minimum_hamming_residual", "kernel"),
    "gauge_replay": (CRATES + "omega_symbol_game_runtime/src/f2.rs", "GaugeBoard", "independent classifier"),
    "woland_checker": ("omega_engine_woland/infrastructure/symbol_game_checker.py", "SymbolGameCandidateChecker", "host checker"),
    "rational_cech": (CRATES + "omega_sheaf_theory/src/cech.rs", "compute_cech_h1_obstruction", "adjacent model"),
    "quorum": ("omega_engine_woland/use_cases/teamwork_schedule.py", "seat_decision", "host policy"),
    "seat_reply_parser": (
        "omega_engine/crates_rs/omega_woland/src/seat_cover.rs",
        "SeatReply",
        "seat parser",
    ),
}

PAIRS = {"AB": (0, 1), "BC": (1, 2), "AC": (0, 2)}
CASE_TERMS = {
    "equality": (["equal", "equal", "equal"], [], "001"),
    "twist": (["equal", "equal", "different"], [], "-"),
    "solvable_path": (["equal", "equal", "free"], ["00", "00", "01"], "-"),
}
BIT_PAIRS = set(product((0, 1), repeat=2))
RELATIONS = {
    "equal": {(0, 0), (1, 1)},
    "different": {(0, 1), (1, 0)},
    "free": BIT_PAIRS,
}


def _rows(text: str, *, width: int, keys: str) -> dict[str, list[str]]:
    rows: dict[str, list[str]] = {}
    for line in text.splitlines():
        if not (line.startswith("|") and line.endswith("|")):
            continue
        key, *cells = (cell.strip() for cell in line[1:-1].split("|"))
        if re.fullmatch(keys, key) is None:
            continue
        if key in rows or len(cells) != width - 1:
            raise ValueError(f"INVALID_TABLE_ROW:{key}")
        rows[key] = cells
    return rows


TABLE_COLUMNS = {
    "Revisions": ("Estate", "Commit"),
    "Source objects": ("Path in omega_codex", "Git blob"),
    "Claims": ("Id", "Upstream statement", "Upstream classification", "Evidence in the proposal"),
    "Gaps": ("Id", "Upstream gap", "Disposition at the upstream pin"),
    "Runtime bindings": ("Observable boundary", "Source path", "Declaration", "Role at this revision"),
    "Finite controls": (
        "Case", "AB", "BC", "AC", "Ordered seat replies", "Offered assignment",
        "Assignments checked", "Instance sections", "Seat finding",
    ),
}


def _table(text: str, heading: str) -> dict[str, list[str]]:
    prefix = f"## {heading}\n"
    if text.count(prefix) != 1:
        raise ValueError(f"TABLE_REQUIRED:{heading}")
    section = text.split(prefix, 1)[1].split("\n## ", 1)[0]
    lines = [line for line in section.splitlines() if line.startswith("|")]
    if len(lines) < 3 or not re.fullmatch(r"\|(?: *-+ *\|)+", lines[1]):
        raise ValueError(f"TABLE_REQUIRED:{heading}")
    if any(not line.endswith("|") for line in lines):
        raise ValueError(f"INVALID_TABLE_ROW:{heading}")
    columns = TABLE_COLUMNS[heading]
    labels = tuple(cell.strip() for cell in lines[0][1:-1].split("|"))
    if labels != columns or lines[1].count("|") != len(columns) + 1:
        raise ValueError(f"TABLE_SCHEMA_MISMATCH:{heading}")
    return _rows("\n".join(lines[2:]), width=len(columns), keys=".+")


def _require_keys(rows: dict[str, list[str]], expected: set[str], kind: str) -> None:
    if set(rows) != expected:
        raise ValueError(f"{kind}_KEYS_MISMATCH")


def _forward_transfer(statement: str, original: str) -> None:
    pattern = r"(?:(edge-covering),? )?(?:(locally valid) )?(seats .+)"
    source = re.fullmatch(pattern, original, re.I)
    actual = re.fullmatch(pattern, statement, re.I)
    if source is None or actual is None:
        raise ValueError("WSC10_DIRECTION")
    coverage, validity, direction = actual.groups()
    if coverage is None:
        raise ValueError("WSC10_EDGE_COVERAGE")
    if validity is None:
        raise ValueError("WSC10_LOCAL_VALIDITY")
    if direction != source.group(3):
        raise ValueError("WSC10_DIRECTION")


def checked_claims(
    rows: dict[str, list[str]], source: dict[str, list[str]]
) -> dict[str, str]:
    """Match register rows, including transfer premises and bounded evidence."""
    _require_keys(rows, set(source), "CLAIM")
    for key, (statement, grade, evidence) in rows.items():
        original, expected_grade, expected_evidence = source[key]
        if grade != expected_grade:
            raise ValueError(f"CLAIM_GRADE_MISMATCH:{key}")
        if key == "WSC-10":
            _forward_transfer(statement, original)
        elif statement != original:
            raise ValueError(f"CLAIM_SOURCE_MISMATCH:{key}")
        if key == "WSC-11":
            if evidence != expected_evidence or "Lean OPEN (G4)" not in evidence:
                raise ValueError("WSC11_FINITE_SCOPE")
        elif evidence != expected_evidence:
            raise ValueError(f"CLAIM_SOURCE_MISMATCH:{key}")
        if key == "WSC-18" and "planned in wo_002" not in evidence:
            raise ValueError("PARSER_IMPLEMENTATION_UNCHECKED")
    return {key: cells[1] for key, cells in rows.items()}


def _check_declarations(rows: dict[str, list[str]], sources: dict[str, GitBlob]) -> None:
    for key, (_, grade, evidence) in rows.items():
        if grade != "proved theorem":
            continue
        qualified = evidence.strip("`")
        module, _, name = qualified.rpartition(".")
        source = sources.get("lean4/" + module.replace(".", "/") + ".lean")
        if source is None or not re.search(r"^theorem\s+" + re.escape(name) + r"\b", source.text, re.M):
            raise ValueError(f"LEAN_DECLARATION_MISSING:{key}")
    if not re.search(r"^theorem seat_no_glue_is_not_instance_obstruction\b", sources[LEAN].text, re.M):
        raise ValueError("COUNTERMODEL_DECLARATION_MISSING")
    if not re.search(
        r"^fn transfer_holds_in_one_direction_and_the_converse_needs_connected_contexts\(",
        sources[RUST].text, re.M,
    ) or not re.search(r"^const N: usize = 3;", sources[RUST].text, re.M):
        raise ValueError("FINITE_CHECK_SOURCE_MISSING")


def _declarations(path: str, source: str) -> set[str]:
    if path.endswith(".py"):
        definitions = (ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)
        return {node.name for node in ast.walk(ast.parse(source)) if isinstance(node, definitions)}
    return set(re.findall(
        r"^\s*(?:pub(?:\([^)]*\))?\s+)?(?:struct|enum|fn|trait|type)\s+(\w+)",
        source, re.M,
    ))


def _check_runtime(anomalon_root: Path, revision: str, rows: dict[str, list[str]]) -> None:
    _require_keys(rows, set(BINDINGS), "IMPLEMENTATION")
    paths = {path for path, _, _ in BINDINGS.values() if path != "-"}
    objects = read_blobs(anomalon_root, revision, paths)
    declarations = {path: _declarations(path, obj.text) for path, obj in objects.items()}
    for key, (path, name, status) in rows.items():
        expected_path, expected_name, expected_status = BINDINGS[key]
        if path != expected_path:
            raise ValueError(f"IMPLEMENTATION_OWNER_MISMATCH:{key}")
        if path != "-" and name not in declarations[path]:
            raise ValueError(f"IMPLEMENTATION_SYMBOL_MISSING:{key}")
        if (name, status) != (expected_name, expected_status):
            raise ValueError(f"IMPLEMENTATION_BINDING_MISMATCH:{key}")


def evaluate_case(
    name: str, relations: list[str], seat_replies: list[str], offered: str
) -> dict[str, Any]:
    """Enumerate the instance join and, separately, compatible seat gauges."""
    if (relations, seat_replies, offered) != CASE_TERMS.get(name):
        raise ValueError(f"FIXTURE_TERMS_MISMATCH:{name}")
    allowed = dict(zip(PAIRS, (RELATIONS[relation] for relation in relations), strict=True))
    assignments = list(product((0, 1), repeat=3))
    sections = [
        "".join(map(str, bits)) for bits in assignments
        if all((bits[i], bits[j]) in allowed[pair] for pair, (i, j) in PAIRS.items())
    ]
    overlaps = {}
    for index, variable in enumerate("ABC"):
        projections = [
            {row[positions.index(index)] for row in allowed[pair]}
            for pair, positions in PAIRS.items() if index in positions
        ]
        if projections[0] != projections[1] or projections[0] != {0, 1}:
            raise ValueError(f"OVERLAP_COVERAGE_MISMATCH:{name}:{variable}")
        overlaps[variable] = sorted(projections[0])
    rejected = None
    if offered != "-":
        bad = [
            pair for pair, (i, j) in PAIRS.items()
            if (int(offered[i]), int(offered[j])) not in allowed[pair]
        ]
        if not bad:
            raise ValueError(f"FALSE_WITNESS_CONTROL_ACCEPTED:{name}")
        rejected = {"bits": offered, "failed_pairs": bad}
    gauge_glues = None
    seat_finding = "-"
    if seat_replies:
        for pair, reply in zip(PAIRS, seat_replies, strict=True):
            if tuple(map(int, reply)) not in allowed[pair]:
                raise ValueError(f"LOCALLY_INVALID_SEAT:{pair}")
        # Each seat may flip both of its bits together. Compare its offsets on
        # the two points against every possible global assignment.
        gauge_glues = any(
            all(
                bits[i] ^ int(reply[0]) == bits[j] ^ int(reply[1])
                for (i, j), reply in zip(PAIRS.values(), seat_replies, strict=True)
            )
            for bits in assignments
        )
        seat_finding = "SEATS_GLUE" if gauge_glues else "SEATS_DISAGREE"
    return {
        "assignments_checked": len(assignments), "sections": sections, "overlaps": overlaps,
        "rejected_witness": rejected, "seat_gauge_glues": gauge_glues, "seat_finding": seat_finding,
    }


def _fixtures(rows: dict[str, list[str]]) -> dict[str, dict[str, Any]]:
    _require_keys(rows, set(CASE_TERMS), "FIXTURE")
    result = {}
    for name, (ab, bc, ac, replies, offered, count, sections, finding) in rows.items():
        case = evaluate_case(name, [ab, bc, ac], [] if replies == "-" else replies.split(","), offered)
        if finding != case["seat_finding"]:
            raise ValueError(f"SEAT_FINDING_MISMATCH:{name}")
        if count != str(case["assignments_checked"]) or sections != (",".join(case["sections"]) or "none"):
            raise ValueError(f"INSTANCE_JOIN_MISMATCH:{name}")
        result[name] = case
    return result


def verify_correspondence(anomalon_root: Path, codex_root: Path, correspondence: Path) -> dict[str, Any]:
    """Return source bindings and finite results recomputed on the declared pins."""
    with correspondence.open("rb") as stream:
        data = stream.read(131073)
    if len(data) > 131072:
        raise ValueError("CORRESPONDENCE_TOO_LARGE")
    text = data.decode("utf-8").replace("\r\n", "\n")
    revisions = _table(text, "Revisions")
    _require_keys(revisions, {"omega_codex", "anomalon"}, "REVISION")
    codex_revision = revisions["omega_codex"][0]
    anomalon_revision = revisions["anomalon"][0]
    pins = _table(text, "Source objects")
    _require_keys(pins, set(REVIEWED_BLOBS), "SOURCE_OBJECT")
    sources = read_blobs(codex_root, codex_revision, REVIEWED_BLOBS)
    for path, (oid,) in pins.items():
        if sources[path].oid != REVIEWED_BLOBS[path]:
            raise ValueError(f"UNTRUSTED_SOURCE_BLOB:{path}")
        if sources[path].oid != oid:
            raise ValueError(f"SOURCE_BLOB_MISMATCH:{path}")

    source_claims = _rows(sources[PROPOSAL].text, width=4, keys=r"WSC-\d+")
    source_gaps = _rows(sources[PROPOSAL].text, width=3, keys=r"G\d+")
    _require_keys(source_claims, WSC_IDS, "UPSTREAM_CLAIM")
    _require_keys(source_gaps, GAP_IDS, "UPSTREAM_GAP")
    claims = _table(text, "Claims")
    grades = checked_claims(claims, source_claims)
    _check_declarations(source_claims, sources)
    gaps = _table(text, "Gaps")
    if gaps != source_gaps:
        raise ValueError("GAP_SOURCE_MISMATCH")
    runtime = _table(text, "Runtime bindings")
    _check_runtime(anomalon_root, anomalon_revision, runtime)
    return {
        "anomalon_revision": anomalon_revision, "upstream_revision": codex_revision,
        "reviewed_upstream_revision": REVIEWED_CODEX_REVISION,
        "source_revision_matches_release": codex_revision == REVIEWED_CODEX_REVISION,
        "source_blobs": {path: sources[path].oid for path in REVIEWED_BLOBS},
        "claims": grades, "gaps": {key: values[1] for key, values in gaps.items()},
        "parser_status": runtime["seat_reply_parser"][2],
        "fixtures": _fixtures(_table(text, "Finite controls")),
    }
