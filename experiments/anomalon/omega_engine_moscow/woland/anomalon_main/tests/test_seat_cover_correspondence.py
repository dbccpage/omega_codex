"""The model-object map names one code symbol for each seat-cover object."""

from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DOCUMENT = ROOT / "omega_engine_woland" / "documentation" / "seat_cover_correspondence.md"
PIN = "447152ae177badf34cf890346231051eee4df7b0"
ALLOWED = {"implemented", "implemented, checked", "host policy", "absent"}
SCHEMA = (
    "## Revisions",
    "## Source objects",
    "## Claims",
    "## Gaps",
    "## Runtime bindings",
    "## Finite controls",
)
PLANNED = (
    ("Seat cover, function sections", "WSC-02", "omega_engine/crates_rs/omega_sheaf_theory/src/finite_report_gluing.rs", "FunctionCover", "implemented"),
    ("Function glue", "WSC-04", "omega_engine/crates_rs/omega_sheaf_theory/src/finite_report_gluing.rs", "glue_on_union", "implemented"),
    ("Function replay", "WSC-05", "omega_engine/crates_rs/omega_sheaf_theory/src/finite_report_gluing.rs", "verify_function_glue", "implemented"),
    ("Constant-claim log, second home", "WSC-05", "omega_engine/crates_rs/omega_woland/src/gluing_wal.rs", "check_presheaf_gluing", "implemented"),
    ("Nerve solve", "WSC-13", "omega_engine/crates_rs/omega_homology/src/graph_f2.rs", "solve_coboundary", "implemented"),
    ("Separator", "WSC-09", "omega_engine/crates_rs/omega_homology/src/graph_f2.rs", "parity_certificate", "implemented"),
    ("Nearest repair, not an optimizer", "WSC-15", "omega_engine/crates_rs/omega_homology/src/graph_f2.rs", "minimum_hamming_residual", "implemented"),
    ("Independent gauge classifier", "WSC-13", "omega_engine/crates_rs/omega_symbol_game_runtime/src/f2.rs", "GaugeBoard", "implemented"),
    ("Woland symbol-game checker", "WSC-13", "omega_engine_woland/infrastructure/symbol_game_checker.py", "SymbolGameCandidateChecker", "implemented"),
    ("Presheaf gluing, outside the seat model", "WSC-03", "omega_engine/crates_rs/omega_sheaf_theory/src/finite_report_gluing.rs", "classify_presheaf_gluing", "implemented"),
    ("Rational Cech, not the F2 model", "WSC-09", "omega_engine/crates_rs/omega_sheaf_theory/src/cech.rs", "compute_cech_h1_obstruction", "implemented"),
    ("Quorum host policy", "WSC-16", "omega_engine_woland/use_cases/teamwork_schedule.py", "seat_decision", "host policy"),
    ("Seat reply parser", "WSC-18", "omega_engine/crates_rs/omega_woland/src/seat_cover.rs", "SeatReply", "implemented"),
    ("Seat gluing replay", "WSC-05", "omega_engine/crates_rs/omega_woland/src/seat_cover.rs", "replay_seat_gluing", "implemented"),
    ("Out-of-model guard", "WSC-11", "omega_engine/crates_rs/omega_woland/src/out_of_model_guard.rs", "guard_seat_gluing", "implemented, checked"),
    ("Endpoint E2 falsifier", "WSC-11", "omega_engine/crates_rs/omega_woland/src/sign_gauge_endpoints.rs", "tally", "implemented, checked"),
)


def _text() -> str:
    return DOCUMENT.read_text(encoding="utf-8")


def _model_section(text: str) -> str:
    marker = "## Model object map\n"
    assert text.count(marker) == 1
    return text.split(marker, 1)[1].split("\n## ", 1)[0]


def _plain(cell: str) -> str:
    if len(cell) >= 2 and cell.startswith("`") and cell.endswith("`"):
        return cell[1:-1]
    return cell


def _rows(section: str) -> list[tuple[str, str, str, str, str]]:
    lines = [line for line in section.splitlines() if line.startswith("|")]
    parsed: list[tuple[str, str, str, str, str]] = []
    for line in lines[2:]:
        cells = [cell.strip() for cell in line.strip().strip("|").split("|")]
        assert len(cells) == 5
        parsed.append((cells[0], cells[1], _plain(cells[2]), _plain(cells[3]), cells[4]))
    return parsed


def test_the_model_map_has_the_planned_rows() -> None:
    section = _model_section(_text())
    assert PIN in section
    assert "## Definition" not in section
    assert "### Definition" not in section
    rows = _rows(section)
    assert len(rows) == 16
    assert rows == list(PLANNED)


def test_model_map_symbols_exist() -> None:
    missing: list[tuple[str, str, str]] = []
    for _obj, wsc, path, symbol, status in _rows(_model_section(_text())):
        if status == "absent":
            if (path, symbol) != ("none", "none"):
                missing.append((wsc, path, symbol))
            continue
        source = (ROOT / path).read_text(encoding="utf-8")
        if symbol not in source:
            missing.append((wsc, path, symbol))
    assert missing == []
    probe = (ROOT / PLANNED[0][2]).read_text(encoding="utf-8")
    assert ("NOT_A_SEAT_COVER_SYMBOL" in probe) == False


def test_unknown_status_is_refused() -> None:
    unknown = [
        status
        for *_rest, status in _rows(_model_section(_text()))
        if status not in ALLOWED
    ]
    assert unknown == []


def test_parser_row_names_the_seat_reply() -> None:
    matched = [row for row in _rows(_model_section(_text())) if row[1] == "WSC-18"]
    assert len(matched) == 1
    assert matched[0][2:] == (
        "omega_engine/crates_rs/omega_woland/src/seat_cover.rs",
        "SeatReply",
        "implemented",
    )


def test_w01_schema_sections_remain() -> None:
    lines = _text().splitlines()
    for heading in SCHEMA:
        assert lines.count(heading) == 1
