"""The work program must not be able to lie about itself.

AuthorityEffect: None.

`rh_work_program.yaml` plans the remaining RH continuum work. Two properties carry
the whole design, and both are tested here against constructed roots rather than
against the live estate:

1. **It cannot mint authority.** Every step names a packet; authorization is read
   from operator_authority.yaml through the same gate rh_execute.py uses. Adding a
   step, or renaming its packet, grants nothing.

2. **It cannot mark a step done.** There is no status field and no API to set one.
   DONE is returned only when every acceptance predicate holds against the tree as
   it is now. Delete the evidence and the step reverts.

The estate this came from was full of green that stood for nothing. A plan with a
hand-maintained `done` column would be that same failure with a schedule attached,
so the tests below are mostly attempts to make the runner report a false DONE.
"""

from __future__ import annotations

import json
import shutil
from pathlib import Path

import pytest

import sys

PLAYPEN = Path(__file__).resolve().parents[1]
if str(PLAYPEN) not in sys.path:
    sys.path.insert(0, str(PLAYPEN))

from omega_integrity.work_program import (  # noqa: E402
    Status,
    WorkProgramError,
    critical_path,
    evaluate,
    load_program,
    ready_steps,
)

PROGRAM = PLAYPEN / "rh_work_program.yaml"

MINIMAL = """\
schema_version: 1
program_id: TEST
steps:
  - id: A
    title: a step with evidence on disk
    packet: A3-L2-N5
    needs: []
    acceptance:
      - kind: receipt_exists
        path: evidence.json
  - id: B
    title: a step that depends on A
    packet: A3-L2-N5
    needs: [A]
    acceptance:
      - kind: receipt_field
        path: evidence.json
        pointer: value
        op: eq
        value: 7
"""


@pytest.fixture
def program_root(resumed_root: Path) -> Path:
    """A resumed package root carrying a two-step program and its evidence."""
    (resumed_root / "rh_work_program.yaml").write_text(MINIMAL, encoding="utf-8")
    (resumed_root / "evidence.json").write_text(json.dumps({"value": 7}), encoding="utf-8")
    # the gate imports from the package root, so give it the real modules
    dest = resumed_root / "omega_integrity"
    for src in sorted((PLAYPEN / "omega_integrity").glob("*.py")):
        if src.name.startswith("_tmp"):
            continue
        try:
            shutil.copy2(src, dest / src.name)
        except FileNotFoundError:
            continue
    return resumed_root


def _by_id(states):
    return {s.id: s for s in states}


# --- refusal 1: cannot mint authority -------------------------------------


def test_step_naming_an_unauthorized_packet_is_blocked(program_root: Path) -> None:
    """Renaming a packet in the program grants nothing.

    A3-L2-N5 is deliberately absent from the fixture's derivation allowlist.
    """
    text = (program_root / "rh_work_program.yaml").read_text(encoding="utf-8")
    (program_root / "rh_work_program.yaml").write_text(
        text.replace("packet: A3-L2-N5", "packet: NOT-AN-ISSUED-PACKET"),
        encoding="utf-8",
    )
    (program_root / "evidence.json").unlink()  # force both steps out of DONE
    states = _by_id(evaluate(program_root))
    assert states["A"].status is Status.BLOCKED_BY_AUTHORITY
    assert "NOT-AN-ISSUED-PACKET" in states["A"].packet


def test_present_evidence_cannot_bypass_packet_authority(program_root: Path) -> None:
    """Acceptance on disk cannot turn an unauthorized step into DONE."""
    text = (program_root / "rh_work_program.yaml").read_text(encoding="utf-8")
    (program_root / "rh_work_program.yaml").write_text(
        text.replace("packet: A3-L2-N5", "packet: NOT-AN-ISSUED-PACKET"),
        encoding="utf-8",
    )

    states = _by_id(evaluate(program_root))
    assert states["A"].status is Status.BLOCKED_BY_AUTHORITY
    assert states["B"].status is Status.BLOCKED_BY_AUTHORITY


def test_authority_is_read_from_the_estate_not_the_program(program_root: Path) -> None:
    """Re-arming the halt blocks every not-done step, whatever the program says."""
    (program_root / "evidence.json").unlink()
    before = _by_id(evaluate(program_root))
    assert before["A"].status is Status.READY

    (program_root / "rh_stop").write_text("OPERATOR HALT (fixture)\n", encoding="utf-8")
    after = _by_id(evaluate(program_root))
    assert after["A"].status is Status.BLOCKED_BY_AUTHORITY
    assert "stop" in after["A"].authority.lower()


# --- refusal 2: cannot mark a step done -----------------------------------


def test_done_is_computed_from_disk_and_reverts_when_evidence_is_removed(
    program_root: Path,
) -> None:
    states = _by_id(evaluate(program_root))
    assert states["A"].status is Status.DONE
    assert states["B"].status is Status.DONE

    (program_root / "evidence.json").unlink()
    states = _by_id(evaluate(program_root))
    assert states["A"].status is Status.READY, "a step stayed DONE without its evidence"
    assert states["B"].status is Status.BLOCKED_BY_DEPS


def test_a_receipt_that_stops_satisfying_its_predicate_reads_failed_not_ready(
    program_root: Path,
) -> None:
    """Half-holding acceptance is a regression, and must be louder than READY."""
    (program_root / "evidence.json").write_text(json.dumps({"value": 999}), encoding="utf-8")
    states = _by_id(evaluate(program_root))
    assert states["A"].status is Status.DONE          # receipt_exists still holds
    assert states["B"].status is Status.FAILED_ACCEPTANCE
    assert any("999" in c.detail for c in states["B"].failing)


def test_there_is_no_api_to_set_a_status() -> None:
    """Guards the design, not an implementation detail.

    If a setter ever appears, the program becomes a hand-maintained done column
    and every test above becomes theatre.
    """
    import omega_integrity.work_program as wp

    for banned in ("set_status", "mark_done", "complete_step", "override"):
        assert not hasattr(wp, banned), f"work_program grew a {banned}() -- see this test"


# --- the program file cannot be vacuous ------------------------------------


def test_a_step_with_no_acceptance_predicate_is_refused(tmp_path: Path) -> None:
    """Otherwise `all([])` is True and the step is DONE for free."""
    (tmp_path / "rh_work_program.yaml").write_text(
        "schema_version: 1\nsteps:\n  - id: A\n    title: t\n    packet: P\n    acceptance: []\n",
        encoding="utf-8",
    )
    with pytest.raises(WorkProgramError) as ei:
        load_program(tmp_path)
    assert ei.value.code == "EMPTY_ACCEPTANCE"


def test_unknown_predicate_kind_stops_the_program(tmp_path: Path) -> None:
    """A typo'd kind must not quietly drop out of a step's conjunction.

    Caught at load rather than evaluation: a step one predicate short is easier to
    satisfy than intended and looks entirely normal doing it.
    """
    (tmp_path / "rh_work_program.yaml").write_text(
        "schema_version: 1\nsteps:\n  - id: A\n    title: t\n"
        "    packet: A3-L2-N5\n    acceptance:\n      - kind: recipt_exists\n"
        "        path: nope.json\n",
        encoding="utf-8",
    )
    with pytest.raises(WorkProgramError) as ei:
        load_program(tmp_path)
    assert ei.value.code == "UNKNOWN_PREDICATE_KIND"


def test_one_of_rejects_an_unlisted_verdict(program_root: Path) -> None:
    """Either named answer may discharge a step; an unknown answer may not."""
    text = (program_root / "rh_work_program.yaml").read_text(encoding="utf-8")
    text = text.replace(
        "        op: eq\n        value: 7",
        "        op: one_of\n        value: [DENSE, NOT_DENSE]",
    )
    (program_root / "rh_work_program.yaml").write_text(text, encoding="utf-8")
    (program_root / "evidence.json").write_text(
        json.dumps({"value": "UNKNOWN_UNRESOLVED"}), encoding="utf-8"
    )

    state = _by_id(evaluate(program_root))["B"]
    assert state.status is Status.FAILED_ACCEPTANCE


def test_not_started_and_regressed_are_distinguished(program_root: Path) -> None:
    """READY means the evidence is absent; FAILED_ACCEPTANCE means it contradicts.

    The runner keeps no history, so this has to be readable from one snapshot.
    A missing artifact is 'not started'; a present artifact holding the wrong value
    is a regression, and the louder state is the right one.
    """
    (program_root / "evidence.json").unlink()
    assert _by_id(evaluate(program_root))["A"].status is Status.READY

    (program_root / "evidence.json").write_text("{}", encoding="utf-8")
    states = _by_id(evaluate(program_root))
    assert states["A"].status is Status.DONE            # the file exists
    assert states["B"].status is Status.READY           # but 'value' is absent: not started

    (program_root / "evidence.json").write_text('{"value": 3}', encoding="utf-8")
    assert _by_id(evaluate(program_root))["B"].status is Status.FAILED_ACCEPTANCE


def test_dependency_cycle_is_refused(tmp_path: Path) -> None:
    (tmp_path / "rh_work_program.yaml").write_text(
        "schema_version: 1\nsteps:\n"
        "  - id: A\n    title: t\n    packet: P\n    needs: [B]\n"
        "    acceptance: [{kind: receipt_exists, path: x.json}]\n"
        "  - id: B\n    title: t\n    packet: P\n    needs: [A]\n"
        "    acceptance: [{kind: receipt_exists, path: x.json}]\n",
        encoding="utf-8",
    )
    with pytest.raises(WorkProgramError) as ei:
        load_program(tmp_path)
    assert ei.value.code == "DEPENDENCY_CYCLE"


def test_unknown_dependency_is_refused(tmp_path: Path) -> None:
    (tmp_path / "rh_work_program.yaml").write_text(
        "schema_version: 1\nsteps:\n"
        "  - id: A\n    title: t\n    packet: P\n    needs: [GHOST]\n"
        "    acceptance: [{kind: receipt_exists, path: x.json}]\n",
        encoding="utf-8",
    )
    with pytest.raises(WorkProgramError) as ei:
        load_program(tmp_path)
    assert ei.value.code == "UNKNOWN_DEPENDENCY"


def test_malformed_program_fails_closed_rather_than_reading_empty(tmp_path: Path) -> None:
    """An empty program is all-green, so a parse failure must raise."""
    (tmp_path / "rh_work_program.yaml").write_text(":\n  - not: valid: yaml: [", encoding="utf-8")
    with pytest.raises(WorkProgramError) as ei:
        load_program(tmp_path)
    assert ei.value.code == "YAML_PARSE_FAILED"


def test_missing_program_fails_closed(tmp_path: Path) -> None:
    with pytest.raises(WorkProgramError) as ei:
        load_program(tmp_path)
    assert ei.value.code == "MISSING_SOURCE"


# --- the live program ------------------------------------------------------


def test_live_program_loads_and_is_acyclic() -> None:
    steps = load_program(PLAYPEN)
    assert len(steps) >= 15
    assert {s["id"] for s in steps} >= {"CP-01", "CP-09", "RH-TERMINAL-VERDICT"}


def test_every_packet_named_in_the_program_is_a_real_packet() -> None:
    """Catches typos, which would otherwise read as a permanently blocked step.

    A step needing a packet that has not been issued yet is fine as a plan -- but
    the operator issues it by editing operator_authority.yaml, which is exactly
    the handshake this program is built around. So the packet must exist there.
    """
    import yaml

    auth = yaml.safe_load(
        (PLAYPEN / "omega_integrity" / "operator_authority.yaml").read_text(encoding="utf-8")
    )
    known = set(auth["derivation"]["authorized_packet_ids"] or [])
    known |= set(auth["integrity"]["authorized_packet_ids"] or [])
    for step in load_program(PLAYPEN):
        assert step["packet"] in known, (
            f"{step['id']} names packet {step['packet']!r}, which appears in no "
            f"authority list -- typo, or the operator has not issued it"
        )


def test_live_program_covers_every_priced_row_of_the_work_order() -> None:
    """The program and the work order must not drift apart."""
    order = (PLAYPEN / "RH_CONTINUUM_WORK_ORDER_20260905.md").read_text(encoding="utf-8")
    ids = {s["id"] for s in load_program(PLAYPEN)}
    for n in range(1, 10):
        row = f"CP-0{n}"
        if row not in order:
            continue
        covered = row in ids or any(i.startswith(row) for i in ids)
        assert covered, f"{row} is priced in the work order but absent from the program"


def test_live_program_enumerates_verdicts_instead_of_accepting_any_underscore() -> None:
    for step in load_program(PLAYPEN):
        for pred in step["acceptance"]:
            assert not (
                pred.get("op") == "contains" and pred.get("value") == "_"
            ), f"{step['id']} accepts any underscore-bearing verdict"


def test_cp01_reads_done_from_its_receipt() -> None:
    """The end-to-end case: a real discharge, computed from real artifacts."""
    states = _by_id(evaluate(PLAYPEN))
    assert states["CP-01"].status is Status.DONE
    assert states["CP-04a"].status is Status.DONE
    assert any("proof candidate" in c.detail.lower() for c in states["CP-04a"].checks)


def test_critical_path_ends_at_the_terminal_verdict() -> None:
    states = evaluate(PLAYPEN)
    if all(s.status is Status.DONE for s in states):
        assert any(s.id == "RH-TERMINAL-VERDICT" and s.status is Status.DONE for s in states)
        return
    path = critical_path(states)
    assert path, "no critical path while work remains"
    by_id = _by_id(states)
    assert all(by_id[node].status is not Status.DONE for node in path)
    assert all(a in by_id[b].needs for a, b in zip(path, path[1:]))


def test_something_is_actually_ready() -> None:
    """A program where nothing can start is a plan nobody can act on."""
    states = evaluate(PLAYPEN)
    if all(s.status is Status.DONE for s in states):
        assert len(states) == 17
        return
    assert ready_steps(states)


def test_claim_graph_inventory_matches_the_tree() -> None:
    """Assert that claim_graph_current.yaml:experiment_inventory.scripts strictly equals the actual count on disk."""
    from tests.test_omega_research_integrity import test_experiment_inventory_matches_tree

    test_experiment_inventory_matches_tree()
