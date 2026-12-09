"""ExecuteBout refusals, defects, and replay. AuthorityEffect: None."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path

from anomalon.omega_engine.operations.domain.rop.result import Err as WolandErr
from anomalon.omega_engine.operations.domain.rop.result import Ok as WolandOk
from anomalon.omega_engine.operations.domain.rop.result import Refusal as WolandRefusal
from omega_engine_cognitive_operations.controllers.examine import to_command
from omega_engine_cognitive_operations.domain.probe import authority_codes
from omega_engine_cognitive_operations.domain.refusal import RefusalCode
from omega_engine_cognitive_operations.domain.value_objects import (
    ContentDigest,
    FindingCode,
    ProbeId,
    SubjectKind,
)
from omega_engine_cognitive_operations.frontend.cli.main import main
from omega_engine_cognitive_operations.infrastructure.filesystem_reader import (
    FilesystemSubjectReader,
)
from omega_engine_cognitive_operations.infrastructure.jsonl_ledger import JsonlLedger
from omega_engine_cognitive_operations.infrastructure.memory_ledger import MemoryLedger
from omega_engine_cognitive_operations.infrastructure.probes.dispatch import DispatchRunner
from omega_engine_cognitive_operations.use_cases.query_bout import get_bout
from omega_engine_cognitive_operations.use_cases.run_bout import ExecuteBout, execute

DOSSIER = (
    "omega_engine_cognitive_operations/documentation/special_access_programs/"
    "ana_000_forms_council_members/sample.yaml"
)


class FixedBindings:
    def __init__(self, ids: frozenset[str]) -> None:
        self._ids = ids

    def bound_ids(self):
        from omega_engine_cognitive_operations.domain.result import Ok

        return Ok(self._ids)


class BoomReader:
    def read(self, path: str):
        raise AssertionError(f"reader called for {path}")


def _run(root: Path, command: ExecuteBout, ledger=None, bindings=None):
    store = ledger if ledger is not None else MemoryLedger()
    catalog = bindings if bindings is not None else FixedBindings(frozenset())
    result = execute(
        command,
        FilesystemSubjectReader(root),
        DispatchRunner(),
        store,
        catalog,
    )
    return result, store


def _write(root: Path, relative: str, text: str) -> None:
    path = root / relative
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8", newline="\n")


def test_containment_refuses_escape_absolute_and_wrong_kind(tmp_path: Path) -> None:
    ledger = MemoryLedger()
    cases = (
        ExecuteBout(SubjectKind.TEST, "../secrets.py"),
        ExecuteBout(SubjectKind.CODE, "C:/Windows/notepad.exe"),
        ExecuteBout(SubjectKind.TEST, "http://example.test/a.py"),
        ExecuteBout(SubjectKind.COUNCIL_MEMBER, "omega_engine_governance/domain/foo.py"),
    )
    for command in cases:
        result = execute(command, BoomReader(), DispatchRunner(), ledger, FixedBindings(frozenset()))
        assert result.is_err()
        assert result.unwrap_err().code is RefusalCode.OUTSIDE_CONTAINMENT
    assert ledger.events == []


def test_missing_subject_emits_nothing(tmp_path: Path) -> None:
    result, ledger = _run(
        tmp_path,
        ExecuteBout(SubjectKind.TEST, "omega_engine_governance/tests/missing_subject.py"),
    )
    assert result.is_err()
    assert result.unwrap_err().code is RefusalCode.SUBJECT_MISSING
    assert [event.name for event in ledger.events] == []


def test_vacuous_and_substantive_tests(tmp_path: Path) -> None:
    relative = "omega_engine_governance/tests/sample_test.py"
    _write(
        tmp_path,
        relative,
        "def test_empty():\n    return 1\n\n"
        "def test_real():\n    result = 1\n    assert result == 1\n\n"
        "def test_none():\n    result = object()\n    assert result is not None\n\n"
        "def test_true_only():\n    assert True\n",
    )
    before = (tmp_path / relative).read_bytes()
    result, ledger = _run(tmp_path, ExecuteBout(SubjectKind.TEST, relative))
    assert result.is_ok()
    receipt = result.unwrap()
    assert (tmp_path / relative).read_bytes() == before
    lines = [finding.line for finding in receipt.findings]
    assert lines == [1, 8, 12]
    assert {finding.code for finding in receipt.findings} == {FindingCode.VACUOUS_TEST}
    names = [event.name for event in receipt.events]
    assert names[0] == "SubjectAdmitted"
    assert "BoutClosed" == names[-1]
    assert "DefectRecorded" in names
    assert receipt.antibodies[0].repair_class.value == "add_assertion"
    assert get_bout(ledger, receipt.bout_id.value).unwrap() == receipt.events


def test_replay_is_identical(tmp_path: Path) -> None:
    relative = "omega_engine_governance/tests/sample_test.py"
    _write(tmp_path, relative, "def test_empty():\n    return 1\n")
    command = ExecuteBout(SubjectKind.TEST, relative)
    first, _ledger_a = _run(tmp_path, command)
    second, _ledger_b = _run(tmp_path, command)
    assert first.unwrap().bout_id == second.unwrap().bout_id
    assert [event.event_id for event in first.unwrap().events] == [
        event.event_id for event in second.unwrap().events
    ]


def test_digest_mismatch(tmp_path: Path) -> None:
    relative = "omega_engine_governance/tests/sample_test.py"
    _write(tmp_path, relative, "def test_empty():\n    return 1\n")
    result, ledger = _run(
        tmp_path,
        ExecuteBout(
            SubjectKind.TEST,
            relative,
            expected_digest=ContentDigest("sha256:" + ("0" * 64)),
        ),
    )
    assert result.unwrap_err().code is RefusalCode.DIGEST_MISMATCH
    assert ledger.events == []


def test_authority_frontmatter_and_integer_flags(tmp_path: Path) -> None:
    assert authority_codes({"authority_effect": "none", "model_may_mint_real_world_authority": 0})[
        0
    ][0] is FindingCode.AUTHORITY_MINT
    assert authority_codes({"authority_effect": "none", "model_may_mint_real_world_authority": 1})[
        0
    ][0] is FindingCode.AUTHORITY_MINT
    assert authority_codes(
        {"authority_effect": "none", "model_may_mint_real_world_authority": False}
    ) == ()
    relative = ".agents/skills/sample/SKILL.md"
    _write(
        tmp_path,
        relative,
        "---\nmodel_may_mint_real_world_authority: false\n---\nbody\n",
    )
    missing, _ledger = _run(tmp_path, ExecuteBout(SubjectKind.SKILL, relative))
    assert [finding.code for finding in missing.unwrap().findings] == [
        FindingCode.UNDECLARED_AUTHORITY
    ]
    _write(
        tmp_path,
        relative,
        "---\nauthority_effect: none\nmodel_may_mint_real_world_authority: true\n---\n",
    )
    minted, _ledger = _run(tmp_path, ExecuteBout(SubjectKind.SKILL, relative))
    assert [finding.code for finding in minted.unwrap().findings] == [FindingCode.AUTHORITY_MINT]
    assert minted.unwrap().antibodies[0].repair_class.value == "declare_authority_none"


def test_dossier_binding(tmp_path: Path) -> None:
    _write(
        tmp_path,
        DOSSIER,
        "anomalon_actor_model:\n  metadata:\n    actor_id: actor_sample\n",
    )
    unbound, _ledger = _run(
        tmp_path,
        ExecuteBout(SubjectKind.COUNCIL_MEMBER, DOSSIER),
        bindings=FixedBindings(frozenset()),
    )
    assert [finding.code for finding in unbound.unwrap().findings] == [FindingCode.UNBOUND_DOSSIER]
    bound, _ledger = _run(
        tmp_path,
        ExecuteBout(SubjectKind.COUNCIL_MEMBER, DOSSIER),
        bindings=FixedBindings(frozenset({"actor_sample"})),
    )
    assert bound.unwrap().findings == ()


def test_domain_import_boundary(tmp_path: Path) -> None:
    dirty = "omega_engine_sample/domain/mod.py"
    clean = "omega_engine_sample/domain/clean.py"
    _write(tmp_path, dirty, "from omega_engine_sample.use_cases.things import thing\n")
    _write(tmp_path, clean, "from omega_engine_sample.domain.other import thing\n")
    bad, _ledger = _run(tmp_path, ExecuteBout(SubjectKind.CODE, dirty))
    assert [finding.code for finding in bad.unwrap().findings] == [FindingCode.OUTER_IMPORT]
    assert bad.unwrap().findings[0].line == 1
    good, _ledger = _run(tmp_path, ExecuteBout(SubjectKind.CODE, clean))
    assert good.unwrap().findings == ()

    # Regression: from <package> import outer_layer
    from_import_outer = "omega_engine_sample/domain/mod_outer.py"
    _write(tmp_path, from_import_outer, "from omega_engine_sample import infrastructure\n")
    res_from_outer, _ = _run(tmp_path, ExecuteBout(SubjectKind.CODE, from_import_outer))
    assert [f.code for f in res_from_outer.unwrap().findings] == [FindingCode.OUTER_IMPORT]
    assert res_from_outer.unwrap().findings[0].line == 1

    # Regression: from .. import outer_layer (module is None, level > 0)
    relative_import_outer = "omega_engine_sample/domain/mod_rel.py"
    _write(tmp_path, relative_import_outer, "from .. import infrastructure\n")
    res_rel_outer, _ = _run(tmp_path, ExecuteBout(SubjectKind.CODE, relative_import_outer))
    assert [f.code for f in res_rel_outer.unwrap().findings] == [FindingCode.OUTER_IMPORT]
    assert res_rel_outer.unwrap().findings[0].line == 1

    # Regression: from ... import outer_layer in nested domain package
    nested_rel_outer = "omega_engine_sample/domain/nested/mod_rel3.py"
    _write(tmp_path, nested_rel_outer, "from ... import infrastructure\n")
    res_rel3_outer, _ = _run(tmp_path, ExecuteBout(SubjectKind.CODE, nested_rel_outer))
    assert [f.code for f in res_rel3_outer.unwrap().findings] == [FindingCode.OUTER_IMPORT]
    assert res_rel3_outer.unwrap().findings[0].line == 1

    # Regression: relative import that actually resolves inside domain package is permitted
    nested_rel_inner = "omega_engine_sample/domain/nested/mod_rel_inner.py"
    _write(tmp_path, nested_rel_inner, "from . import infrastructure\n")
    res_rel_inner, _ = _run(tmp_path, ExecuteBout(SubjectKind.CODE, nested_rel_inner))
    assert res_rel_inner.unwrap().findings == ()

    mismatch, _ledger = _run(
        tmp_path,
        ExecuteBout(
            SubjectKind.CODE,
            "omega_engine_sample/app.py",
            probes=(ProbeId.DOMAIN_IMPORT_BOUNDARY,),
        ),
    )
    _write(tmp_path, "omega_engine_sample/app.py", "x = 1\n")
    mismatch, _ledger = _run(
        tmp_path,
        ExecuteBout(
            SubjectKind.CODE,
            "omega_engine_sample/app.py",
            probes=(ProbeId.DOMAIN_IMPORT_BOUNDARY,),
        ),
    )
    assert mismatch.unwrap_err().code is RefusalCode.KIND_PROBE_MISMATCH


def test_no_applicable_probes_refusal(tmp_path: Path) -> None:
    # Default-empty: admitted code outside domain/ with invalid python
    app_path = "omega_engine_sample/app.py"
    _write(tmp_path, app_path, "def broken(: syntax error\n")
    default_empty, ledger_1 = _run(tmp_path, ExecuteBout(SubjectKind.CODE, app_path))
    assert default_empty.is_err()
    assert default_empty.unwrap_err().code is RefusalCode.NO_APPLICABLE_PROBES
    assert ledger_1.events == []

    # Explicitly-empty: caller passes probes=()
    test_path = "omega_engine_governance/tests/sample_test.py"
    _write(tmp_path, test_path, "def test_ok(): assert 1 == 1\n")
    explicit_empty, ledger_2 = _run(
        tmp_path, ExecuteBout(SubjectKind.TEST, test_path, probes=())
    )
    assert explicit_empty.is_err()
    assert explicit_empty.unwrap_err().code is RefusalCode.NO_APPLICABLE_PROBES
    assert ledger_2.events == []


def test_authority_frontmatter_delimiter_and_hyphens(tmp_path: Path) -> None:
    # Plain description containing ---
    relative_plain = ".agents/skills/plain/SKILL.md"
    _write(
        tmp_path,
        relative_plain,
        "---\ndescription: before---after\nauthority_effect: none\nmodel_may_mint_real_world_authority: false\n---\nbody\n",
    )
    plain_res, _ = _run(tmp_path, ExecuteBout(SubjectKind.SKILL, relative_plain))
    assert plain_res.is_ok()
    assert plain_res.unwrap().findings == ()

    # Quoted description containing ---
    relative_quoted = ".agents/skills/quoted/SKILL.md"
    _write(
        tmp_path,
        relative_quoted,
        "---\ndescription: \"before---after\"\nauthority_effect: none\nmodel_may_mint_real_world_authority: false\n---\nbody\n",
    )
    quoted_res, _ = _run(tmp_path, ExecuteBout(SubjectKind.SKILL, relative_quoted))
    assert quoted_res.is_ok()
    assert quoted_res.unwrap().findings == ()

    # Indented --- inside block scalar is not a delimiter
    relative_block = ".agents/skills/block/SKILL.md"
    _write(
        tmp_path,
        relative_block,
        "---\n"
        "description: |\n"
        "  some text\n"
        "  ---\n"
        "  more text\n"
        "authority_effect: none\n"
        "model_may_mint_real_world_authority: false\n"
        "---\n"
        "body\n",
    )
    block_res, _ = _run(tmp_path, ExecuteBout(SubjectKind.SKILL, relative_block))
    assert block_res.is_ok()
    assert block_res.unwrap().findings == ()

    # Unclosed frontmatter header refuses with UNREADABLE_SUBJECT
    relative_unclosed = ".agents/skills/unclosed/SKILL.md"
    _write(
        tmp_path,
        relative_unclosed,
        "---\nauthority_effect: none\nmodel_may_mint_real_world_authority: false\n",
    )
    unclosed_res, _ = _run(tmp_path, ExecuteBout(SubjectKind.SKILL, relative_unclosed))
    assert unclosed_res.is_err()
    assert unclosed_res.unwrap_err().code is RefusalCode.UNREADABLE_SUBJECT
    assert "frontmatter is not closed" in unclosed_res.unwrap_err().detail

    # CRLF input preserves the actual witness line
    relative_crlf = ".agents/skills/crlf/SKILL.md"
    crlf_content = (
        "---\r\n"
        "description: sample\r\n"
        "authority_effect: none\r\n"
        "model_may_mint_real_world_authority: true\r\n"
        "---\r\n"
    )
    (tmp_path / relative_crlf).parent.mkdir(parents=True, exist_ok=True)
    (tmp_path / relative_crlf).write_bytes(crlf_content.encode("utf-8"))
    crlf_res, _ = _run(tmp_path, ExecuteBout(SubjectKind.SKILL, relative_crlf))
    assert crlf_res.is_ok()
    findings = crlf_res.unwrap().findings
    assert len(findings) == 1
    assert findings[0].code is FindingCode.AUTHORITY_MINT
    assert findings[0].line == 4


def test_dossier_binding_catalog_in_identity_and_divergent_write_rejection(tmp_path: Path) -> None:
    _write(
        tmp_path,
        DOSSIER,
        "anomalon_actor_model:\n  metadata:\n    actor_id: actor_sample\n",
    )
    ledger = JsonlLedger(tmp_path / "ledger")

    # Same subject + same bound IDs produces same identity
    res_a, _ = _run(
        tmp_path,
        ExecuteBout(SubjectKind.COUNCIL_MEMBER, DOSSIER),
        ledger=ledger,
        bindings=FixedBindings(frozenset({"actor_sample", "other_actor"})),
    )
    # Reordering bound IDs does not change bout_id
    res_b, _ = _run(
        tmp_path,
        ExecuteBout(SubjectKind.COUNCIL_MEMBER, DOSSIER),
        ledger=ledger,
        bindings=FixedBindings(frozenset({"other_actor", "actor_sample"})),
    )
    receipt_a = res_a.unwrap()
    receipt_b = res_b.unwrap()
    assert receipt_a.bout_id == receipt_b.bout_id

    # Changing membership produces different identity and leaves the first record readable
    res_diff, _ = _run(
        tmp_path,
        ExecuteBout(SubjectKind.COUNCIL_MEMBER, DOSSIER),
        ledger=ledger,
        bindings=FixedBindings(frozenset({"different_actor"})),
    )
    receipt_diff = res_diff.unwrap()
    assert receipt_diff.bout_id != receipt_a.bout_id
    # First record remains readable and unchanged
    assert ledger.events_for(receipt_a.bout_id.value) == receipt_a.events
    assert ledger.events_for(receipt_diff.bout_id.value) == receipt_diff.events

    # Divergent write under existing bout ID is refused without changing the file
    from omega_engine_cognitive_operations.domain.events import make_event
    divergent_event = make_event(
        receipt_a.bout_id.value,
        99,
        "DivergentEvent",
        {"foo": "bar"},
    )
    target_file = tmp_path / "ledger" / (receipt_a.bout_id.value.removeprefix("sha256:") + ".jsonl")
    file_bytes_before = target_file.read_bytes()

    divergent_append = ledger.append(receipt_a.events + (divergent_event,))
    assert divergent_append.is_err()
    assert divergent_append.unwrap_err().code is RefusalCode.LEDGER_CONFLICT
    assert target_file.read_bytes() == file_bytes_before


def test_cli_prints_refusal(tmp_path: Path, capsys) -> None:
    code = main(["--kind", "test", "--path", "../x.py", "--root", str(tmp_path)])
    assert code == 1
    assert capsys.readouterr().out.strip() == "OUTSIDE_CONTAINMENT"
    unknown = to_command("nope", "a.py", None)
    assert unknown.unwrap_err().code is RefusalCode.UNKNOWN_KIND
    bad_probe = to_command("test", "a.py", ["nope"])
    assert bad_probe.unwrap_err().code is RefusalCode.UNKNOWN_PROBE


class MockWolandResult:
    def __init__(self, receipt_id: str) -> None:
        self.receipt_id = receipt_id


class MockWolandService:
    def __init__(self, receipt_id: str = "sha256:fedcba9876543210") -> None:
        self.receipt_id = receipt_id
        self.calls: list[object] = []

    def execute_bout(self, request: object):
        # Woland's service returns a typed Result (2026-09-29 honest-gate change).
        self.calls.append(request)
        return WolandOk(MockWolandResult(self.receipt_id))


class FailingWolandService:
    def execute_bout(self, request: object) -> object:
        raise RuntimeError("the city service offline")


class RefusingWolandService:
    """A typed Woland refusal must not be read as a completed run."""

    def execute_bout(self, request: object):
        return WolandErr(
            WolandRefusal("EXECUTION_UNAVAILABLE", "no seat executor is configured")
        )


def test_cli_woland_dispatch_preserves_run_identity(tmp_path: Path, capsys) -> None:
    relative = "omega_engine_governance/tests/sample_test.py"
    _write(tmp_path, relative, "def test_ok():\n    assert 1 == 1\n")
    mock_service = MockWolandService(receipt_id="sha256:woland_run_abc123")
    code = main(
        ["--kind", "test", "--path", relative, "--root", str(tmp_path)],
        service=mock_service,
    )
    assert code == 0
    out = capsys.readouterr().out
    assert "The examination recorded no defects." in out
    assert "Woland Run: sha256:woland_run_abc123" in out
    assert len(mock_service.calls) == 1
    call = mock_service.calls[0]
    assert getattr(call, "carrier_context")["subject_path"] == relative
    assert getattr(call, "carrier_context")["findings"] == []


def test_cli_unavailable_execution_refusal(tmp_path: Path, capsys) -> None:
    relative = "omega_engine_governance/tests/sample_test.py"
    _write(tmp_path, relative, "def test_ok():\n    assert 1 == 1\n")
    failing_service = FailingWolandService()
    code = main(
        ["--kind", "test", "--path", relative, "--root", str(tmp_path)],
        service=failing_service,
    )
    assert code == 1
    out = capsys.readouterr().out
    assert out.strip() == "EXECUTION_UNAVAILABLE"


def test_cli_typed_woland_refusal_is_reported_not_read_as_a_run(tmp_path: Path, capsys) -> None:
    """Counterexample: the CLI read `.receipt_id` off whatever came back."""
    relative = "omega_engine_governance/tests/sample_test.py"
    _write(tmp_path, relative, "def test_ok():\n    assert 1 == 1\n")
    code = main(
        ["--kind", "test", "--path", relative, "--root", str(tmp_path)],
        service=RefusingWolandService(),
    )
    assert code == 1
    out = capsys.readouterr().out
    assert out.strip() == "EXECUTION_UNAVAILABLE"
    assert "Woland Run" not in out


def test_cli_woland_dispatch_preserves_defect_evidence(tmp_path: Path, capsys) -> None:
    relative = "omega_engine_governance/tests/sample_test.py"
    _write(tmp_path, relative, "def test_vacuous():\n    assert True\n")
    mock_service = MockWolandService()
    code = main(
        ["--kind", "test", "--path", relative, "--root", str(tmp_path)],
        service=mock_service,
    )
    assert code == 0
    assert len(mock_service.calls) == 1
    context = mock_service.calls[0].carrier_context
    assert context["evidence_receipt"].rstrip() in mock_service.calls[0].objective
    assert context["bout_id"] in mock_service.calls[0].objective
    assert context["findings"] == [
        {"probe_id": "vacuous_test", "code": "VACUOUS_TEST", "path": relative, "line": 1}
    ]
    assert context["antibodies"] == [
        {
            "probe_id": "vacuous_test",
            "code": "VACUOUS_TEST",
            "repair_class": "add_assertion",
            "path": relative,
            "line": 1,
            "authority_effect": "None",
        }
    ]
    out = capsys.readouterr().out
    assert "VACUOUS_TEST" in out
    assert f"Woland Run: {mock_service.receipt_id}" in out


def test_cli_actual_woland_e2e_dispatch(tmp_path: Path, capsys) -> None:
    """Verify the actual CLI path reaches the city without mock and preserves its run identity."""
    relative = "omega_engine_governance/tests/sample_test.py"
    _write(tmp_path, relative, "def test_ok():\n    assert 1 == 1\n")
    code = main(["--kind", "test", "--path", relative, "--root", str(tmp_path)])
    assert code == 0
    out = capsys.readouterr().out
    assert "The examination recorded no defects." in out
    assert "Woland Run: sha256:" in out


def test_cli_actual_woland_persists_defect_evidence(tmp_path: Path, capsys) -> None:
    relative = "omega_engine_governance/tests/sample_test.py"
    source = "def test_vacuous():\n    assert True\n"
    _write(tmp_path, relative, source)
    code = main(["--kind", "test", "--path", relative, "--root", str(tmp_path)])
    assert code == 0
    summaries = (
        list((tmp_path / "_ic" / "woland" / "runs").glob("*/summary.json"))
        or list((tmp_path / "_intelligence" / "_woland" / "runs").glob("*/summary.json"))
    )
    assert len(summaries) == 1
    summary = json.loads(summaries[0].read_text(encoding="utf-8"))
    objective = summary["objective"]
    assert "VACUOUS_TEST" in objective
    assert f"add_assertion at {relative}:1" in objective
    assert "sha256:" + hashlib.sha256(source.encode("utf-8")).hexdigest() in objective
    assert summary["authority_effect"] == "None"
    assert f"Woland Run: {summary['receipt_id']}" in capsys.readouterr().out


def test_jsonl_ledger_roundtrip(tmp_path: Path) -> None:
    relative = "omega_engine_governance/tests/sample_test.py"
    _write(tmp_path, relative, "def test_real():\n    assert 1 == 1\n")
    ledger = JsonlLedger(tmp_path / "ledger")
    result, _store = _run(tmp_path, ExecuteBout(SubjectKind.TEST, relative), ledger=ledger)
    receipt = result.unwrap()
    assert receipt.findings == ()
    restored = JsonlLedger(tmp_path / "ledger").events_for(receipt.bout_id.value)
    assert restored == receipt.events
