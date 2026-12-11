"""Regression tests for the fail-closed cognitive-warfare binding gate.

The original register documented six fail-opens while keeping them green. These
tests assert the repaired behavior: unavailable inputs, malformed declarations,
unexercised canaries, unresolved defenses, and swapped baseline identities are
all observable failures.

AuthorityEffect: None.
"""

from __future__ import annotations

import importlib.util
import json
from pathlib import Path
from typing import Any

import pytest

REPO_ROOT = Path(__file__).resolve().parents[2]
GATE_PATH = (
    REPO_ROOT / "omega_engine_governance" / "anomalon_councils" / "cognitive_warfare_gate.py"
)
REAL_UID = "cognitive_exploits:argument_exploit_patterns:4"


@pytest.fixture(scope="module")
def gate() -> Any:
    spec = importlib.util.spec_from_file_location("cognitive_warfare_gate", GATE_PATH)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class _SwapPaths:
    def __init__(self, gate: Any, **overrides: str):
        self._gate = gate
        self._overrides = overrides
        self._saved: dict[str, Any] = {}

    def __enter__(self) -> Any:
        self._saved = {key: getattr(self._gate, key) for key in self._overrides}
        for key, value in self._overrides.items():
            setattr(self._gate, key, value)
        return self._gate

    def __exit__(self, *exc: object) -> None:
        for key, value in self._saved.items():
            setattr(self._gate, key, value)


def _paths(gate: Any, **overrides: str) -> _SwapPaths:
    return _SwapPaths(gate, **overrides)


def _manifest(frontmatter: str) -> str:
    return f"---\n{frontmatter}\n---\n\nbody\n"


def _codes(findings: list[dict[str, Any]]) -> set[str]:
    return {str(finding["code"]) for finding in findings}


def _catalog(path: Path, *records: dict[str, Any]) -> Path:
    path.write_text(
        "".join(json.dumps(record) + "\n" for record in records), encoding="utf-8"
    )
    return path


def _registry(path: Path, *uids: str) -> Path:
    path.write_text(
        json.dumps(
            {
                "schema_version": "omega.cognitive-warfare-defense-registry.v1",
                "defenses": [
                    {
                        "uid": uid,
                        "evidence_path": "omega_engine_governance/anomalon_councils/lineage_attack_surface.py",
                    }
                    for uid in uids
                ],
            }
        ),
        encoding="utf-8",
    )
    return path


def test_unasserted_string_does_not_credit_canary_coverage(gate: Any, tmp_path: Path) -> None:
    canaries = tmp_path / "canaries"
    canaries.mkdir()
    (canaries / "test_nothing.py").write_text(
        f'UNUSED = "{REAL_UID}"\n\n\ndef test_nothing():\n    assert True\n',
        encoding="utf-8",
    )

    with _paths(gate, TESTS_DIR=str(canaries)):
        covered, findings = gate.load_tested_canary_vectors_ast_with_findings()

    assert REAL_UID not in covered
    assert findings == []


def test_parametrized_value_is_covered_when_the_test_exercises_it(
    gate: Any, tmp_path: Path
) -> None:
    canaries = tmp_path / "canaries"
    canaries.mkdir()
    (canaries / "test_exercised.py").write_text(
        "import pytest\n\n"
        "@pytest.mark.parametrize(\"canary_uid\", [\"cognitive_exploits:argument_exploit_patterns:4\"])\n"
        "def test_exercised(canary_uid):\n"
        "    assert canary_uid in {\"cognitive_exploits:argument_exploit_patterns:4\"}\n",
        encoding="utf-8",
    )

    with _paths(gate, TESTS_DIR=str(canaries)):
        covered, findings = gate.load_tested_canary_vectors_ast_with_findings()

    assert REAL_UID in covered
    assert findings == []


def test_unparseable_canary_is_a_typed_finding(gate: Any, tmp_path: Path) -> None:
    canaries = tmp_path / "canaries"
    canaries.mkdir()
    (canaries / "test_broken.py").write_text("def broken(\n", encoding="utf-8")

    with _paths(gate, TESTS_DIR=str(canaries)):
        _, findings = gate.load_tested_canary_vectors_ast_with_findings()

    assert "UNPARSEABLE_CANARY" in _codes(findings)


def test_unquoted_manifest_declaration_is_retained_and_refused(
    gate: Any, tmp_path: Path
) -> None:
    agents = tmp_path / "agents"
    agents.mkdir()
    (agents / "unquoted.md").write_text(
        _manifest(f"attack_vectors:\n  - {REAL_UID}"), encoding="utf-8"
    )

    with _paths(gate, AGENTS_DIR=str(agents)):
        manifests, findings = gate.load_manifest_declarations_with_findings()

    assert manifests["unquoted.md"]["attack_vectors"] == [REAL_UID]
    assert "UNQUOTED_MANIFEST_DECLARATION" in _codes(findings)


def test_manifest_without_frontmatter_is_a_typed_finding(gate: Any, tmp_path: Path) -> None:
    agents = tmp_path / "agents"
    agents.mkdir()
    (agents / "nofm.md").write_text("no frontmatter\n", encoding="utf-8")

    with _paths(gate, AGENTS_DIR=str(agents)):
        _, findings = gate.load_manifest_declarations_with_findings()

    assert "MANIFEST_FRONTMATTER_MISSING" in _codes(findings)


def test_unresolved_countermeasure_is_a_gate_finding(gate: Any, tmp_path: Path) -> None:
    agents = tmp_path / "agents"
    agents.mkdir()
    (agents / "countermeasure.md").write_text(
        _manifest('immune_countermeasures:\n  - "defense:does_not_exist"'),
        encoding="utf-8",
    )
    canaries = tmp_path / "canaries"
    canaries.mkdir()
    catalog = _catalog(tmp_path / "catalog.jsonl", {"uid": REAL_UID})
    registry = _registry(tmp_path / "registry.json")

    with _paths(
        gate,
        AGENTS_DIR=str(agents),
        TESTS_DIR=str(canaries),
        EXPLOITS_PATH=str(catalog),
        DEFENSE_REGISTRY_PATH=str(registry),
    ):
        findings = gate.run_gate_audit()

    assert "UNRESOLVED_COUNTERMEASURE_UID" in _codes(findings)


def test_missing_or_malformed_catalog_never_means_an_empty_catalog(
    gate: Any, tmp_path: Path
) -> None:
    registry = _registry(tmp_path / "registry.json")
    malformed = (tmp_path / "malformed.jsonl")
    malformed.write_text("{not-json}\n", encoding="utf-8")

    with _paths(
        gate,
        EXPLOITS_PATH=str(malformed),
        DEFENSE_REGISTRY_PATH=str(registry),
    ):
        _, _, malformed_findings = gate.load_exploit_and_defense_catalogs_with_findings()
    with _paths(
        gate,
        EXPLOITS_PATH=str(tmp_path / "missing.jsonl"),
        DEFENSE_REGISTRY_PATH=str(registry),
    ):
        _, _, missing_findings = gate.load_exploit_and_defense_catalogs_with_findings()

    assert "MALFORMED_EXPLOIT_CATALOG_ENTRY" in _codes(malformed_findings)
    assert "MISSING_EXPLOIT_CATALOG" in _codes(missing_findings)


def test_defense_registry_evidence_path_cannot_escape_the_repository(
    gate: Any, tmp_path: Path
) -> None:
    outside = tmp_path / "outside.py"
    outside.write_text("# not repository evidence\n", encoding="utf-8")
    registry = tmp_path / "registry.json"
    registry.write_text(
        json.dumps(
            {
                "schema_version": "omega.cognitive-warfare-defense-registry.v1",
                "defenses": [
                    {
                        "uid": "defense:outside_evidence",
                        "evidence_path": str(outside),
                    }
                ],
            }
        ),
        encoding="utf-8",
    )

    with _paths(gate, DEFENSE_REGISTRY_PATH=str(registry)):
        _, findings = gate._load_defense_registry()

    assert "INVALID_DEFENSE_REGISTRY_ENTRY" in _codes(findings)


def test_identity_baseline_rejects_a_same_count_finding_swap(
    gate: Any, tmp_path: Path
) -> None:
    old_finding = {"code": "OLD", "target": "old", "message": "old finding"}
    current_finding = {"code": "NEW", "target": "new", "message": "new finding"}
    baseline = tmp_path / "baseline.json"
    baseline.write_text(
        json.dumps(
            {
                "schema_version": "omega.cognitive-warfare-gate-baseline.v2",
                "finding_count": 1,
                "finding_identities": [gate._finding_identity(old_finding)],
            }
        ),
        encoding="utf-8",
    )

    findings = gate.verify_findings_against_baseline([current_finding], baseline)

    assert "NEW_FINDING_NOT_IN_BASELINE" in _codes(findings)


def test_missing_baseline_is_a_refusal(gate: Any, tmp_path: Path) -> None:
    findings = gate.verify_findings_against_baseline([], tmp_path / "missing.json")
    assert "MISSING_BASELINE" in _codes(findings)


def test_baseline_write_requires_explicit_human_environment(
    gate: Any, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.delenv("OMEGA_AUTHORIZE_BASELINE_WRITE", raising=False)
    assert gate.main(["--write-baseline"]) == 1


def test_obsolete_manifest_gate_is_retired_from_active_local_ci() -> None:
    from omega_engine_operations.infrastructure.cicd.gate_catalog_loader import (
        ensure_gate_catalog,
    )

    ensure_gate_catalog()
    from omega_engine_operations.domain import cicd as protocol

    assert all(
        gate.gate_id != "cognitive_warfare_binding_v1"
        for gate in protocol.active_gate_specs()
    )


def test_an_extra_conflicting_exploit_row_is_outside_the_baseline(
    gate: Any, tmp_path: Path
) -> None:
    """One new conflicting body must be refused even when the rest is baselined.

    Mutation: drop the CONFLICTING_EXPLOIT_BODY emission and verify stays empty.
    """
    source = Path(gate.EXPLOITS_PATH)
    copy = tmp_path / "exploits.jsonl"
    copy.write_bytes(source.read_bytes())
    first = {"uid": "cognitive_exploits:probe:extra", "properties": {}}
    second = {
        "uid": "cognitive_exploits:probe:extra",
        "properties": {"probe": "other"},
    }
    with copy.open("a", encoding="utf-8", newline="\n") as handle:
        handle.write(json.dumps(first) + "\n")
        handle.write(json.dumps(second) + "\n")

    with _paths(gate, EXPLOITS_PATH=str(copy)):
        findings = gate.run_gate_audit()
        refusals = gate.verify_findings_against_baseline(findings)

    assert any(
        finding["code"] == "CONFLICTING_EXPLOIT_BODY"
        and finding["target"] == "cognitive_exploits:probe:extra"
        for finding in findings
    )
    assert "NEW_FINDING_NOT_IN_BASELINE" in _codes(refusals)


# ---------------------------------------------------------------------------
# The entrypoint
# ---------------------------------------------------------------------------
#
# `main` was the largest untested region in the gate. Everything above can be
# fail-closed while the command an operator actually runs exits 0 on findings,
# or lets an agent write its own baseline. The `--write-baseline` guard is a
# governance control, not a convenience: it is what stops the thing being
# audited from authorising its own clean sheet.


def test_main_refuses_a_baseline_write_without_the_human_environment(
    gate: Any,
    capsys: pytest.CaptureFixture[str],
    monkeypatch: pytest.MonkeyPatch,
    tmp_path: Path,
) -> None:
    """An agent must not be able to authorise its own baseline.

    This is the control that makes the shrink-only ratchet mean anything: if
    `--write-baseline` were self-serve, any run could adopt its own findings as
    the new floor and every subsequent run would pass.

    `BASELINE_PATH` is redirected even though this test expects a REFUSAL. The
    first version of it was not, and running the mutation that removes the guard
    wrote the committed baseline for real -- it came back CRLF in an LF-only
    repository. A test for a guard must not depend on that guard holding.

    Mutation: drop the environment check in `main` and this fails.
    """
    monkeypatch.delenv("OMEGA_AUTHORIZE_BASELINE_WRITE", raising=False)
    monkeypatch.setattr(gate, "BASELINE_PATH", str(tmp_path / "never_written.json"))

    code = gate.main(["--write-baseline"])

    out = capsys.readouterr().out
    assert code == 1
    assert "REFUSAL" in out
    assert "OMEGA_AUTHORIZE_BASELINE_WRITE" in out


def test_main_refuses_a_baseline_write_when_the_variable_is_not_exactly_one(
    gate: Any,
    capsys: pytest.CaptureFixture[str],
    monkeypatch: pytest.MonkeyPatch,
    tmp_path: Path,
) -> None:
    """`"true"`, `"yes"` and `"0"` are not authorisation.

    The paired control for the test above: without it, a check of mere presence
    rather than value would pass there while accepting
    `OMEGA_AUTHORIZE_BASELINE_WRITE=0`.

    Mutation: weaken the comparison to a truthiness test and this fails.
    """
    monkeypatch.setenv("OMEGA_AUTHORIZE_BASELINE_WRITE", "true")
    redirected = tmp_path / "never_written.json"
    monkeypatch.setattr(gate, "BASELINE_PATH", str(redirected))

    code = gate.main(["--write-baseline"])

    assert code == 1
    assert "REFUSAL" in capsys.readouterr().out
    assert not redirected.exists(), "a refused write still touched the baseline"


def test_main_writes_the_baseline_when_a_human_authorised_it(
    gate: Any,
    capsys: pytest.CaptureFixture[str],
    monkeypatch: pytest.MonkeyPatch,
    tmp_path: Path,
) -> None:
    """The positive control for the refusals above.

    Without it, a `--write-baseline` that refused unconditionally would pass
    both refusal tests while being entirely broken.

    Written to a tmp_path, never to the committed baseline.

    Mutation: make `_write_baseline` a no-op and this fails.
    """
    target = tmp_path / "baseline.json"
    monkeypatch.setenv("OMEGA_AUTHORIZE_BASELINE_WRITE", "1")
    monkeypatch.setattr(gate, "BASELINE_PATH", str(target))

    code = gate.main(["--write-baseline"])

    out = capsys.readouterr().out
    assert code == 0
    assert "Wrote authorized baseline" in out
    assert target.is_file()

    payload = json.loads(target.read_text(encoding="utf-8"))
    assert payload["schema_version"] == gate.BASELINE_SCHEMA
    assert payload["finding_count"] == len(payload["finding_identities"])


def test_an_authorised_baseline_write_is_lf_not_crlf(
    gate: Any, monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    """The repository is LF-only; a governance tool may not write CRLF into it.

    Found by running this file's own mutation harness on Windows: the guard was
    removed, the real write happened, and the committed baseline came back CRLF
    with byte-identical content -- a diff that says nothing changed and dirties
    the tree anyway.

    Mutation: drop `newline="\\n"` from `_write_baseline` and this fails on
    Windows.
    """
    target = tmp_path / "baseline.json"
    monkeypatch.setenv("OMEGA_AUTHORIZE_BASELINE_WRITE", "1")
    monkeypatch.setattr(gate, "BASELINE_PATH", str(target))

    gate.main(["--write-baseline"])

    data = target.read_bytes()
    assert b"\r\n" not in data, "the baseline was written with CRLF line endings"
    assert b"\n" in data


def test_main_fails_and_names_the_finding_when_the_baseline_refuses(
    gate: Any, capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch
) -> None:
    """A refused identity must exit non-zero AND say which one.

    An exit code with no name is a gate an operator cannot act on.

    Mutation: `return 0` after printing baseline findings and this fails.
    """
    refusal = {"code": "BASELINE_IDENTITY_REFUSED", "message": "a new finding identity appeared"}
    monkeypatch.setattr(gate, "verify_findings_against_baseline", lambda findings: [refusal])

    code = gate.main([])

    out = capsys.readouterr().out
    assert code == 1
    assert "GATE FAILED" in out
    assert "BASELINE_IDENTITY_REFUSED" in out
    assert "a new finding identity appeared" in out


def test_main_prints_every_current_finding_it_found(
    gate: Any, capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch
) -> None:
    """Findings are reported individually, not just counted.

    Mutation: delete the `for finding in findings` loop and this fails while
    the count line still prints.
    """
    monkeypatch.setattr(
        gate,
        "run_gate_audit",
        lambda: [{"code": "EXAMPLE_CODE", "message": "an example finding"}],
    )
    monkeypatch.setattr(gate, "verify_findings_against_baseline", lambda findings: [])

    gate.main([])

    out = capsys.readouterr().out
    assert "Current findings: 1" in out
    assert "EXAMPLE_CODE" in out
    assert "an example finding" in out


def test_main_rejects_write_baseline_and_verify_together(gate: Any) -> None:
    """The two modes are mutually exclusive; argparse must enforce it.

    Mutation: build the two flags as ordinary arguments rather than a mutually
    exclusive group and this stops raising.
    """
    with pytest.raises(SystemExit):
        gate.main(["--write-baseline", "--verify"])


# ---------------------------------------------------------------------------
# The two loaders, and what they do with input they cannot trust
# ---------------------------------------------------------------------------
#
# The original register's sixth fail-open was `except Exception: pass` on
# catalog load: destroying 12,370 of 12,390 lines yielded a clean sheet. The
# repair replaced silence with typed findings, and these exercise each one.
# A loader that returns an empty set on malformed input is a gate that reports
# every council immune because it read no defenses at all.


def _registry_raw(path: Path, payload: Any) -> Path:
    path.write_text(json.dumps(payload), encoding="utf-8")
    return path


def test_a_missing_defense_registry_is_a_finding_not_an_empty_set(
    gate: Any, tmp_path: Path
) -> None:
    """Mutation: `return set(), []` when the file is absent and this fails."""
    with _paths(gate, DEFENSE_REGISTRY_PATH=str(tmp_path / "absent.json")):
        defenses, findings = gate._load_defense_registry()

    assert defenses == set()
    assert "MISSING_DEFENSE_REGISTRY" in _codes(findings)


def test_an_unparseable_defense_registry_is_a_finding(gate: Any, tmp_path: Path) -> None:
    """The sixth fail-open, in the registry rather than the catalog.

    Mutation: swallow the JSONDecodeError and this fails.
    """
    path = tmp_path / "registry.json"
    path.write_text("{ not json", encoding="utf-8")

    with _paths(gate, DEFENSE_REGISTRY_PATH=str(path)):
        defenses, findings = gate._load_defense_registry()

    assert defenses == set()
    assert "MALFORMED_DEFENSE_REGISTRY" in _codes(findings)


def test_a_defense_registry_with_the_wrong_schema_is_a_finding(
    gate: Any, tmp_path: Path
) -> None:
    path = _registry_raw(
        tmp_path / "registry.json", {"schema_version": "v0", "defenses": []}
    )

    with _paths(gate, DEFENSE_REGISTRY_PATH=str(path)):
        _, findings = gate._load_defense_registry()

    assert "DEFENSE_REGISTRY_SCHEMA_MISMATCH" in _codes(findings)


def test_a_defense_registry_whose_defenses_are_not_a_list_is_a_finding(
    gate: Any, tmp_path: Path
) -> None:
    path = _registry_raw(
        tmp_path / "registry.json",
        {"schema_version": gate.DEFENSE_REGISTRY_SCHEMA, "defenses": {"a": 1}},
    )

    with _paths(gate, DEFENSE_REGISTRY_PATH=str(path)):
        defenses, findings = gate._load_defense_registry()

    assert defenses == set()
    assert "MALFORMED_DEFENSE_REGISTRY" in _codes(findings)


def test_a_defense_entry_that_is_not_an_object_is_a_finding(
    gate: Any, tmp_path: Path
) -> None:
    path = _registry_raw(
        tmp_path / "registry.json",
        {"schema_version": gate.DEFENSE_REGISTRY_SCHEMA, "defenses": ["a string"]},
    )

    with _paths(gate, DEFENSE_REGISTRY_PATH=str(path)):
        _, findings = gate._load_defense_registry()

    assert "INVALID_DEFENSE_REGISTRY_ENTRY" in _codes(findings)


@pytest.mark.parametrize(
    "entry",
    [
        {"uid": "not_a_defense_uid", "evidence_path": "README.md"},
        {"uid": "defense:ok", "evidence_path": ""},
        {"uid": "defense:ok"},
        {"evidence_path": "README.md"},
        {"uid": "defense:ok", "evidence_path": "does/not/exist.py"},
    ],
    ids=["wrong-namespace", "empty-evidence", "no-evidence", "no-uid", "absent-evidence"],
)
def test_a_defense_entry_without_real_evidence_is_a_finding(
    gate: Any, tmp_path: Path, entry: dict
) -> None:
    """A declared defence must name a file that exists.

    This is the defect the epic describes: 15 declared `defense:*` strings that
    bound to nothing, so every council claimed immunity via a defence with no
    evidence behind it.

    Mutation: drop the `evidence_is_in_tree` conjunct and the last row passes.
    """
    path = _registry_raw(
        tmp_path / "registry.json",
        {"schema_version": gate.DEFENSE_REGISTRY_SCHEMA, "defenses": [entry]},
    )

    with _paths(gate, DEFENSE_REGISTRY_PATH=str(path)):
        defenses, findings = gate._load_defense_registry()

    assert defenses == set()
    assert "INVALID_DEFENSE_REGISTRY_ENTRY" in _codes(findings)


def test_a_well_formed_defense_entry_is_accepted(gate: Any, tmp_path: Path) -> None:
    """The positive control.

    Every refusal above would pass for a loader that accepted nothing, which
    would make the whole defence namespace permanently empty.
    """
    path = _registry(tmp_path / "registry.json", "defense:REAL_ONE")

    with _paths(gate, DEFENSE_REGISTRY_PATH=str(path)):
        defenses, findings = gate._load_defense_registry()

    assert defenses == {"defense:REAL_ONE"}
    assert findings == []


def test_a_repeated_defense_uid_is_a_finding(gate: Any, tmp_path: Path) -> None:
    """`records[uid] = data` would silently prefer the last occurrence.

    Mutation: drop the duplicate check and this fails.
    """
    path = _registry(tmp_path / "registry.json", "defense:SAME", "defense:SAME")

    with _paths(gate, DEFENSE_REGISTRY_PATH=str(path)):
        defenses, findings = gate._load_defense_registry()

    assert defenses == {"defense:SAME"}
    assert "DUPLICATE_DEFENSE_REGISTRY_UID" in _codes(findings)


# ---------------------------------------------------------------------------
# The exploit catalog
# ---------------------------------------------------------------------------


def test_a_missing_exploit_catalog_is_a_finding(gate: Any, tmp_path: Path) -> None:
    """Mutation: return empty sets without a finding and this fails.

    An absent catalog reading as "no exploits" is the shape of the original
    fail-open: nothing to check, therefore nothing wrong.
    """
    with _paths(
        gate,
        EXPLOITS_PATH=str(tmp_path / "absent.jsonl"),
        DEFENSE_REGISTRY_PATH=str(_registry(tmp_path / "r.json")),
    ):
        exploits, defenses, findings = (
            gate.load_exploit_and_defense_catalogs_with_findings()
        )

    assert exploits == set()
    assert "MISSING_EXPLOIT_CATALOG" in _codes(findings)


def test_a_malformed_catalog_row_names_the_catalog(gate: Any, tmp_path: Path) -> None:
    """A corrupt row must blame the catalog, never a manifest.

    The epic records the original behaviour: corrupting one row blamed three
    innocent manifests and never named the catalog.
    """
    catalog = tmp_path / "exploits.jsonl"
    catalog.write_text('{"uid": "cognitive_exploits:a:1"}\n{ broken\n', encoding="utf-8")

    with _paths(
        gate,
        EXPLOITS_PATH=str(catalog),
        DEFENSE_REGISTRY_PATH=str(_registry(tmp_path / "r.json")),
    ):
        exploits, _, findings = gate.load_exploit_and_defense_catalogs_with_findings()

    codes = _codes(findings)
    assert "MALFORMED_EXPLOIT_CATALOG_ENTRY" in codes
    assert "cognitive_exploits:a:1" in exploits


def test_blank_catalog_lines_are_skipped_without_a_finding(
    gate: Any, tmp_path: Path
) -> None:
    """The negative control for the row parser.

    A parser that flagged every line it could not turn into a record would
    report the blank separators in the real 12,390-line catalog.
    """
    catalog = tmp_path / "exploits.jsonl"
    catalog.write_text(
        '\n{"uid": "cognitive_exploits:a:1"}\n\n\n', encoding="utf-8"
    )

    with _paths(
        gate,
        EXPLOITS_PATH=str(catalog),
        DEFENSE_REGISTRY_PATH=str(_registry(tmp_path / "r.json")),
    ):
        exploits, _, findings = gate.load_exploit_and_defense_catalogs_with_findings()

    assert exploits == {"cognitive_exploits:a:1"}
    assert "MALFORMED_EXPLOIT_CATALOG_ENTRY" not in _codes(findings)


# ---------------------------------------------------------------------------
# Row-level validation of the 12,390-line exploit catalog
# ---------------------------------------------------------------------------
#
# One bad row must not take the catalog down, and must not be waved through
# either. Each case below is a row shape that would otherwise contribute a uid,
# a property bag, or a countermeasure list that nothing checked.


def _rows(path: Path, *lines: str) -> Path:
    path.write_text("".join(line + "\n" for line in lines), encoding="utf-8")
    return path


def _load_catalog(gate: Any, tmp_path: Path, catalog: Path):
    with _paths(
        gate,
        EXPLOITS_PATH=str(catalog),
        DEFENSE_REGISTRY_PATH=str(_registry(tmp_path / "r.json")),
    ):
        return gate.load_exploit_and_defense_catalogs_with_findings()


@pytest.mark.parametrize(
    "row",
    [
        "[1, 2]",
        '"a bare string"',
        "42",
    ],
    ids=["list", "string", "number"],
)
def test_a_catalog_row_that_is_not_an_object_is_a_finding(
    gate: Any, tmp_path: Path, row: str
) -> None:
    """Valid JSON, wrong shape. Mutation: drop the `type(record) is not dict`
    check and `record.get` raises instead of reporting."""
    catalog = _rows(tmp_path / "c.jsonl", row)

    _, _, findings = _load_catalog(gate, tmp_path, catalog)

    assert "INVALID_EXPLOIT_CATALOG_ENTRY" in _codes(findings)


@pytest.mark.parametrize(
    "row",
    [
        "{}",
        '{"uid": ""}',
        '{"uid": 7}',
        '{"uid": "has spaces"}',
        '{"uid": "-leading-dash"}',
    ],
    ids=["no-uid", "empty-uid", "numeric-uid", "spaced-uid", "noncanonical-uid"],
)
def test_a_catalog_row_without_a_canonical_uid_is_a_finding(
    gate: Any, tmp_path: Path, row: str
) -> None:
    """The uid is the identity everything else keys on.

    Mutation: relax `_UID_VALUE` and the last two rows are accepted.
    """
    catalog = _rows(tmp_path / "c.jsonl", row)

    exploits, _, findings = _load_catalog(gate, tmp_path, catalog)

    assert exploits == set()
    assert "INVALID_EXPLOIT_CATALOG_ENTRY" in _codes(findings)


def test_a_catalog_row_with_non_object_properties_is_a_finding(
    gate: Any, tmp_path: Path
) -> None:
    catalog = _rows(
        tmp_path / "c.jsonl", '{"uid": "cognitive_exploits:a:1", "properties": []}'
    )

    exploits, _, findings = _load_catalog(gate, tmp_path, catalog)

    assert "cognitive_exploits:a:1" in exploits
    assert "INVALID_EXPLOIT_CATALOG_ENTRY" in _codes(findings)


@pytest.mark.parametrize(
    "countermeasures",
    [
        '"defense:not_a_list"',
        '["not_a_defense_uid"]',
        '[7]',
        '["defense:has spaces"]',
    ],
    ids=["string", "wrong-namespace", "number", "noncanonical"],
)
def test_a_catalog_row_with_malformed_countermeasures_is_a_finding(
    gate: Any, tmp_path: Path, countermeasures: str
) -> None:
    """Countermeasure uids are what manifests resolve against.

    A malformed list that loaded silently would populate the defence namespace
    with values no manifest could ever match, which is the shape of the defect
    the epic records: 15 declarations binding to nothing.

    Mutation: drop the `startswith("defense:")` conjunct and row two passes.
    """
    catalog = _rows(
        tmp_path / "c.jsonl",
        '{"uid": "cognitive_exploits:a:1", "properties": {"countermeasure_uids": '
        + countermeasures
        + "}}",
    )

    _, defenses, findings = _load_catalog(gate, tmp_path, catalog)

    assert defenses == set()
    assert "INVALID_COUNTERMEASURE_CATALOG_ENTRY" in _codes(findings)


def test_well_formed_countermeasures_populate_the_defense_namespace(
    gate: Any, tmp_path: Path
) -> None:
    """The positive control.

    Every rejection above would pass for a loader that discarded all
    countermeasures, and the gate would then report every declared defence
    unresolved.
    """
    catalog = _rows(
        tmp_path / "c.jsonl",
        '{"uid": "cognitive_exploits:a:1", "properties": '
        '{"countermeasure_uids": ["defense:real_one", "defense:real_two"]}}',
    )

    exploits, defenses, findings = _load_catalog(gate, tmp_path, catalog)

    assert exploits == {"cognitive_exploits:a:1"}
    assert defenses == {"defense:real_one", "defense:real_two"}
    assert findings == []


def test_a_row_with_no_properties_key_is_accepted(gate: Any, tmp_path: Path) -> None:
    """`properties` is optional; absence is not malformation.

    Mutation: make `properties` required and the real catalog, where most rows
    omit it, reports thousands of findings.
    """
    catalog = _rows(tmp_path / "c.jsonl", '{"uid": "cognitive_exploits:a:1"}')

    exploits, defenses, findings = _load_catalog(gate, tmp_path, catalog)

    assert exploits == {"cognitive_exploits:a:1"}
    assert defenses == set()
    assert findings == []


def test_a_repeated_exploit_body_is_one_duplicate_finding(
    gate: Any, tmp_path: Path
) -> None:
    """The same canonical body is one duplicate, and the first body stays stored.

    Mutation: emit the finding on every later line and the third copy adds a second.
    """
    row = (
        '{"uid": "cognitive_exploits:a:1", "properties": '
        '{"countermeasure_uids": ["defense:one"]}}'
    )
    catalog = _rows(tmp_path / "c.jsonl", row, row, row)

    exploits, defenses, findings = _load_catalog(gate, tmp_path, catalog)

    duplicates = [item for item in findings if item["code"] == "DUPLICATE_EXPLOIT_UID"]
    assert exploits == {"cognitive_exploits:a:1"}
    assert defenses == {"defense:one"}
    assert len(duplicates) == 1
    assert duplicates[0]["line"] == 2
    assert duplicates[0]["target"] == "cognitive_exploits:a:1"


def test_a_conflicting_exploit_body_keeps_the_first_record(
    gate: Any, tmp_path: Path
) -> None:
    """A later different body is a conflict and does not replace the first defenses."""
    catalog = _rows(
        tmp_path / "c.jsonl",
        (
            '{"uid": "cognitive_exploits:a:1", "properties": '
            '{"countermeasure_uids": ["defense:one"]}}'
        ),
        (
            '{"uid": "cognitive_exploits:a:1", "properties": '
            '{"countermeasure_uids": ["defense:two"]}}'
        ),
    )

    _exploits, defenses, findings = _load_catalog(gate, tmp_path, catalog)

    conflicts = [item for item in findings if item["code"] == "CONFLICTING_EXPLOIT_BODY"]
    assert defenses == {"defense:one"}
    assert len(conflicts) == 1
    assert conflicts[0]["line"] == 2
    assert "DUPLICATE_EXPLOIT_UID" not in _codes(findings)


def test_one_uid_can_be_both_duplicated_and_conflicting(
    gate: Any, tmp_path: Path
) -> None:
    """Identical repeats and a differing body are two findings for the same uid."""
    same = '{"uid": "cognitive_exploits:a:1", "properties": {}}'
    other = '{"uid": "cognitive_exploits:a:1", "properties": {"probe": "other"}}'
    catalog = _rows(tmp_path / "c.jsonl", same, same, other)

    _exploits, _defenses, findings = _load_catalog(gate, tmp_path, catalog)

    codes = [item["code"] for item in findings]
    assert codes.count("DUPLICATE_EXPLOIT_UID") == 1
    assert codes.count("CONFLICTING_EXPLOIT_BODY") == 1


def test_null_and_empty_indicator_values_are_not_findings(
    gate: Any, tmp_path: Path
) -> None:
    """JSON null and an empty list are non-coverage, not malformed indicators."""
    catalog = _rows(
        tmp_path / "c.jsonl",
        '{"uid": "cognitive_exploits:a:1", "properties": {"detection_indicators": null}}',
        '{"uid": "cognitive_exploits:a:2", "properties": {"detection_indicators": []}}',
    )

    exploits, _defenses, findings = _load_catalog(gate, tmp_path, catalog)

    assert exploits == {"cognitive_exploits:a:1", "cognitive_exploits:a:2"}
    assert "MALFORMED_DETECTION_INDICATORS" not in _codes(findings)
    assert "TOP_LEVEL_DETECTION_INDICATORS" not in _codes(findings)


def test_a_string_indicator_is_malformed_once_per_uid(gate: Any, tmp_path: Path) -> None:
    """A non-empty non-list indicator is a finding, once, even when the row repeats."""
    row = (
        '{"uid": "cognitive_exploits:a:1", "properties": '
        '{"detection_indicators": "needle"}}'
    )
    catalog = _rows(tmp_path / "c.jsonl", row, row)

    _exploits, _defenses, findings = _load_catalog(gate, tmp_path, catalog)

    malformed = [
        item for item in findings if item["code"] == "MALFORMED_DETECTION_INDICATORS"
    ]
    assert len(malformed) == 1
    assert malformed[0]["target"] == "cognitive_exploits:a:1"
    assert "DUPLICATE_EXPLOIT_UID" in _codes(findings)


def test_a_top_level_indicator_key_is_its_own_finding(gate: Any, tmp_path: Path) -> None:
    """The nested field is the only coverage path. A top-level key is not coverage."""
    catalog = _rows(
        tmp_path / "c.jsonl",
        (
            '{"uid": "cognitive_exploits:a:1", "detection_indicators": ["needle"], '
            '"properties": {}}'
        ),
    )

    _exploits, _defenses, findings = _load_catalog(gate, tmp_path, catalog)

    assert "TOP_LEVEL_DETECTION_INDICATORS" in _codes(findings)
    assert "MALFORMED_DETECTION_INDICATORS" not in _codes(findings)


def test_an_empty_string_inside_an_indicator_list_is_malformed(
    gate: Any, tmp_path: Path
) -> None:
    catalog = _rows(
        tmp_path / "c.jsonl",
        (
            '{"uid": "cognitive_exploits:a:1", "properties": '
            '{"detection_indicators": ["needle", ""]}}'
        ),
    )

    _exploits, _defenses, findings = _load_catalog(gate, tmp_path, catalog)

    assert "MALFORMED_DETECTION_INDICATORS" in _codes(findings)


def test_a_list_of_indicator_strings_is_not_a_finding(gate: Any, tmp_path: Path) -> None:
    catalog = _rows(
        tmp_path / "c.jsonl",
        (
            '{"uid": "cognitive_exploits:a:1", "properties": '
            '{"detection_indicators": ["needle"]}}'
        ),
    )

    _exploits, _defenses, findings = _load_catalog(gate, tmp_path, catalog)

    assert findings == []


def test_one_bad_row_does_not_discard_the_good_rows_around_it(
    gate: Any, tmp_path: Path
) -> None:
    """The original fail-open inverted: a corrupt row must not empty the catalog.

    Destroying 12,370 of 12,390 lines once yielded GATE PASSED. The opposite
    failure -- one bad row voiding the other 12,389 -- would be just as blind.
    """
    catalog = _rows(
        tmp_path / "c.jsonl",
        '{"uid": "cognitive_exploits:a:1"}',
        "{ not json",
        '{"uid": "cognitive_exploits:a:2"}',
    )

    exploits, _, findings = _load_catalog(gate, tmp_path, catalog)

    assert exploits == {"cognitive_exploits:a:1", "cognitive_exploits:a:2"}
    assert "MALFORMED_EXPLOIT_CATALOG_ENTRY" in _codes(findings)


# ---------------------------------------------------------------------------
# Inline declarations: `attack_vectors: ["uid"]` on one line
# ---------------------------------------------------------------------------
#
# The block form is exercised above. The inline form goes through
# `ast.literal_eval`, which is a much wider door: it will happily return a
# tuple, a dict, a number, or raise on a half-written list. A manifest whose
# declaration silently parses to nothing is a council with no declared attack
# surface, which reads exactly like a council that declared none.


def _inline_manifest(gate: Any, tmp_path: Path, declaration: str):
    agents = tmp_path / "agents"
    agents.mkdir(exist_ok=True)
    (agents / "inline.md").write_text(_manifest(declaration), encoding="utf-8")

    with _paths(gate, AGENTS_DIR=str(agents)):
        return gate.load_manifest_declarations_with_findings()


@pytest.mark.parametrize(
    "declaration",
    [
        'attack_vectors: ["unterminated"',
        "attack_vectors: [",
        "attack_vectors: [,]",
    ],
    ids=["unterminated", "open-bracket", "lone-comma"],
)
def test_an_unparseable_inline_declaration_is_a_finding(
    gate: Any, tmp_path: Path, declaration: str
) -> None:
    """Mutation: let the `SyntaxError` escape and the whole scan dies on one
    manifest instead of reporting it."""
    manifests, findings = _inline_manifest(gate, tmp_path, declaration)

    assert manifests.get("inline.md", {}).get("attack_vectors", []) == []
    assert "MALFORMED_MANIFEST_DECLARATION" in _codes(findings)


@pytest.mark.parametrize(
    "declaration",
    [
        'attack_vectors: {"a": 1}',
        'attack_vectors: "cognitive_exploits:a:1"',
        "attack_vectors: 42",
        'attack_vectors: ("cognitive_exploits:a:1",)',
    ],
    ids=["dict", "string", "number", "tuple"],
)
def test_an_inline_declaration_that_is_not_a_list_is_a_finding(
    gate: Any, tmp_path: Path, declaration: str
) -> None:
    """A tuple and a string both iterate, so a missing type check would let
    both through -- the string one character at a time.

    Mutation: drop the `type(values) is not list` check and this fails.
    """
    manifests, findings = _inline_manifest(gate, tmp_path, declaration)

    assert manifests.get("inline.md", {}).get("attack_vectors", []) == []
    assert "MALFORMED_MANIFEST_DECLARATION" in _codes(findings)


def test_a_non_canonical_value_is_dropped_and_reported(gate: Any, tmp_path: Path) -> None:
    """The good values in the same list survive.

    Reporting the whole list would punish a council for one typo; dropping the
    bad value silently would let a uid that matches nothing count as a
    declaration. Both halves are asserted.

    Mutation: `return []` instead of `continue` and the surviving uid is lost.
    """
    manifests, findings = _inline_manifest(
        gate,
        tmp_path,
        'attack_vectors: ["cognitive_exploits:a:1", "has spaces", 7]',
    )

    assert manifests["inline.md"]["attack_vectors"] == ["cognitive_exploits:a:1"]
    assert "MALFORMED_MANIFEST_DECLARATION" in _codes(findings)


def test_a_well_formed_inline_declaration_is_accepted_without_findings(
    gate: Any, tmp_path: Path
) -> None:
    """The positive control for every rejection above."""
    manifests, findings = _inline_manifest(
        gate,
        tmp_path,
        'attack_vectors: ["cognitive_exploits:a:1", "cognitive_exploits:a:2"]',
    )

    assert manifests["inline.md"]["attack_vectors"] == [
        "cognitive_exploits:a:1",
        "cognitive_exploits:a:2",
    ]
    assert "MALFORMED_MANIFEST_DECLARATION" not in _codes(findings)


def test_an_empty_inline_list_is_a_declaration_of_nothing_not_an_error(
    gate: Any, tmp_path: Path
) -> None:
    """Declaring no attack vectors is a legitimate statement.

    An empty declaration leaves the manifest out of the returned mapping
    entirely rather than recording an empty list -- asserted as the behaviour
    that holds, since either representation is a council with no declared
    surface and neither is an error.

    Mutation: treat the empty list as malformed and every council that
    declares an empty surface becomes a finding.
    """
    manifests, findings = _inline_manifest(gate, tmp_path, "attack_vectors: []")

    assert manifests.get("inline.md", {}).get("attack_vectors", []) == []
    assert "MALFORMED_MANIFEST_DECLARATION" not in _codes(findings)


def test_an_inline_countermeasure_list_is_parsed_by_the_same_rules(
    gate: Any, tmp_path: Path
) -> None:
    """`immune_countermeasures` goes through the same parser as attack_vectors.

    The epic's fourth defect was that countermeasures were parsed and never
    read; this pins that they are at least parsed by the same rules.
    """
    manifests, findings = _inline_manifest(
        gate, tmp_path, 'immune_countermeasures: ["defense:real", "bad value"]'
    )

    assert manifests["inline.md"]["immune_countermeasures"] == ["defense:real"]
    assert "MALFORMED_MANIFEST_DECLARATION" in _codes(findings)


# ---------------------------------------------------------------------------
# Block-form declarations, and which files are manifests at all
# ---------------------------------------------------------------------------


def _agents_dir(gate: Any, tmp_path: Path, files: dict[str, str]):
    agents = tmp_path / "agents"
    agents.mkdir(exist_ok=True)
    for name, body in files.items():
        (agents / name).write_text(body, encoding="utf-8")

    with _paths(gate, AGENTS_DIR=str(agents)):
        return gate.load_manifest_declarations_with_findings()


def test_a_non_bullet_continuation_line_is_a_finding(gate: Any, tmp_path: Path) -> None:
    """A block list whose second line is not a bullet is malformed.

    Silently stopping at the stray line would truncate the declaration and
    report a smaller attack surface than the council wrote down.

    Mutation: `break` instead of reporting and the second uid disappears with
    no finding.
    """
    manifests, findings = _agents_dir(
        gate,
        tmp_path,
        {
            "block.md": _manifest(
                'attack_vectors:\n'
                '  - "cognitive_exploits:a:1"\n'
                "  this line is not a bullet\n"
                '  - "cognitive_exploits:a:2"'
            )
        },
    )

    assert "MALFORMED_MANIFEST_DECLARATION" in _codes(findings)
    assert manifests["block.md"]["attack_vectors"] == [
        "cognitive_exploits:a:1",
        "cognitive_exploits:a:2",
    ]


def test_a_blank_line_inside_a_block_list_is_not_a_finding(
    gate: Any, tmp_path: Path
) -> None:
    """The paired control. Blank lines are formatting, not malformation.

    Mutation: drop the `not candidate.strip()` branch and every manifest that
    spaces out its list becomes a finding.
    """
    manifests, findings = _agents_dir(
        gate,
        tmp_path,
        {
            "spaced.md": _manifest(
                'attack_vectors:\n'
                '  - "cognitive_exploits:a:1"\n'
                "\n"
                '  - "cognitive_exploits:a:2"'
            )
        },
    )

    assert "MALFORMED_MANIFEST_DECLARATION" not in _codes(findings)
    assert manifests["spaced.md"]["attack_vectors"] == [
        "cognitive_exploits:a:1",
        "cognitive_exploits:a:2",
    ]


def test_a_following_top_level_key_ends_the_block_list(gate: Any, tmp_path: Path) -> None:
    """The next key terminates the list; it is not swallowed into it.

    Mutation: drop the `_TOP_LEVEL_KEY` break and `name:` is read as a
    continuation, producing a finding on a well-formed manifest.
    """
    manifests, findings = _agents_dir(
        gate,
        tmp_path,
        {
            "terminated.md": _manifest(
                'attack_vectors:\n  - "cognitive_exploits:a:1"\nname: some-council'
            )
        },
    )

    assert "MALFORMED_MANIFEST_DECLARATION" not in _codes(findings)
    assert manifests["terminated.md"]["attack_vectors"] == ["cognitive_exploits:a:1"]


@pytest.mark.parametrize("name", ["_partial.md", ".hidden.md"])
def test_an_underscore_or_dot_prefixed_file_is_not_a_manifest(
    gate: Any, tmp_path: Path, name: str
) -> None:
    """Templates and drafts are not councils.

    Mutation: drop the prefix filter and a `_template.md` with placeholder uids
    is scanned as though a council had declared them.
    """
    manifests, findings = _agents_dir(
        gate,
        tmp_path,
        {name: _manifest('attack_vectors:\n  - "cognitive_exploits:a:1"')},
    )

    assert name not in manifests
    assert findings == []


def test_a_real_manifest_beside_a_skipped_one_is_still_read(
    gate: Any, tmp_path: Path
) -> None:
    """The negative control for the filter above.

    A scanner that skipped everything would pass both rows of that test while
    reading no councils at all.
    """
    manifests, _ = _agents_dir(
        gate,
        tmp_path,
        {
            "_skipped.md": _manifest('attack_vectors:\n  - "cognitive_exploits:a:9"'),
            "real.md": _manifest('attack_vectors:\n  - "cognitive_exploits:a:1"'),
        },
    )

    assert "_skipped.md" not in manifests
    assert manifests["real.md"]["attack_vectors"] == ["cognitive_exploits:a:1"]


def test_yaml_flow_uids_that_literal_eval_rejects_are_kept(
    gate: Any, tmp_path: Path
) -> None:
    """A YAML flow list of bare uids is a declaration, not a malformed list.

    `ast.literal_eval` rejects the colons. The fallback must keep both uids.
    """
    manifests, findings = _inline_manifest(
        gate,
        tmp_path,
        "attack_vectors: [cognitive_exploits:a:1, cognitive_exploits:a:2]",
    )

    assert manifests["inline.md"]["attack_vectors"] == [
        "cognitive_exploits:a:1",
        "cognitive_exploits:a:2",
    ]
    assert "MALFORMED_MANIFEST_DECLARATION" not in _codes(findings)


def test_an_immunity_heading_without_declaration_keys_is_prose_only(
    gate: Any, tmp_path: Path
) -> None:
    manifests, findings = _agents_dir(
        gate,
        tmp_path,
        {"prose.md": "---\nname: prose\n---\n\n# Immunity notes\n\ntext\n"},
    )

    assert "prose.md" not in manifests
    assert "PROSE_ONLY_MANIFEST" in _codes(findings)


def test_a_stub_without_an_immunity_heading_is_not_a_finding(
    gate: Any, tmp_path: Path
) -> None:
    _manifests, findings = _agents_dir(
        gate,
        tmp_path,
        {"stub.md": "---\nname: stub\n---\n\n# Role\n\ntext\n"},
    )

    assert "PROSE_ONLY_MANIFEST" not in _codes(findings)
    assert "MANIFEST_FRONTMATTER_MISSING" not in _codes(findings)


def test_a_declared_manifest_with_an_immunity_heading_is_not_prose_only(
    gate: Any, tmp_path: Path
) -> None:
    _manifests, findings = _agents_dir(
        gate,
        tmp_path,
        {
            "declared.md": _manifest('attack_vectors: ["cognitive_exploits:a:1"]')
            + "# Immunity\n"
        },
    )

    assert "PROSE_ONLY_MANIFEST" not in _codes(findings)


def test_an_overridden_agents_dir_does_not_scan_sibling_hosts(
    gate: Any, tmp_path: Path
) -> None:
    _manifests, findings = _inline_manifest(
        gate,
        tmp_path,
        'attack_vectors: ["cognitive_exploits:a:1"]',
    )

    assert "MISSING_AGENT_HOST" not in _codes(findings)
    assert "HOST_MANIFEST_DIVERGENCE" not in _codes(findings)


def _plant_hosts(root: Path, bodies: dict[str, dict[str, str]]) -> None:
    for host, files in bodies.items():
        directory = root / host / "agents"
        directory.mkdir(parents=True)
        for name, text in files.items():
            (directory / name).write_text(text, encoding="utf-8")


def test_identical_host_mirrors_are_one_manifest(gate: Any, tmp_path: Path) -> None:
    body = _manifest('attack_vectors: ["cognitive_exploits:a:1"]')
    _plant_hosts(
        tmp_path,
        {host: {"same.md": body} for host in (".agents", ".claude", ".codex", ".grok")},
    )

    with _paths(
        gate,
        ROOT_DIR=str(tmp_path),
        AGENTS_DIR=str(tmp_path / ".agents" / "agents"),
    ):
        manifests, findings = gate.load_manifest_declarations_with_findings()

    assert manifests["same.md"]["attack_vectors"] == ["cognitive_exploits:a:1"]
    assert "HOST_MANIFEST_DIVERGENCE" not in _codes(findings)
    assert "MISSING_AGENT_HOST" not in _codes(findings)


def test_a_missing_agent_host_is_a_finding(gate: Any, tmp_path: Path) -> None:
    body = _manifest('attack_vectors: ["cognitive_exploits:a:1"]')
    _plant_hosts(tmp_path, {".agents": {"same.md": body}})

    with _paths(
        gate,
        ROOT_DIR=str(tmp_path),
        AGENTS_DIR=str(tmp_path / ".agents" / "agents"),
    ):
        manifests, findings = gate.load_manifest_declarations_with_findings()

    assert manifests["same.md"]["attack_vectors"] == ["cognitive_exploits:a:1"]
    missing = {item["host"] for item in findings if item["code"] == "MISSING_AGENT_HOST"}
    assert missing == {".claude", ".codex", ".grok"}


def test_different_host_bytes_are_a_divergence(gate: Any, tmp_path: Path) -> None:
    canonical = _manifest('attack_vectors: ["cognitive_exploits:a:1"]')
    other = _manifest('attack_vectors: ["cognitive_exploits:a:2"]')
    _plant_hosts(
        tmp_path,
        {
            ".agents": {"same.md": canonical},
            ".claude": {"same.md": canonical},
            ".codex": {"same.md": other},
            ".grok": {"same.md": canonical},
        },
    )

    with _paths(
        gate,
        ROOT_DIR=str(tmp_path),
        AGENTS_DIR=str(tmp_path / ".agents" / "agents"),
    ):
        manifests, findings = gate.load_manifest_declarations_with_findings()

    assert manifests["same.md"]["attack_vectors"] == ["cognitive_exploits:a:1"]
    assert "HOST_MANIFEST_DIVERGENCE" in _codes(findings)
