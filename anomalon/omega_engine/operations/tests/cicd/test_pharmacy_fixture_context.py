"""The reviewed pharmacy fixture is source-bound text, not a provider execution."""

import ast
import hashlib
import json

import pytest

from anomalon.omega_engine.operations.use_cases.cicd import challenge_harness_lints as lints

RELATIVE = "omega_engine_epistemic_immune_system/domain/pharmacy_templates.py"


@pytest.fixture
def estate(tmp_path, monkeypatch):
    source = (lints.EVALUATOR_ROOT / RELATIVE).read_bytes()
    descriptors = tuple(
        item for item in lints.REVIEWED_NONEXECUTING_CONTEXTS if item[0] == RELATIVE
    )
    assert len(descriptors) == 1
    path = tmp_path / RELATIVE
    path.parent.mkdir(parents=True)
    path.write_bytes(source)
    baseline = tmp_path / "baseline.json"
    baseline.write_text(json.dumps({"schema": lints.BASELINE_SCHEMA, "lints": {}}))
    monkeypatch.setattr(lints, "REVIEWED_CONTEXT_ROOT", tmp_path)
    monkeypatch.setattr(lints, "REVIEWED_NONEXECUTING_CONTEXTS", descriptors)
    return tmp_path, path, baseline


def run(estate):
    root, _, baseline = estate
    return lints.main(
        [
            "--repo-root",
            str(root),
            "--lint",
            "provider_path",
            "--baseline",
            str(baseline),
            "--report",
        ]
    )


def test_actual_finding_is_only_the_negative_fixture_argument(monkeypatch):
    source = lints.EVALUATOR_ROOT / RELATIVE
    tree = ast.parse(source.read_bytes())
    values = [
        value
        for node in ast.walk(tree)
        if isinstance(node, ast.Dict)
        for key, value in zip(node.keys, node.values)
        if isinstance(key, ast.Constant) and key.value == "implicit_credential_discovery"
    ]
    assert len(values) == 1
    call = values[0]
    assert isinstance(call, ast.Call) and isinstance(call.func, ast.Name)
    assert call.func.id == "AntibodyTemplate" and len(call.args) == 7
    literal = call.args[5]
    assert isinstance(literal, ast.Constant) and type(literal.value) is str
    assert (
        hashlib.sha256(literal.value.encode()).hexdigest()
        == "bba8058df390ea83ab1ad3a6790b6c833ad523cb2ea3ee3a30a3cb6cac0d4983"
    )
    findings = lints.lint_provider_path(lints.EVALUATOR_ROOT, [RELATIVE])
    assert len(findings) == 1 and findings[0].detail == "load_dotenv_call"
    # Supply only the pharmacy descriptor: other reviewed paths need their own
    # complete raw counts, and are already checked by their existing tests.
    monkeypatch.setattr(
        lints,
        "REVIEWED_NONEXECUTING_CONTEXTS",
        tuple(item for item in lints.REVIEWED_NONEXECUTING_CONTEXTS if item[0] == RELATIVE),
    )
    counts = lints.reviewed_context_counts(
        lints.EVALUATOR_ROOT, ("provider_path",), {"provider_path": findings}
    )
    assert counts.get("provider_path", {}).get(findings[0].key, 0) == 1


def test_exact_fixture_remains_visible_in_raw_report(estate, capsys):
    assert run(estate) == 0
    output = capsys.readouterr().out
    assert "findings=1" in output and "reviewed_nonexecuting_context=1" in output


@pytest.mark.parametrize("mutation", ["execution", "duplicate", "delete"])
def test_edited_fixture_or_added_execution_cannot_borrow_pin(estate, mutation):
    assert run(estate) == 0
    path = estate[1]
    if mutation == "delete":
        path.unlink()
    else:
        path.write_bytes(
            path.read_bytes()
            + (b"\nexec('pass')\n" if mutation == "execution" else path.read_bytes())
        )
    assert run(estate) == 2


def test_unregistered_live_copy_stays_blocking(estate):
    assert run(estate) == 0
    (estate[0] / "unregistered.py").write_bytes(estate[1].read_bytes())
    assert run(estate) == 1


def test_change_after_scan_refuses(estate, monkeypatch):
    assert run(estate) == 0
    original = lints.run_lints

    def mutate(*args, **kwargs):
        result = original(*args, **kwargs)
        estate[1].write_bytes(estate[1].read_bytes() + b"\nexec('pass')\n")
        return result

    monkeypatch.setattr(lints, "run_lints", mutate)
    assert run(estate) == 2
