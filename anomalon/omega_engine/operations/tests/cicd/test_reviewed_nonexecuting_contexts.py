"""Exact reviewed fixtures do not authorize live calls or unregistered copies."""

import hashlib
import json

import pytest

from anomalon.omega_engine.operations.use_cases.cicd import challenge_harness_lints as lints

SOURCE = b'payload = "load_dotenv()"\n'


@pytest.fixture
def estate(tmp_path, monkeypatch):
    path = tmp_path / "tests/negative_fixture.py"
    path.parent.mkdir()
    path.write_bytes(SOURCE)
    baseline = tmp_path / "baseline.json"
    baseline.write_text(json.dumps({"schema": lints.BASELINE_SCHEMA, "lints": {}}))
    descriptor = (
        "tests/negative_fixture.py",
        hashlib.sha256(SOURCE).hexdigest(),
        "provider_path",
        "load_dotenv_call",
        1,
        "nonexecuted negative fixture literal",
    )
    monkeypatch.setattr(lints, "REVIEWED_CONTEXT_ROOT", tmp_path, raising=False)
    monkeypatch.setattr(lints, "REVIEWED_NONEXECUTING_CONTEXTS", (descriptor,), raising=False)
    return tmp_path, path, baseline, descriptor


def run(estate, report=True):
    root, _, baseline, _ = estate
    argv = ["--repo-root", str(root), "--lint", "provider_path", "--baseline", str(baseline)]
    return lints.main([*argv, "--report"] if report else argv)


def test_exact_reviewed_literal_is_reported_without_being_a_live_call(estate, capsys):
    root, _, _, _ = estate
    assert len(lints.run_lints(root, ("provider_path",))["provider_path"]) == 1
    assert run(estate) == 0
    output = capsys.readouterr().out
    assert "findings=1" in output and "reviewed_nonexecuting_context=1" in output
    assert "REVIEWED_NONEXECUTING_CONTEXT tests/negative_fixture.py::load_dotenv_call x1" in output


@pytest.mark.parametrize("mutation", ["execute", "append", "delete", "crlf"])
def test_changed_reviewed_source_cannot_receive_context_handling(estate, capsys, mutation):
    _, path, _, _ = estate
    if mutation == "execute":
        path.write_bytes(SOURCE + b"exec(payload)\n")
    elif mutation == "append":
        path.write_bytes(SOURCE + SOURCE)
    elif mutation == "delete":
        path.unlink()
    else:
        path.write_bytes(SOURCE.replace(b"\n", b"\r\n"))
    assert run(estate) == 2
    output = capsys.readouterr()
    assert "REVIEWED_CONTEXT_REFUSED" in output.err and ": PASS" not in output.out


def test_unregistered_copy_remains_a_new_finding(estate, capsys):
    root, _, _, _ = estate
    (root / "live.py").write_bytes(SOURCE)
    assert run(estate) == 1
    assert "NEW live.py::load_dotenv_call" in capsys.readouterr().out


def test_external_scan_cannot_borrow_context_from_another_root(estate, tmp_path, monkeypatch):
    monkeypatch.setattr(lints, "REVIEWED_CONTEXT_ROOT", tmp_path / "other")
    assert run(estate) == 1


@pytest.mark.parametrize(
    "index,value",
    [
        (0, "../outside.py"),
        (1, "bad"),
        (2, "unknown"),
        (3, ""),
        (4, True),
        (4, 0),
        (4, -1),
        (4, 2),
        (5, ""),
    ],
)
def test_malformed_or_overbroad_protected_descriptor_refuses(estate, monkeypatch, index, value):
    *_, descriptor = estate
    modified = list(descriptor)
    modified[index] = value
    monkeypatch.setattr(lints, "REVIEWED_NONEXECUTING_CONTEXTS", (tuple(modified),))
    assert run(estate) == 2


def test_duplicate_descriptor_cannot_double_discount_raw_findings(estate, monkeypatch):
    *_, descriptor = estate
    monkeypatch.setattr(lints, "REVIEWED_NONEXECUTING_CONTEXTS", (descriptor, descriptor))
    assert run(estate) == 2


def test_post_scan_context_mutation_is_refused(estate, monkeypatch, capsys):
    _, path, _, _ = estate
    original = lints.run_lints

    def mutate_after_scan(*args, **kwargs):
        results = original(*args, **kwargs)
        path.write_bytes(SOURCE + b"exec(payload)\n")
        return results

    monkeypatch.setattr(lints, "run_lints", mutate_after_scan)
    assert run(estate) == 2
    assert "REVIEWED_CONTEXT_REFUSED" in capsys.readouterr().err


def test_real_reviewed_sources_match_pins_and_exact_raw_counts():
    assert hasattr(lints, "reviewed_context_counts")
    results = lints.run_lints(lints.REVIEWED_CONTEXT_ROOT, ("provider_path",))
    counts = lints.reviewed_context_counts(lints.REVIEWED_CONTEXT_ROOT, ("provider_path",), results)
    assert sum(counts["provider_path"].values()) == 7


def test_unselected_lints_do_not_receive_provider_context_discounts(estate, monkeypatch):
    root, _, _, _ = estate
    assert hasattr(lints, "reviewed_context_counts")
    assert lints.reviewed_context_counts(root, ("import_boundary",), {"import_boundary": []}) == {}
