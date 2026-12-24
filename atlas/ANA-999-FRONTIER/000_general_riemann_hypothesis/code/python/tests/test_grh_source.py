import hashlib
import importlib.util
import runpy
import shutil
from pathlib import Path

import pytest


path = Path(__file__).resolve().parents[1] / "measure_grh_source.py"
spec = importlib.util.spec_from_file_location("measure_grh_source", path)
measure = importlib.util.module_from_spec(spec)
spec.loader.exec_module(measure)


def test_frontier_score_and_imports():
    result = measure.audit()
    assert result["local_modules"] == 794
    assert result["count"] == {
        "files": 793, "code_lines": 1140, "lines_over_100": 814, "width": 100,
        "score": 49372, "code_characters": 4884292, "physical_lines": 1934,
    }


@pytest.mark.parametrize(("change", "failure"), [
    ("statement", "trusted Statements"), ("type", "endpoint names and types"),
    ("proof", "proof source tree"),
])
def test_changes_to_trusted_statements_endpoints_and_proof_bodies(tmp_path, change, failure):
    project = tmp_path / "entry"
    shutil.copytree(measure.PROJECT / "src", project / "src")
    for name in ("lake-manifest.json", "lean-toolchain"):
        shutil.copyfile(measure.PROJECT / name, project / name)
    if change == "statement":
        path = project / "src/Statements.lean"
        before, after = "s.re = 1 / 2", "True"
    elif change == "type":
        path = project / "src/Main.lean"
        before, after = ":RiemannHypothesis:=", ":True:="
    else:
        path = project / "src/Main.lean"
        # Equal width and identical endpoint types still leave a different proof.
        before, after = ":=New.grh theorem", ":=by rfl  theorem"
    original = path.read_text(encoding="utf-8")
    assert before in original
    path.write_text(original.replace(before, after, 1), encoding="utf-8")
    with pytest.raises(ValueError, match=failure):
        measure.audit(project)


def test_missing_packed_import_is_rejected(tmp_path):
    (tmp_path / "Main.lean").write_text("import Other theorem test : True := trivial\n")
    rules = runpy.run_path(str(measure.PROJECT / "tools/leaderboard_count.py"))
    with pytest.raises(ValueError, match="missing or external project source: Other"):
        measure.count_sources(tmp_path, rules)


def test_joined_archive_rejects_reordered_and_truncated_parts(tmp_path):
    verify = runpy.run_path(str(path.with_name("verify_grh_sources.py")))["verify_original_archive"]
    first, last = tmp_path / "proof.part01", tmp_path / "proof.part02"
    record = {
        "parts": 2, "first_part": first.as_uri(), "last_part": last.as_uri(),
        "joined_bytes": 4, "joined_sha256": hashlib.sha256(b"abcd").hexdigest(),
    }
    first.write_bytes(b"ab")
    last.write_bytes(b"cd")
    verify(record)

    for a, b in [(b"cd", b"ab"), (b"ab", b"c"), (b"ab", b"cde")]:
        first.write_bytes(a)
        last.write_bytes(b)
        with pytest.raises(ValueError, match="original archive"):
            verify(record)
