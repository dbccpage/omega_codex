"""Real subprocess regression: repeated review must not add cache payloads."""
import hashlib
import sys

from anomalon.omega_engine.research_papers.use_cases.paper_review import cli


def test_stage3_repeated_execution_leaves_source_tree_unchanged(tmp_path, monkeypatch):
    paper = tmp_path / "paper"
    tests = paper / "code" / "tests"
    tests.mkdir(parents=True)
    (paper / "pyproject.toml").write_text("[tool.pytest.ini_options]\n", encoding="utf-8")
    (paper / "code" / "helper.py").write_text("ANSWER = 42\n", encoding="utf-8")
    (tests / "test_answer.py").write_text(
        "def test_answer():\n"
        "    import importlib.util\n"
        "    from pathlib import Path\n"
        "    path = Path(__file__).resolve().parents[1] / 'helper.py'\n"
        "    spec = importlib.util.spec_from_file_location('helper', path)\n"
        "    module = importlib.util.module_from_spec(spec)\n"
        "    spec.loader.exec_module(module)\n"
        "    assert module.ANSWER == 42\n",
        encoding="utf-8",
    )
    monkeypatch.setattr(cli, "_get_python_runner", lambda: [sys.executable])
    for name in ("PYTHONDONTWRITEBYTECODE", "PYTEST_ADDOPTS", "RUFF_NO_CACHE"):
        monkeypatch.delenv(name, raising=False)

    def snapshot():
        return {p.relative_to(paper).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
                for p in paper.rglob("*") if p.is_file()}

    before = snapshot()
    for _ in range(2):
        result = cli.run_stage_3(paper)
        assert result.status == "PASS", result.errors
        assert "1 passed" in result.details["pytest_files"]["test_answer.py"]
        assert snapshot() == before
