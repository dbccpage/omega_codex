"""The README's check commands run named files, never a bare directory.

AuthorityEffect: None. This reads README.md and compares text.
"""

from __future__ import annotations

import re
from pathlib import Path

REPO = Path(__file__).resolve().parents[3]
_PYTEST = re.compile(r"-m\s+pytest\b(?P<args>.*)")


def test_readme_has_no_bare_directory_pytest_command() -> None:
    offenders = []
    for number, line in enumerate((REPO / "README.md").read_text(encoding="utf-8").splitlines(), 1):
        match = _PYTEST.search(line)
        if not match:
            continue
        targets = [t for t in match.group("args").split() if not t.startswith("-")]
        if not targets or any(".py" not in t for t in targets):
            offenders.append((number, line.strip()))
    assert offenders == []


def test_readme_names_the_scoped_runner_and_it_exists() -> None:
    text = (REPO / "README.md").read_text(encoding="utf-8")
    assert "scripts/run_scoped_python_task.py" in text
    assert (REPO / "scripts" / "run_scoped_python_task.py").is_file()
