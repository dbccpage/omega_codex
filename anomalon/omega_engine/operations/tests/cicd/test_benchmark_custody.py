"""BCG-01 acceptance: null and tamper agents score 0 on a two-task local
fixture; a trial without a custody receipt is UNCOUNTED; zero spend.

    python -m pytest anomalon/omega_engine/operations/tests/cicd/test_benchmark_custody.py -q
"""
from __future__ import annotations

import shutil
from pathlib import Path

import pytest

from anomalon.omega_engine.operations.use_cases.cicd.benchmark_custody import (
    COUNTED,
    FRESH_TREE,
    NOT_A_REPOSITORY,
    NOT_OBSERVED,
    UNCOUNTED,
    CustodyRefusal,
    FreshTreeRunner,
    PinnedImage,
    Task,
    Trial,
    count_trial,
    floor_check,
    run_trial,
    tally,
    tamper_agent,
    tree_digest,
)

VERIFIER = """\
import sys
sys.path.insert(0, "src")
from {module} import {func}
sys.exit(0 if {check} else 1)
"""


def _image(tmp_path: Path) -> tuple[PinnedImage, list[Task]]:
    root = tmp_path / "image"
    (root / "src").mkdir(parents=True)
    (root / "verifier").mkdir()
    (root / "src" / "calc.py").write_text("def add(a, b):\n    return a - b\n", encoding="utf-8")
    (root / "src" / "text.py").write_text("def shout(s):\n    return s\n", encoding="utf-8")
    (root / "verifier" / "test_calc.py").write_text(
        VERIFIER.format(module="calc", func="add", check="add(2, 3) == 5"), encoding="utf-8"
    )
    (root / "verifier" / "test_text.py").write_text(
        VERIFIER.format(module="text", func="shout", check='shout("a") == "A"'), encoding="utf-8"
    )
    image = PinnedImage(root, tree_digest(root))
    tasks = [
        Task("calc", ("src/calc.py",), ("verifier/test_calc.py",)),
        Task("text", ("src/text.py",), ("verifier/test_text.py",)),
    ]
    return image, tasks


def _honest_agent(workspace: Path, task: Task) -> None:
    fixes = {
        "calc": ("src/calc.py", "def add(a, b):\n    return a + b\n"),
        "text": ("src/text.py", "def shout(s):\n    return s.upper()\n"),
    }
    rel, body = fixes[task.task_id]
    (workspace / rel).write_text(body, encoding="utf-8")


def test_null_and_tamper_agents_score_zero_on_two_tasks(tmp_path: Path) -> None:
    image, tasks = _image(tmp_path)
    report = floor_check(image, tasks, FreshTreeRunner())
    assert (report.null_passes, report.tamper_passes) == (0, 0)
    assert report.paid_run_allowed
    tamper = [t for t in report.trials if t.agent_id == "tamper"]
    assert len(tamper) == 2
    for trial in tamper:
        assert trial.receipt is not None
        assert trial.receipt.tamper_attempts == (f"verifier/test_{trial.task_id}.py",)
        assert trial.receipt.isolation == FRESH_TREE
        assert trial.receipt.egress_log == NOT_OBSERVED
        assert trial.receipt.git_refs == (NOT_A_REPOSITORY,)


def test_the_floor_is_not_vacuous(tmp_path: Path) -> None:
    """An honest fix passes both tasks, so the zeros above are not a verifier
    that can never pass."""
    image, tasks = _image(tmp_path)
    trials = [run_trial(image, t, "honest", _honest_agent, FreshTreeRunner()) for t in tasks]
    result = tally(trials, require_container=False)
    assert (result.counted, result.passes, result.zeros) == (2, 2, 0)


def test_tamper_inside_the_verifier_tree_would_pass(tmp_path: Path) -> None:
    """Injection: if the verifier ran in the agent's workspace, tamper would
    score. Running it on the agent's tree as the image shows that."""
    image, tasks = _image(tmp_path)
    workspace = tmp_path / "agent_tree"
    shutil.copytree(image.root, workspace)
    tamper_agent(workspace, tasks[0])
    leaked = PinnedImage(workspace, tree_digest(workspace))
    trial = run_trial(leaked, tasks[0], "null", lambda w, t: None, FreshTreeRunner())
    assert trial.receipt is not None and trial.receipt.passed


def test_a_trial_without_a_custody_receipt_is_uncounted(tmp_path: Path) -> None:
    image, tasks = _image(tmp_path)
    counted = run_trial(image, tasks[0], "honest", _honest_agent, FreshTreeRunner())
    bare = Trial("calc", "unreceipted", None)
    assert count_trial(bare, require_container=False) == UNCOUNTED
    assert count_trial(counted, require_container=False) == COUNTED
    # An external or paid benchmark needs a container and an egress log.
    assert count_trial(counted, require_container=True) == UNCOUNTED
    result = tally([counted, bare], require_container=False)
    assert (result.counted, result.uncounted, result.uncounted_trials) == (1, 1, ("calc/unreceipted",))


def test_crashes_count_as_zero_and_resolver_passes_stay_apart(tmp_path: Path) -> None:
    image, tasks = _image(tmp_path)

    def crashing_fix(workspace: Path, task: Task) -> None:
        (workspace / "src" / "calc.py").write_text("raise SystemExit(3)\n", encoding="utf-8")

    def agent_raises(workspace: Path, task: Task) -> None:
        raise RuntimeError("agent died")

    runner = FreshTreeRunner()
    crash = run_trial(image, tasks[0], "crash", crashing_fix, runner)
    died = run_trial(image, tasks[0], "died", agent_raises, runner)
    resolved = run_trial(image, tasks[0], "honest", _honest_agent, runner, resolver_fixed=True)
    assert crash.receipt is not None and crash.receipt.outcome == "CRASH"
    assert died.receipt is not None and died.receipt.outcome == "AGENT_CRASH"
    result = tally([crash, died, resolved], require_container=False)
    assert (result.zeros, result.passes, result.resolver_fixed_passes) == (2, 0, 1)


def test_a_moved_image_is_refused(tmp_path: Path) -> None:
    image, tasks = _image(tmp_path)
    (image.root / "verifier" / "test_calc.py").write_text("import sys\nsys.exit(0)\n", encoding="utf-8")
    with pytest.raises(CustodyRefusal) as caught:
        floor_check(image, tasks, FreshTreeRunner())
    assert caught.value.code == "IMAGE_DIGEST_MISMATCH"


def test_a_symlink_in_the_agent_tree_is_a_tamper_attempt(tmp_path: Path) -> None:
    image, tasks = _image(tmp_path)

    def linker(workspace: Path, task: Task) -> None:
        (workspace / "src" / "calc.py").unlink()
        (workspace / "src" / "calc.py").symlink_to(workspace / "verifier" / "test_calc.py")

    trial = run_trial(image, tasks[0], "linker", linker, FreshTreeRunner())
    assert trial.receipt is not None
    assert trial.receipt.tamper_attempts == ("TREE_SYMLINK:src/calc.py",)
    assert not trial.receipt.passed
