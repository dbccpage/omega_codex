"""python -m pytest _kits/muse -q"""

import subprocess

import pytest

import gate
import guard
import packet
import run
import skills


@pytest.fixture
def repo(tmp_path):
    for args in (["init", "-q"], ["config", "user.email", "t@t"], ["config", "user.name", "t"], ["config", "commit.gpgsign", "false"]):
        subprocess.run(["git", *args], cwd=tmp_path, check=True)
    (tmp_path / "A.lean").write_text("theorem a : True := trivial\n")
    subprocess.run(["git", "add", "."], cwd=tmp_path, check=True)
    subprocess.run(["git", "commit", "-qm", "base"], cwd=tmp_path, check=True)
    return tmp_path


TASK = {"id": "T1", "goal": "g", "allow": ["A.lean"], "check": "exit 0"}


def test_clean_edit_passes(repo):
    (repo / "A.lean").write_text("theorem a : True := trivial -- no sorry here\n")
    assert gate.judge(TASK, repo) == []


@pytest.mark.parametrize("name,text", [("A.lean", "theorem a : True := by sorry\n"), ("B.txt", "x\n")])
def test_bad_edit_fails(repo, name, text):
    (repo / name).write_text(text)
    assert gate.judge(TASK, repo)


def test_delete_protected_and_failed_check_fail(repo):
    assert gate.judge(TASK, repo) == ["no files changed"]
    (repo / "AGENTS.md").write_text("x")
    assert any("protected" in p for p in gate.judge({**TASK, "allow": ["AGENTS.md"]}, repo))
    (repo / "AGENTS.md").unlink()
    (repo / "A.lean").unlink()
    assert any("deleted" in p for p in gate.judge(TASK, repo))
    (repo / "A.lean").write_text("def b := 1\n")
    assert "check failed" in gate.judge({**TASK, "check": "exit 3"}, repo)[0]


def test_run_retries_once_then_commits(repo):
    seen = []

    def ask(prompt, flags):
        seen.append(prompt)
        (repo / "A.lean").write_text("def b := sorry\n" if len(seen) == 1 else "def b := 1\n")

    run.run([TASK], [], ask=ask, root=repo)
    assert len(seen) == 2 and "failed these checks" in seen[1]
    assert gate.changes(repo) == []


def test_run_stops_after_two_failures(repo):
    with pytest.raises(SystemExit):
        run.run([TASK], [], ask=lambda p, f: (repo / "X").write_text("x"), root=repo)
    assert (repo / "X").exists()


def test_guard():
    assert guard.reason({"tool_input": {"command": "git -C . worktree add ../x"}})
    assert guard.reason({"tool_input": {"cmd": "rm -rf fm"}})
    assert guard.reason({"tool_input": {"command": "lake build MUB && git status"}}) is None


def test_packet_on_a_real_node():
    text = packet.build(["DER-36"])
    assert "DER-36" in text and "Depends on:" in text and len(text) < packet.BUDGET + 100


def test_slim_prompt_carries_memory():
    assert "Omega Codex invariants" in run.prompt_for(TASK, slim=True)
    assert "Omega Codex invariants" not in run.prompt_for(TASK)


def test_skill_targets_skip_kept_and_bundled():
    listed = [{"id": i, "scope": s, "activation": "on"} for i, s in (("a", "project"), ("b", "project"), ("c", "bundled"))]
    assert skills.targets(listed, "off", {"b"}) == ["a"]
