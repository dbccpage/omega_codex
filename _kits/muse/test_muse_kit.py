"""python3 -m pytest _kits/muse -q"""

import hashlib
import json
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


TASK = {"id": "T1", "goal": "g", "allow": ["A.lean"], "check": "test -f A.lean"}


def test_clean_edit_passes(repo):
    (repo / "A.lean").write_text("theorem a : True := trivial -- no sorry here\n")
    assert gate.judge(TASK, repo) == []


def test_sorry_in_comment_or_string_is_not_flagged(repo):
    (repo / "A.lean").write_text('theorem a : True := trivial\n-- sorry, not code\ndef s := "axiom"\n')
    assert gate.judge(TASK, repo) == []


@pytest.mark.parametrize("name,text", [("A.lean", "theorem a : True := by sorry\n"), ("B.txt", "x\n")])
def test_bad_edit_fails(repo, name, text):
    (repo / name).write_text(text)
    assert gate.judge(TASK, repo)


def test_statement_change_needs_the_flag(repo):
    (repo / "A.lean").write_text("theorem a : False := trivial\n")
    assert any("declaration header" in p for p in gate.judge(TASK, repo))
    assert gate.judge({**TASK, "allow_statement_change": True}, repo) == []


def test_delete_protected_and_failed_check_fail(repo):
    assert gate.judge(TASK, repo) == ["no files changed"]
    (repo / "AGENTS.md").write_text("x")
    assert any("protected" in p for p in gate.judge({**TASK, "allow": ["AGENTS.md"]}, repo))
    (repo / "AGENTS.md").unlink()
    (repo / "A.lean").unlink()
    assert any("deleted" in p for p in gate.judge(TASK, repo))
    (repo / "A.lean").write_text("theorem a : True := trivial\ndef b := 1\n")
    assert "check failed" in gate.judge({**TASK, "check": "exit 3"}, repo)[0]


def test_validation_rejects_vacuous_and_protected_specs():
    assert gate.validate_task({**TASK, "check": "true"})
    assert gate.validate_task({**TASK, "allow": ["dag/v2/nodes"]})
    assert gate.validate_task({**TASK, "allow": ["../outside"]})
    assert gate.validate_tasks([TASK, TASK])


def _ask_factory(repo, bodies):
    seen = []

    def ask(prompt, flags, timeout):
        seen.append(prompt)
        (repo / "A.lean").write_text(bodies[len(seen) - 1])
        return 0, "done"

    return seen, ask


def test_run_retries_once_then_commits(repo):
    seen, ask = _ask_factory(repo, ["theorem a : True := trivial\ndef b := sorry\n", "theorem a : True := trivial\ndef b := 1\n"])
    run.run([TASK], [], ask=ask, root=repo)
    assert len(seen) == 2 and "final attempt" in seen[1]
    assert gate.changes(repo) == []


def test_run_stops_after_two_failures(repo):
    with pytest.raises(SystemExit):
        run.run([TASK], [], ask=lambda p, f, t: ((repo / "X").write_text("x"), (0, ""))[1], root=repo)
    assert (repo / "X").exists()


def test_run_blocked_is_not_retried(repo):
    calls = []

    def ask(prompt, flags, timeout):
        calls.append(prompt)
        return 0, "I cannot tell what X means.\nMUSE-KIT-BLOCKED: X is undefined"

    with pytest.raises(SystemExit, match="blocked"):
        run.run([TASK], [], ask=ask, root=repo)
    assert len(calls) == 1


def test_run_executor_failure_is_reported(repo):
    def ask(prompt, flags, timeout):
        (repo / "A.lean").write_text("theorem a : True := trivial\ndef b := 1\n")
        return 3, "boom"

    with pytest.raises(SystemExit):
        run.run([TASK], [], ask=ask, root=repo)
    assert gate.changes(repo)  # nothing committed on an executor crash


def test_guard():
    assert guard.reason({"tool_input": {"command": "git -C . worktree add ../x"}})
    assert guard.reason({"tool_input": {"cmd": "rm -rf fm"}})
    assert guard.reason({"tool_input": {"command": "rm -r -f fm"}})
    assert guard.reason({"tool_input": {"command": "git commit -m x"}})
    assert guard.reason({"tool_input": {"command": "gh pr merge 12"}})
    assert guard.reason({"tool_input": {"command": "find . -delete"}})
    assert guard.reason({"tool_input": {"command": "lake build MUB && git status"}}) is None


def test_packet_on_a_fixture_node(repo):
    node = {"id": "DER-99", "bucket": "DERIVED", "status_detail": "x", "gate_status": "open",
            "title": "fixture", "holds_on": [], "statement": "s", "incoming_edge_ids": ["bad-edge"],
            "artifacts": [{"kind": "lean", "file": "A.lean"}]}
    shard = hashlib.sha256(b"DER-99").hexdigest()[:2]
    folder = repo / "dag/v2/nodes" / shard
    folder.mkdir(parents=True)
    (folder / "der-99.json").write_text(json.dumps(node))
    subprocess.run(["git", "add", "."], cwd=repo, check=True)
    text = packet.build(["DER-99"], root=repo)
    assert "DER-99" in text and "unreadable edge" in text and "A.lean (present)" in text


def test_slim_prompt_carries_memory():
    task = {"id": "T1", "goal": "g", "allow": ["A.lean"], "check": "exit 0"}
    assert "Omega Codex invariants" in run.prompt_for(task, slim=True)
    assert "Omega Codex invariants" not in run.prompt_for(task)


def test_skill_targets_skip_kept_and_bundled():
    listed = [{"id": i, "scope": s, "activation": "on"} for i, s in (("a", "project"), ("b", "project"), ("c", "bundled"))]
    assert skills.targets(listed, "off", {"b"}) == ["a"]
