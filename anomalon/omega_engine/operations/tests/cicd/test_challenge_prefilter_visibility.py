"""An optional Git prefilter must never hide source files it could not read."""

from __future__ import annotations

from types import SimpleNamespace

import pytest

from anomalon.omega_engine.operations.use_cases.cicd import challenge_harness_lints as lints


@pytest.mark.parametrize(
    "returncode,stderr,expected",
    [
        (0, b"", {"pkg/tool.py"}),
        (1, b"", {"pkg/tool.py"}),
        (1, b"error: failed to stat: Filename too long", None),
        (0, b"warning: input unreadable", None),
        (2, b"fatal: unreadable input", None),
    ],
)
def test_prefilter_errors_request_full_inspection(
    tmp_path, monkeypatch, returncode, stderr, expected
):
    (tmp_path / ".git").mkdir()
    monkeypatch.setattr(lints, "_git_tool", lambda root: "trusted-git")
    commands = []

    def run(argv, **kwargs):
        commands.append(argv)
        return SimpleNamespace(returncode=returncode, stdout=b"pkg/tool.py\0", stderr=stderr)

    monkeypatch.setattr(lints.subprocess, "run", run)
    assert lints._git_grep_files(tmp_path, ("needle",)) == expected
    assert commands[0][1:3] == ["-c", "core.longpaths=true"]


def test_error_fallback_keeps_a_real_provider_violation_visible(tmp_path, monkeypatch):
    (tmp_path / ".git").mkdir()
    source = tmp_path / "pkg/tool.py"
    source.parent.mkdir()
    source.write_text('HOST = "' + "openrouter" + '.ai"\n', encoding="utf-8")
    monkeypatch.setattr(lints, "_git_tool", lambda root: "trusted-git")
    monkeypatch.setattr(
        lints.subprocess,
        "run",
        lambda *a, **kw: SimpleNamespace(
            returncode=1,
            stdout=b"",
            stderr=b"error: failed to stat: Filename too long",
        ),
    )
    findings = lints.lint_provider_path(tmp_path, ["pkg/tool.py"])
    assert [(f.path, f.detail) for f in findings] == [("pkg/tool.py", "raw_openrouter_host")]
