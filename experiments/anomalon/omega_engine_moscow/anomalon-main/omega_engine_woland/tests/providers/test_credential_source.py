"""Canonical credential source: order, worktree discovery, hermeticity and refusals. No network."""

from __future__ import annotations

import os
import sys
from pathlib import Path

import pytest

from omega_engine_operations.domain.rop.result import Err, Ok
from omega_engine_woland.domain.providers.types import Provider, ProviderConfigError
from omega_engine_woland.infrastructure.providers import credential_source as cs
from omega_engine_woland.infrastructure.providers.openai_compat import resolve_openai_compat_api_key

NAME = "OPENROUTER_API_KEY"


def make_main(tmp_path: Path) -> Path:
    main = tmp_path / "main"
    (main / ".git").mkdir(parents=True)
    return main


def make_worktree(main: Path, tmp_path: Path, name: str = "w", relative: bool = False) -> Path:
    admin = main / ".git" / "worktrees" / name
    admin.mkdir(parents=True)
    (admin / "commondir").write_text("../..\n", encoding="utf-8")
    wt = tmp_path / "wt"
    wt.mkdir()
    pointer = os.path.relpath(admin, wt) if relative else str(admin)
    (wt / ".git").write_text(f"gitdir: {pointer}\n", encoding="utf-8")
    return wt


@pytest.fixture
def discovery(monkeypatch):
    monkeypatch.setenv(cs.DISCOVERY_ENV, "on")
    monkeypatch.delenv(NAME, raising=False)


def test_worktree_finds_the_main_checkout_env_file(tmp_path, discovery):
    main = make_main(tmp_path)
    (main / ".env").write_text("OPENROUTER_API_KEY=sk-main\n", encoding="utf-8")
    wt = make_worktree(main, tmp_path)
    nested = wt / "pkg" / "deep"
    nested.mkdir(parents=True)
    got = cs.resolve_credential([NAME], start=nested)
    assert isinstance(got, Ok)
    assert (got.value.value, got.value.source) == ("sk-main", "env_file:main_checkout")


def test_relative_gitdir_pointer_is_followed(tmp_path, discovery):
    main = make_main(tmp_path)
    (main / ".env").write_text("OPENROUTER_API_KEY=sk-main\n", encoding="utf-8")
    wt = make_worktree(main, tmp_path, relative=True)
    assert cs.resolve_credential([NAME], start=wt).value.value == "sk-main"


def test_this_checkout_env_wins_over_the_main_checkout(tmp_path, discovery):
    main = make_main(tmp_path)
    (main / ".env").write_text("OPENROUTER_API_KEY=sk-main\n", encoding="utf-8")
    wt = make_worktree(main, tmp_path)
    (wt / ".env").write_text("OPENROUTER_API_KEY=sk-wt\n", encoding="utf-8")
    got = cs.resolve_credential([NAME], start=wt).value
    assert (got.value, got.source) == ("sk-wt", "env_file:checkout")


def test_order_is_explicit_file_then_environment_then_discovered_files(
    tmp_path, discovery, monkeypatch
):
    main = make_main(tmp_path)
    (main / ".env").write_text("OPENROUTER_API_KEY=sk-found\n", encoding="utf-8")
    explicit = tmp_path / "explicit.env"
    explicit.write_text("OPENROUTER_API_KEY=sk-explicit\n", encoding="utf-8")
    assert cs.resolve_credential([NAME], start=main).value.source == "env_file:checkout"
    monkeypatch.setenv(NAME, " sk-env ")
    got = cs.resolve_credential([NAME], start=main).value
    assert (got.value, got.source) == ("sk-env", "environment")
    got = cs.resolve_credential([NAME], explicit_file=explicit, start=main).value
    assert (got.value, got.source) == ("sk-explicit", "env_file:explicit")


def test_only_the_two_known_files_are_read_never_a_parent_directory(tmp_path, discovery):
    (tmp_path / ".env").write_text("OPENROUTER_API_KEY=sk-parent\n", encoding="utf-8")
    main = make_main(tmp_path)
    inner = main / "a" / "b"
    inner.mkdir(parents=True)
    (main / "a" / ".env").write_text("OPENROUTER_API_KEY=sk-subdir\n", encoding="utf-8")
    got = cs.resolve_credential([NAME], start=inner)
    assert isinstance(got, Err) and got.error.code == "CREDENTIAL_MISSING"


def test_no_git_marker_means_no_candidates(tmp_path, discovery):
    assert cs.env_file_candidates(tmp_path) == []


def test_a_submodule_style_gitdir_is_not_treated_as_a_worktree(tmp_path):
    sub = tmp_path / "sub"
    sub.mkdir()
    admin = tmp_path / "super" / ".git" / "modules" / "sub"
    admin.mkdir(parents=True)
    (sub / ".git").write_text(f"gitdir: {admin}\n", encoding="utf-8")
    assert cs.main_checkout_root(sub, sub / ".git") is None
    assert [label for label, _ in cs.env_file_candidates(sub)] == ["env_file:checkout"]


def test_a_main_checkout_is_its_own_main(tmp_path):
    main = make_main(tmp_path)
    assert cs.main_checkout_root(main, main / ".git") == main
    assert [label for label, _ in cs.env_file_candidates(main)] == ["env_file:checkout"]


def test_discovery_is_off_by_switch_and_for_an_injected_environment(tmp_path, monkeypatch):
    main = make_main(tmp_path)
    (main / ".env").write_text("OPENROUTER_API_KEY=sk-main\n", encoding="utf-8")
    monkeypatch.delenv(NAME, raising=False)
    monkeypatch.setenv(cs.DISCOVERY_ENV, "off")
    assert isinstance(cs.resolve_credential([NAME], start=main), Err)
    monkeypatch.setenv(cs.DISCOVERY_ENV, "on")
    assert isinstance(cs.resolve_credential([NAME], start=main), Ok)
    assert isinstance(cs.resolve_credential([NAME], environ={}, start=main), Err)


def test_the_value_never_reaches_os_environ_a_repr_or_a_refusal(tmp_path, discovery):
    main = make_main(tmp_path)
    (main / ".env").write_text("OPENROUTER_API_KEY=sk-secret-value\n", encoding="utf-8")
    got = cs.resolve_credential([NAME], start=main).value
    assert "sk-secret-value" not in repr(got) and NAME not in os.environ
    empty = tmp_path / "empty"
    (empty / ".git").mkdir(parents=True)
    err = cs.resolve_credential([NAME], start=empty)
    assert isinstance(err, Err)
    assert "sk-secret-value" not in err.error.message and str(tmp_path) not in err.error.message
    assert "main-checkout .env" in err.error.message


def test_an_unreadable_file_is_a_typed_refusal_not_a_silent_skip(tmp_path, discovery):
    main = make_main(tmp_path)
    (main / ".env").write_bytes(b"\xff\xfe\x00bad")
    err = cs.resolve_credential([NAME], start=main)
    assert isinstance(err, Err) and err.error.code == "ENV_FILE_UNREADABLE"
    assert str(tmp_path) not in err.error.message and ".env" in err.error.message


def test_a_worktree_of_a_bare_repository_has_no_main_checkout(tmp_path):
    bare = tmp_path / "repo.git"
    admin = bare / "worktrees" / "w"
    admin.mkdir(parents=True)
    (admin / "commondir").write_text("../..\n", encoding="utf-8")
    wt = tmp_path / "wt"
    wt.mkdir()
    (wt / ".git").write_text(f"gitdir: {admin}\n", encoding="utf-8")
    assert cs.main_checkout_root(wt, wt / ".git") is None
    (tmp_path / ".env").write_text("OPENROUTER_API_KEY=sk-parent\n", encoding="utf-8")
    assert [label for label, _ in cs.env_file_candidates(wt)] == ["env_file:checkout"]


def test_within_one_file_the_first_name_wins(tmp_path, discovery, monkeypatch):
    main = make_main(tmp_path)
    (main / ".env").write_text("GROK_API_KEY=second\nXAI_API_KEY=first\n", encoding="utf-8")
    monkeypatch.delenv("XAI_API_KEY", raising=False)
    monkeypatch.delenv("GROK_API_KEY", raising=False)
    got = cs.resolve_credential(["XAI_API_KEY", "GROK_API_KEY"], start=main).value
    assert (got.name, got.value) == ("XAI_API_KEY", "first")


@pytest.mark.parametrize(
    "body, expected",
    [
        (b"\xef\xbb\xbfOPENROUTER_API_KEY='sk-bom'\n", "sk-bom"),
        (b"# c\nexport OPENROUTER_API_KEY = \"sk-q\"\n", "sk-q"),
        (b"OPENROUTER_API_KEY=' '\n", None),
        (b"OTHER=x\n", None),
    ],
)
def test_file_syntax(tmp_path, discovery, body, expected):
    main = make_main(tmp_path)
    (main / ".env").write_bytes(body)
    got = cs.resolve_credential([NAME], start=main)
    assert (got.value.value if isinstance(got, Ok) else None) == expected


def test_the_first_of_several_names_wins_in_order(tmp_path, discovery, monkeypatch):
    monkeypatch.delenv("XAI_API_KEY", raising=False)
    monkeypatch.setenv("GROK_API_KEY", "g")
    got = cs.resolve_credential(["XAI_API_KEY", "GROK_API_KEY"], start=tmp_path).value
    assert (got.name, got.value) == ("GROK_API_KEY", "g")
    monkeypatch.setenv("XAI_API_KEY", "x")
    assert cs.resolve_credential(["XAI_API_KEY", "GROK_API_KEY"], start=tmp_path).value.value == "x"
    assert isinstance(cs.resolve_credential([], start=tmp_path), Err)


def test_the_provider_key_resolver_uses_the_canonical_source(tmp_path, discovery, monkeypatch):
    main = make_main(tmp_path)
    (main / ".env").write_text("OPENROUTER_API_KEY=sk-from-main\n", encoding="utf-8")
    wt = make_worktree(main, tmp_path)
    monkeypatch.chdir(wt)
    assert resolve_openai_compat_api_key(Provider.OPENROUTER) == "sk-from-main"
    monkeypatch.setenv(cs.DISCOVERY_ENV, "off")
    with pytest.raises(ProviderConfigError, match="OPENROUTER_API_KEY required for live OpenRouter") as exc:
        resolve_openai_compat_api_key(Provider.OPENROUTER)
    assert "sk-from-main" not in str(exc.value)
    assert NAME not in os.environ


# ---- review repairs: inline comments, unreadable files, defaults, stored key ----------------

@pytest.mark.parametrize(
    "body, expected",
    [
        (b"OPENROUTER_API_KEY=sk-abc # personal key\n", "ENV_VALUE_INLINE_COMMENT"),
        (b"export OPENROUTER_API_KEY=sk-abc #x\n", "ENV_VALUE_INLINE_COMMENT"),
        (b"OPENROUTER_API_KEY='sk-abc # inside quotes'\n", "sk-abc # inside quotes"),
        (b"# OPENROUTER_API_KEY=sk-abc # whole-line comment\nOPENROUTER_API_KEY=sk-ok\n", "sk-ok"),
        (b"OTHER=1 # comment elsewhere\nOPENROUTER_API_KEY=sk-ok\n", "sk-ok"),
        (b"OPENROUTER_API_KEY=sk-a#b\n", "sk-a#b"),
    ],
)
def test_an_unquoted_inline_comment_is_refused_not_guessed(tmp_path, discovery, body, expected):
    main = make_main(tmp_path)
    (main / ".env").write_bytes(body)
    got = cs.resolve_credential([NAME], start=main)
    if expected == "ENV_VALUE_INLINE_COMMENT":
        assert isinstance(got, Err) and got.error.code == expected
        assert "sk-abc" not in got.error.message
    else:
        assert got.value.value == expected


def test_an_unreadable_checkout_env_does_not_hide_a_good_main_checkout_env(tmp_path, discovery):
    main = make_main(tmp_path)
    (main / ".env").write_text("OPENROUTER_API_KEY=sk-main\n", encoding="utf-8")
    wt = make_worktree(main, tmp_path)
    (wt / ".env").write_bytes(b"\xff\xfe\x00bad")
    got = cs.resolve_credential([NAME], start=wt)
    assert isinstance(got, Ok) and got.value.source == "env_file:main_checkout"


def test_when_every_file_is_unreadable_the_first_refusal_is_returned(tmp_path, discovery):
    main = make_main(tmp_path)
    (main / ".env").write_bytes(b"\xff\xfe\x00bad")
    wt = make_worktree(main, tmp_path)
    (wt / ".env").write_bytes(b"\xff\xfe\x00bad")
    got = cs.resolve_credential([NAME], start=wt)
    assert isinstance(got, Err) and got.error.code == "ENV_FILE_UNREADABLE"


def test_an_explicit_path_that_is_not_a_file_is_ignored_and_an_unreadable_one_is_not(tmp_path):
    bad = tmp_path / "bad.env"
    bad.write_bytes(b"\xff\xfe\x00bad")
    env = {NAME: "sk-env"}
    typo = cs.resolve_credential([NAME], explicit_file=tmp_path / "typo.env", environ=env)
    assert typo.value.value == "sk-env"
    got = cs.resolve_credential([NAME], explicit_file=bad, environ=env)
    assert isinstance(got, Err) and got.error.code == "ENV_FILE_UNREADABLE"


def test_discovery_defaults_off_while_pytest_is_loaded_and_the_variable_decides_otherwise(
    monkeypatch,
):
    monkeypatch.delenv(cs.DISCOVERY_ENV, raising=False)
    assert "pytest" in sys.modules and cs.discovery_enabled(None) is False
    monkeypatch.setenv(cs.DISCOVERY_ENV, "on")
    assert cs.discovery_enabled(None) is True
    monkeypatch.setenv(cs.DISCOVERY_ENV, "off")
    assert cs.discovery_enabled(None) is False
    monkeypatch.delenv(cs.DISCOVERY_ENV, raising=False)
    pytest_mod = sys.modules.pop("pytest", None)
    try:
        assert cs.discovery_enabled(None) is True
    finally:
        if pytest_mod is not None:
            sys.modules["pytest"] = pytest_mod


def test_the_generation_cost_lookup_uses_the_key_the_backend_was_built_with(monkeypatch):
    import json as _json

    from omega_engine_woland.infrastructure.providers import http
    from omega_engine_woland.infrastructure.providers.adapters import model_backends as mb

    seen = {}

    def fake_exchange(method, url, headers, body, timeout, limit):
        seen["auth"] = headers.get("Authorization")
        return 200, _json.dumps({"data": {"id": "gen-1", "total_cost": 0.0025}}).encode()[:limit + 1]

    def must_not_run(*args, **kwargs):
        raise AssertionError("credential_source was consulted")

    monkeypatch.setattr(http, "exchange", fake_exchange)
    monkeypatch.setattr(mb, "resolve_credential", must_not_run)
    backend = object.__new__(mb.OpenRouterBackend)
    backend._api_key = "sk-explicit"
    assert backend.fetch_generation_cost("gen-1") == 0.0025
    assert seen["auth"] == "Bearer sk-explicit"
