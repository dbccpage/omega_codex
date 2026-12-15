"""Fresh-task CLI controls; signing and live dispatch are test doubles, never providers.

These controls are authored after the parent observed a clean native live bout.
AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
import subprocess
from dataclasses import asdict
from pathlib import Path
from types import SimpleNamespace

import pytest

from omega_engine_woland.domain.instruction_ingress import instruction_request_digest
from omega_engine_woland.domain.models import WolandBoutRequestV1
from omega_engine_woland.entrypoints import cli
from omega_engine_woland.infrastructure import live_configuration as live


@pytest.fixture
def operator(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> SimpleNamespace:
    root = next(
        parent
        for parent in Path(__file__).resolve().parents
        if (
            parent
            / "omega_engine_operads/catalog/contracts/v1/woland_claim_audit.json"
        ).is_file()
    )
    parent = tmp_path / "operator"
    old = parent / "deployment-old"
    old.mkdir(parents=True)
    host = parent / "host.exe"
    host.write_bytes(b"test binary, not an executable")
    key = parent / "test-key"
    key.write_bytes(b"test placeholder, not a credential")
    trust = parent / "allowed_signers"
    trust.write_bytes(b"test public trust placeholder")
    request = WolandBoutRequestV1(
        "Old objective",
        "old_task",
        fixture_mode=False,
        max_rounds=1,
        compute_budget=50,
        carrier_context={"live_execution": {"old": "binding"}, "intergates": {"preserve": []}},
        ablation_flags={"test_flag": False},
        request_external_admission=True,
    )
    config = {
        "schema_version": live.SCHEMA_VERSION,
        "repo_root": str(root),
        "request": asdict(request),
        "native_host": {"path": str(host), "sha256": hashlib.sha256(host.read_bytes()).hexdigest()},
        "instructions": {
            "manifest_path": str(old / "do-not-read-manifest.json"),
            "signature_path": str(old / "do-not-read-signature.sig"),
            "allowed_signers_path": str(trust),
            "ssh_keygen": "test-ssh-keygen",
        },
        "execution": {
            "provider": "openrouter",
            "model": None,
            "routing_config": str(root / "omega_engine_woland/config/seat_routing_v1.yaml"),
            "env_file": str(parent / "never-read.env"),
            "output_dir": str(root / "_ic/woland"),
            "max_cost_microusd": 500000,
            "max_output_tokens": 4096,
            "selected_characters": ["begemot", "koroviev", "margarita", "polina"],
            "retinue_mode": "core",
            "case_json": None,
        },
    }
    template = old / "live_config.json"
    template.write_bytes(live.canonical(config))
    calls = []
    original_run = subprocess.run

    def sign(argv, *args, **kwargs):
        if argv[0] != "test-ssh-keygen":
            return original_run(argv, *args, **kwargs)
        check = kwargs.get("check")
        capture_output = kwargs.get("capture_output")
        timeout = kwargs.get("timeout")
        assert argv[:5] == ["test-ssh-keygen", "-Y", "sign", "-f", str(key)]
        assert argv[5:7] == ["-n", live.SIGNATURE_NAMESPACE]
        assert check is True and capture_output is True and timeout == 30
        manifest = Path(argv[-1])
        assert manifest.parent != old
        assert manifest.is_file()
        calls.append(tuple(argv))
        Path(str(manifest) + ".sig").write_bytes(b"test signature, not a real signature")
        return subprocess.CompletedProcess(argv, 0, b"", b"")

    def never_execute(_parsed):
        pytest.fail("test attempted actual native or provider execution")

    protected = {
        key,
        parent / "never-read.env",
        old / "do-not-read-manifest.json",
        old / "do-not-read-signature.sig",
    }
    read_bytes = Path.read_bytes
    read_text = Path.read_text

    def guarded_bytes(path, *args, **kwargs):
        assert path not in protected, "preparation consumed a key, environment or prior admission"
        return read_bytes(path, *args, **kwargs)

    def guarded_text(path, *args, **kwargs):
        assert path not in protected, "preparation consumed a key, environment or prior admission"
        return read_text(path, *args, **kwargs)

    monkeypatch.setattr(Path, "read_bytes", guarded_bytes)
    monkeypatch.setattr(Path, "read_text", guarded_text)
    monkeypatch.setattr(live.subprocess, "run", sign)
    monkeypatch.setattr(live, "execute_cli_configuration", never_execute)
    return SimpleNamespace(
        root=root,
        parent=parent,
        old=old,
        host=host,
        original_run=original_run,
        key=key,
        trust=trust,
        config=config,
        template=template,
        calls=calls,
    )


def _arguments(operator: SimpleNamespace, *extra: str) -> list[str]:
    return [
        "run-live",
        "--template",
        str(operator.template),
        "--objective",
        "Check the fresh finite task",
        "--task-key",
        "fresh_task",
        "--max-cost-microusd",
        "500000",
        "--native-host-sha256",
        operator.config["native_host"]["sha256"],
        "--signing-key",
        str(operator.key),
        "--reviewer",
        "test-operator",
        *extra,
    ]


def _fresh_config(operator: SimpleNamespace) -> Path:
    paths = list(operator.parent.glob("deployment-fresh_task-*/live_config.json"))
    assert len(paths) == 1
    return paths[0]


def test_prepare_only_signs_new_task_and_preserves_explicit_flags(
    operator: SimpleNamespace,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    monkeypatch.setattr(
        cli, "_run_live_bout", lambda _parsed: pytest.fail("prepare-only dispatched")
    )
    assert cli.main(_arguments(operator, "--prepare-only")) == 0
    path = _fresh_config(operator)
    config = live.load_live_configuration(path)
    request = live.request_from_configuration(config)
    assert request.objective == "Check the fresh finite task" and request.task_key == "fresh_task"
    assert request.fixture_mode is False
    assert request.request_external_admission is True
    assert request.ablation_flags == {"test_flag": False}
    assert request.max_rounds == 1 and request.compute_budget == 50
    assert request.carrier_context["intergates"] == {"preserve": []}
    assert request.carrier_context["live_execution"] == live.execution_binding(config)
    assert "old" not in request.carrier_context["live_execution"]
    assert (
        config["execution"]["selected_characters"]
        == operator.config["execution"]["selected_characters"]
    )
    assert config["execution"]["env_file"] == operator.config["execution"]["env_file"]
    assert len(operator.calls) == 1
    manifest_path = Path(config["instructions"]["manifest_path"])
    manifest = json.loads(manifest_path.read_bytes())
    assert manifest["request_digest"] == instruction_request_digest(request)
    assert config["instructions"]["signature_path"] == str(manifest_path) + ".sig"
    assert manifest_path.parent == path.parent
    assert manifest_path.parent != operator.old
    assert not (operator.parent / "never-read.env").exists()
    output = capsys.readouterr().out
    assert str(path) in output and "run-bout --live" in output and "--no-digest" in output


def test_run_live_delegates_signed_configuration_to_existing_live_cli(
    operator: SimpleNamespace,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    dispatched = []

    def run(parsed):
        dispatched.append(parsed)
        config = live.load_live_configuration(parsed.live_config)
        assert Path(config["instructions"]["signature_path"]).is_file()
        return 2  # Preserve the actual live path's refusal exit status.

    monkeypatch.setattr(cli, "_run_live_bout", run)
    assert cli.main(_arguments(operator)) == 2
    assert len(dispatched) == 1 and len(operator.calls) == 1
    parsed = dispatched[0]
    assert parsed.command == "run-bout" and parsed.live is True and parsed.fixture is False
    assert parsed.digest is False and parsed.live_config == _fresh_config(operator)
    assert parsed.provided_options == frozenset({"--live", "--live-config", "--no-digest"})


def test_fresh_cap_tokens_rounds_and_compute_are_signed(
    operator: SimpleNamespace,
) -> None:
    assert (
        cli.main(
            _arguments(
                operator,
                "--prepare-only",
                "--max-cost-microusd",
                "600000",
                "--max-output-tokens",
                "8192",
                "--max-rounds",
                "2",
                "--compute-budget",
                "40",
            )
        )
        == 0
    )
    config = live.load_live_configuration(_fresh_config(operator))
    request = live.request_from_configuration(config)
    assert request.max_rounds == 2 and request.compute_budget == 40
    assert config["execution"]["max_cost_microusd"] == 600000
    assert config["execution"]["max_output_tokens"] == 8192
    assert request.carrier_context["live_execution"]["max_cost_microusd"] == 600000
    assert request.carrier_context["live_execution"]["max_output_tokens"] == 8192
    assert operator.config["execution"]["max_output_tokens"] == 4096


def test_new_scene_plan_replaces_prior_bound_attachments(
    operator: SimpleNamespace,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    operator.config["request"]["carrier_context"]["scene_orchestration"] = {
        "stale": "prior bindings"
    }
    operator.template.write_bytes(live.canonical(operator.config))
    captured = []

    def capture(**kwargs):
        captured.append(kwargs)
        return kwargs["destination"] / "live_config.json"

    monkeypatch.setattr(live, "prepare_live_configuration", capture)
    scene = operator.root / "omega_engine_woland/config/scene_plan_example.json"
    assert cli.main(_arguments(operator, "--prepare-only", "--scene-plan", str(scene))) == 0
    request = captured[0]["request"]
    assert request.carrier_context["scene_orchestration"] == live._scene_plan(scene)
    assert "stale" not in request.carrier_context["scene_orchestration"]
    assert "live_execution" not in request.carrier_context
    assert captured[0]["allowed_signers"] == operator.trust
    assert captured[0]["signing_key"] == operator.key
    assert not operator.calls


def test_repeated_task_never_overwrites_existing_deployment(operator: SimpleNamespace) -> None:
    argv = _arguments(operator, "--prepare-only")
    assert cli.main(argv) == 0
    path = _fresh_config(operator)
    before = {file.name: file.read_bytes() for file in path.parent.iterdir()}
    assert cli.main(argv) == 2
    assert {file.name: file.read_bytes() for file in path.parent.iterdir()} == before
    assert len(operator.calls) == 1


@pytest.mark.parametrize("task_key", ["task/../../escaped/task", "C:/escaped/task"])
def test_task_identifier_is_not_a_deployment_path(operator: SimpleNamespace, task_key: str) -> None:
    argv = _arguments(operator, "--prepare-only", "--task-key", task_key)
    assert cli.main(argv) == 0
    created = [
        p
        for p in operator.parent.iterdir()
        if p.name.startswith("deployment-") and p != operator.old
    ]
    assert len(created) == 1 and created[0].parent == operator.parent
    assert (created[0] / "live_config.json").is_file()
    assert not (operator.parent.parent / "escaped").exists()


@pytest.mark.parametrize("task_key", ["../../escaped/task", "/absolute/task"])
def test_invalid_task_identifier_refuses_before_deployment(
    operator: SimpleNamespace, task_key: str
) -> None:
    assert cli.main(_arguments(operator, "--task-key", task_key)) == 2
    assert not operator.calls
    assert sorted(p.name for p in operator.parent.iterdir() if p.is_dir()) == ["deployment-old"]


@pytest.mark.parametrize(
    "option",
    [
        "--template",
        "--objective",
        "--task-key",
        "--max-cost-microusd",
        "--native-host-sha256",
        "--signing-key",
        "--reviewer",
    ],
)
def test_explicit_operator_inputs_are_required_before_preparation(
    operator: SimpleNamespace,
    option: str,
) -> None:
    argv = _arguments(operator)
    index = argv.index(option)
    del argv[index : index + 2]
    with pytest.raises(SystemExit) as failure:
        cli.main(argv)
    assert failure.value.code == 2 and not operator.calls
    assert sorted(p.name for p in operator.parent.iterdir() if p.is_dir()) == ["deployment-old"]


@pytest.mark.parametrize("pin", ["0" * 64, "UPPERCASE", "sha256:" + "a" * 64, ""])
def test_bad_explicit_binary_pin_refuses_without_signing_or_dispatch(
    operator: SimpleNamespace,
    pin: str,
) -> None:
    assert cli.main(_arguments(operator, "--native-host-sha256", pin)) == 2
    assert not operator.calls
    assert not list(operator.parent.glob("deployment-fresh_task-*"))


@pytest.mark.parametrize(
    ("option", "value"),
    [
        ("--max-cost-microusd", "0"),
        ("--max-cost-microusd", "-1"),
        ("--max-output-tokens", "0"),
        ("--max-output-tokens", "65537"),
        ("--compute-budget", "0"),
        ("--compute-budget", "1000000"),
    ],
)
def test_invalid_fresh_limits_refuse_before_signing_or_dispatch(
    operator: SimpleNamespace,
    option: str,
    value: str,
) -> None:
    assert cli.main(_arguments(operator, option, value)) == 2
    assert not operator.calls
    assert not list(operator.parent.glob("deployment-fresh_task-*"))


@pytest.mark.parametrize(
    "malformation",
    [
        "fixture",
        "same-task",
        "unknown-schema",
        "unknown-field",
        "duplicate-key",
        "oversize",
        "missing",
    ],
)
def test_bad_template_never_signs_or_dispatches(
    operator: SimpleNamespace,
    malformation: str,
) -> None:
    if malformation == "fixture":
        operator.config["request"]["fixture_mode"] = True
    elif malformation == "same-task":
        operator.config["request"]["task_key"] = "fresh_task"
    elif malformation == "unknown-schema":
        operator.config["schema_version"] = "unknown"
    elif malformation == "unknown-field":
        operator.config["unexpected"] = True
    if malformation == "duplicate-key":
        operator.template.write_bytes(b'{"schema_version":"one","schema_version":"two"}')
    elif malformation == "oversize":
        operator.template.write_bytes(b" " * 131073)
    elif malformation == "missing":
        operator.template.unlink()
    else:
        operator.template.write_bytes(live.canonical(operator.config))
    assert cli.main(_arguments(operator)) == 2
    assert not operator.calls
    assert not list(operator.parent.glob("deployment-fresh_task-*"))


def test_signing_failure_preserves_unsigned_draft_and_never_dispatches(
    operator: SimpleNamespace,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    def refuse(argv, *args, **kwargs):
        if argv[0] != "test-ssh-keygen":
            return operator.original_run(argv, *args, **kwargs)
        raise subprocess.CalledProcessError(1, argv, stderr=b"test signing refusal")

    monkeypatch.setattr(live.subprocess, "run", refuse)
    assert cli.main(_arguments(operator)) == 2
    path = _fresh_config(operator)
    assert path.is_file() and (path.parent / "instruction_manifest.json").is_file()
    assert not (path.parent / "instruction_manifest.json.sig").exists()
    assert "deployment remains an unsigned draft" in capsys.readouterr().err


def test_template_paths_can_be_overridden_without_reusing_old_pin(
    operator: SimpleNamespace,
) -> None:
    host = operator.parent / "different-host.exe"
    host.write_bytes(b"different test executable placeholder")
    destination = operator.parent / "new-deployments"
    assert (
        cli.main(
            _arguments(
                operator,
                "--prepare-only",
                "--native-host",
                str(host),
                "--native-host-sha256",
                hashlib.sha256(host.read_bytes()).hexdigest(),
                "--deployment-root",
                str(destination),
                "--repo-root",
                str(operator.root),
            )
        )
        == 0
    )
    paths = list(destination.glob("deployment-fresh_task-*/live_config.json"))
    assert len(paths) == 1
    config = live.load_live_configuration(paths[0])
    assert config["native_host"]["path"] == str(host)
    assert config["native_host"]["sha256"] != operator.config["native_host"]["sha256"]
    assert (
        live.request_from_configuration(config).carrier_context["live_execution"][
            "native_host_sha256"
        ]
        == config["native_host"]["sha256"]
    )
