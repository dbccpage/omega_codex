"""Real native retention on named disposable copies; historical bytes stay put."""

import hashlib
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

import pytest

from omega_engine_operating_system.adapters.rust_host.ffi import RustSymbolGameHost
from omega_engine_operations.infrastructure.intelligence_digestion.native_lifecycle import (
    NativeIntelligenceLifecycle,
)
from omega_engine_woland.infrastructure import teamwork_cleanup_host
from omega_engine_woland.infrastructure.teamwork_cleanup_host import cleanup_working_intelligence
from omega_engine_woland.infrastructure.teamwork_intelligence_host import (
    bind_acceptance,
    bind_episode_admission,
    digest_output,
    recheck,
)
from omega_engine_woland.tests.test_teamwork_digestion import (
    context,
    digest_file,
    finish_learning,
    prepared,
)
from omega_engine_woland.use_cases.teamwork import next_action, observe


@pytest.fixture(autouse=True)
def writable_storage_temp(tmp_path, monkeypatch):
    monkeypatch.setattr(tempfile, "tempdir", str(tmp_path))


def git(root, *args):
    result = subprocess.run(("git", "-C", str(root), *args), capture_output=True, check=True)
    return result.stdout.decode().strip()


@pytest.fixture
def native():
    configured = os.environ.get("OMEGA_SYMBOL_GAME_HOST")
    if not configured:
        pytest.skip("Select the existing native host explicitly for retention controls")
    binary = Path(configured)
    expected = os.environ["OMEGA_INTELLIGENCE_TEST_HOST_SHA256"]
    assert hashlib.sha256(binary.read_bytes()).hexdigest() == expected
    yield NativeIntelligenceLifecycle(RustSymbolGameHost(binary=binary))
    assert hashlib.sha256(binary.read_bytes()).hexdigest() == expected


@pytest.fixture
def ready(tmp_path):
    git(tmp_path, "init", "--quiet")
    run, output = prepared(tmp_path)
    run = observe(run, recheck(next_action(run), run=run))
    recovery = tmp_path / "retained" / "digestion.json"
    recovery.parent.mkdir()
    digest_file(recovery, context=context(next_action(run)))
    run = observe(run, digest_output(next_action(run), recovery))
    run = finish_learning(run, tmp_path)
    state = tmp_path / "state.json"
    state.write_text(run.model_dump_json())
    git(tmp_path, "add", "retained/digestion.json")
    git(tmp_path, "-c", "user.name=Retention control", "-c", "user.email=retention@example.invalid",
        "commit", "--quiet", "-m", "Preserve exact recovery")
    revision = git(tmp_path, "rev-parse", "HEAD")
    working = tmp_path / "_ic/woland/working/test"
    working.mkdir(parents=True)
    disposable = working / "digestion-copy.json"
    disposable.write_bytes(recovery.read_bytes())
    digest = "sha256:" + hashlib.sha256(disposable.read_bytes()).hexdigest()
    plan = {"working_root": working.relative_to(tmp_path).as_posix(), "copies": [{
        "path": disposable.relative_to(tmp_path).as_posix(), "sha256": digest,
        "recovery_path": recovery.relative_to(tmp_path).as_posix(),
        "recovery_git_revision": revision, "recovery_git_path": "retained/digestion.json"}],
        "policy": {"active_lease": False, "holds": [], "dependency_refs": [], "grace_elapsed": True}}
    return run, state, output, recovery, disposable, plan


def clean(tmp_path, ready, native):
    run, state, _output, _recovery, _disposable, plan = ready
    return cleanup_working_intelligence(run, repo_root=tmp_path, state_path=state, plan=plan,
        receipt_path=tmp_path / "cleanup.json", lifecycle=native)


@pytest.fixture
def explicitly_bound_completed(tmp_path, monkeypatch):
    """Real native storage/checks, synthetic role replies, no Git or provider IO."""
    from omega_engine_woland.tests import test_teamwork_digestion as fixtures

    working = tmp_path / "_ic/woland/working/bound-context"
    working.mkdir(parents=True)
    checker_source = working / "checker-context.json"
    digest_file(checker_source)
    actual_factory = fixtures.create_teamwork_run

    def bound_factory(objective, **kwargs):
        return actual_factory(objective, acceptance_check=bind_acceptance(
            kwargs["checker_id"], kwargs["check_command"], source_paths=(checker_source,)), **kwargs)

    monkeypatch.setattr(fixtures, "create_teamwork_run", bound_factory)
    monkeypatch.setattr(fixtures, "bind_episode_admission", lambda run, _path:
                        bind_episode_admission(run, working / "episodes.sqlite3"))
    run, artifact = prepared(tmp_path)
    run = observe(run, recheck(next_action(run), run=run))
    final = tmp_path / "retained-final.json"
    digest_file(final, context=context(next_action(run)))
    run = observe(run, digest_output(next_action(run), final))
    run = finish_learning(run, tmp_path)
    state = tmp_path / "state.json"
    state.write_text(run.model_dump_json())
    return run, state, artifact, working, checker_source


def test_explicit_acceptance_and_intelligence_keep_distinct_native_readback_identities(explicitly_bound_completed):
    run, _state, artifact, _working, _dependency = explicitly_bound_completed
    check = next(item.check for item in reversed(run.observations) if item.check is not None)
    final = next(item.intelligence for item in reversed(run.observations) if item.intelligence is not None)
    assert run.work_status == "completed" and check.source_id == run.acceptance_check.source_id
    assert final.parent_source_id != check.source_id
    assert teamwork_cleanup_host._readback(run) == {str(artifact): hashlib.sha256(artifact.read_bytes()).hexdigest()}


@pytest.mark.parametrize("mutation", ["checker", "source", "parent"])
def test_explicit_bound_native_readback_rejects_changed_checker_source_or_parent(
    explicitly_bound_completed, mutation,
):
    run, _state, _artifact, _working, dependency = explicitly_bound_completed
    if mutation == "checker":
        run = run.model_copy(update={"acceptance_check": run.acceptance_check.model_copy(
            update={"source_id": "e" * 64})})
    elif mutation == "source":
        dependency.write_text("Changed declared checker source")
    else:
        index = next(index for index in range(len(run.observations) - 1, -1, -1)
                     if run.observations[index].intelligence is not None)
        observations = list(run.observations)
        observations[index] = observations[index].model_copy(update={"intelligence":
            observations[index].intelligence.model_copy(update={"parent_source_id": "stale"})})
        run = run.model_copy(update={"observations": tuple(observations)})
    with pytest.raises(ValueError):
        teamwork_cleanup_host._readback(run)


@pytest.mark.parametrize("dependency", ["checker", "episode", "budget", "provider_reply", "env",
    "process_policy", "process_key", "kernel_proof", "kernel_lake", "kernel_policy", "kernel_key", "resource_binary"])
def test_bound_current_dependencies_are_protected_before_git_or_native_disposal(
    tmp_path, explicitly_bound_completed, native, monkeypatch, dependency,
):
    run, state, _artifact, working, checker_source = explicitly_bound_completed
    if dependency == "checker":
        target = checker_source
    elif dependency == "episode":
        target = Path(run.episode_binding["path"])
    elif dependency == "env":
        target = working / "host-env.env"
        target.write_text("TEST_NO_SECRET=fixture\n")
        run = run.model_copy(update={"provider_binding": {"env_file": str(target)}})
    elif dependency == "resource_binary":
        from omega_engine_woland.domain.native_gate_check import NativeGateCheck, ResourceCheckConfig

        target = working / "sandbox.fixture"
        target.write_bytes(b"Configured sandbox dependency retention fixture\n")
        selection = run.native_gate_check or NativeGateCheck()
        run = run.model_copy(update={"native_gate_check": selection.model_copy(update={
            "resource_check": ResourceCheckConfig(sandbox_binary_path=str(target),
                sandbox_binary_sha256=hashlib.sha256(target.read_bytes()).hexdigest(),
                timeout_ms=100, memory_limit_bytes=1000, max_output_bytes=100)})})
    elif dependency.startswith(("process_", "kernel_")):
        from omega_engine_woland.domain.native_gate_check import (
            KernelCheckConfig,
            NativeGateCheck,
            ProcessObserverConfig,
        )

        # Typed dependency-selection fixtures only: no signer, Lake or provider
        # executes, and these bytes are not represented as valid credentials.
        names = ("process_policy", "process_key", "kernel_proof", "kernel_lake", "kernel_policy", "kernel_key")
        paths = {name: working / (name + ".fixture") for name in names}
        for path in paths.values():
            path.write_bytes(b"Configured dependency retention fixture\n")
        digest = hashlib.sha256(paths[dependency].read_bytes()).hexdigest()

        def observer(prefix):
            return ProcessObserverConfig(policy_path=str(paths[prefix + "_policy"]), policy_sha256=digest,
                private_key_path=str(paths[prefix + "_key"]), private_key_sha256=digest,
                issuer="retention-fixture", key_id="fixture-only", lifetime_seconds=60,
                observer_source_digest="sha256:" + "0" * 64)

        selection = run.native_gate_check or NativeGateCheck()
        run = run.model_copy(update={"native_gate_check": selection.model_copy(update={
            "process_observer": observer("process"),
            "kernel_check": KernelCheckConfig(proof_artifact_path=str(paths["kernel_proof"]),
                lake_binary_path=str(paths["kernel_lake"]), lake_binary_sha256=digest,
                toolchain_pin="retention-fixture", required_declarations=[["fixture", "True"]],
                axiom_policy=[], observer=observer("kernel"))})})
        target = paths[dependency]
    else:
        from omega_engine_pfp.infrastructure.estimated_gateway import EstimatedBudgetGateway
        from omega_engine_woland.domain.providers.types import Provider
        from omega_engine_woland.infrastructure.providers.gateway import unbudgeted_gateway

        target = working / "budget.sqlite3"
        provider = unbudgeted_gateway(provider=Provider.OPENROUTER, model="fixture/bounded",
            transport=lambda *args: pytest.fail("Dependency protection dispatched a provider"), max_output_tokens=64)
        gateway = EstimatedBudgetGateway(provider, model="fixture/bounded",
            price={"catalog_sha256": "synthetic-no-dispatch", "row": {"id": "fixture/bounded",
                "pricing": {"prompt": "0.000000001", "completion": "0.000000001"}}},
            limit_microusd=50000, max_calls=1, accounting_path=target, run_id=run.run_id,
            objective_sha256=hashlib.sha256(run.objective.encode()).hexdigest(), max_output_tokens=64)
        run = run.model_copy(update={"provider_binding": {"run_budget": gateway.binding}})
        if dependency == "provider_reply":
            gateway.reply_root.mkdir()
            target = gateway.reply_root / "retention-fixture.wire"
            target.write_bytes(b"Raw reply dependency fixture; no provider dispatch\n")
    original = target.read_bytes()
    recovery = tmp_path / "retained-copy.bin"
    recovery.write_bytes(original)
    plan = {"working_root": working.relative_to(tmp_path).as_posix(), "copies": [{
        "path": target.relative_to(tmp_path).as_posix(), "sha256": "sha256:" + hashlib.sha256(original).hexdigest(),
        "recovery_path": recovery.relative_to(tmp_path).as_posix(), "recovery_git_revision": "f" * 40,
        "recovery_git_path": "not-consumed.bin"}], "policy": {"active_lease": False,
            "holds": [], "dependency_refs": [], "grace_elapsed": True}}
    monkeypatch.setattr(teamwork_cleanup_host, "_git", lambda *args:
                        pytest.fail("Protected live dependency reached Git/disposal admission"))
    result = cleanup_working_intelligence(run, repo_root=tmp_path, state_path=state, plan=plan,
        receipt_path=tmp_path / "dependency-cleanup.json", lifecycle=native)
    assert result["status"] == "retained" and target.read_bytes() == original
    assert result["copies"][0]["residual"] == "CLEANUP_LIVE_REFERENCE"


def test_clean_copy_deleted_only_after_native_decisions_and_exact_recovery(tmp_path, ready, native):
    run, state, output, recovery, disposable, _plan = ready
    retained = {path: path.read_bytes() for path in (state, output, recovery)}
    result = clean(tmp_path, ready, native)
    assert result["status"] == "deleted"
    assert not disposable.exists()
    assert all(path.read_bytes() == raw for path, raw in retained.items())
    assert result["work_evidence_verdict"] == "OPEN_RESIDUAL"
    assert result["copies"][0]["lifecycle"]["state"] == "DISCHARGED"
    assert result["copies"][0]["retention"]["disposal_eligible"] is True
    assert result["before"][0]["exists"] is True
    assert result["after"][0]["exists"] is False
    assert (tmp_path / "cleanup.before.json").is_file()
    assert json.loads((tmp_path / "cleanup.json").read_text())["status"] == "deleted"


@pytest.mark.parametrize("change,residual", [
    ({"active_lease": True}, "ACTIVE_LEASE_RETAINS_SOURCE"),
    ({"holds": ["human hold"]}, "RETENTION_HOLD_ACTIVE"),
    ({"dependency_refs": ["live consumer"]}, "DEPENDENCY_REFERENCES_RETAIN_SOURCE"),
    ({"grace_elapsed": False}, "RETENTION_GRACE_NOT_ELAPSED"),
])
def test_native_fences_retain_exact_source(tmp_path, ready, native, change, residual):
    disposable, plan = ready[-2:]
    original = disposable.read_bytes()
    plan["policy"].update(change)
    result = clean(tmp_path, ready, native)
    assert result["status"] == "retained"
    assert disposable.read_bytes() == original
    assert residual in result["copies"][0]["retention"]["residuals"]


@pytest.mark.parametrize("failure", ["disk recovery", "git object", "output", "open task", "live source", "tracked", "state", "observed output", "stale final parent"])
def test_readback_and_reference_failures_keep_copy(tmp_path, ready, native, failure):
    run, state, output, recovery, disposable, plan = ready
    raw = disposable.read_bytes()
    if failure == "disk recovery":
        recovery.write_text("wrong bytes")
    elif failure == "git object":
        plan["copies"][0]["recovery_git_revision"] = "f" * 40
    elif failure == "output":
        output.write_text("regression")
    elif failure == "open task":
        run = run.model_copy(update={"observations": run.observations[:-1]})
    elif failure == "live source":
        run = run.model_copy(update={"intelligence": run.intelligence.model_copy(update={
            "source_locator": str(disposable)})})
    elif failure == "tracked":
        git(tmp_path, "add", disposable.relative_to(tmp_path).as_posix())
    elif failure == "state":
        state = disposable
    elif failure == "observed output":
        run = run.model_copy(update={"observations": (*run.observations[:-1],
            run.observations[-1].model_copy(update={"artifacts": {str(disposable): plan["copies"][0]["sha256"]}}))})
    else:
        index = next(index for index in range(len(run.observations) - 1, -1, -1)
                     if run.observations[index].intelligence is not None)
        observations = list(run.observations)
        final = observations[index]
        observations[index] = final.model_copy(update={
            "intelligence": final.intelligence.model_copy(update={"parent_source_id": "stale"})})
        run = run.model_copy(update={"observations": tuple(observations)})
    ready = (run, state, output, recovery, disposable, plan)
    result = clean(tmp_path, ready, native)
    assert result["status"] == "retained"
    assert result["residuals"]
    assert disposable.read_bytes() == raw


def test_open_findings_are_not_disposed_as_completed_task(tmp_path, ready, native):
    run, state, output, recovery, disposable, plan = ready
    payload = json.loads(disposable.read_text())
    payload["errors"] = ["Transferred finding is still open"]
    disposable.write_text(json.dumps(payload))
    recovery2 = tmp_path / "retained/open.json"
    recovery2.write_bytes(disposable.read_bytes())
    git(tmp_path, "add", "retained/open.json")
    git(tmp_path, "-c", "user.name=Retention control", "-c", "user.email=retention@example.invalid",
        "commit", "--quiet", "-m", "Preserve open source")
    plan["copies"][0].update(sha256="sha256:" + hashlib.sha256(disposable.read_bytes()).hexdigest(),
        recovery_path="retained/open.json", recovery_git_path="retained/open.json",
        recovery_git_revision=git(tmp_path, "rev-parse", "HEAD"))
    result = clean(tmp_path, ready, native)
    assert result["status"] == "retained"
    assert disposable.exists()
    assert result["copies"][0]["lifecycle"]["state"] == "EXTRACTED"
    assert result["copies"][0]["retention"]["disposal_eligible"] is False


def test_absorbed_native_source_is_cold_only_and_not_disposal(native):
    result = native.evaluate_retention({"digestion_state": "ABSORBED", "storage_state": "HOT",
        "active_lease": False, "evidence_reachable": True, "holds": [], "dependency_refs": [], "grace_elapsed": True})
    assert result["cold_eligible"] is True
    assert result["disposal_eligible"] is False
    assert "TRANSFERRED_OPEN_OBLIGATIONS_RETAIN_REQUIRED_EVIDENCE" in result["residuals"]


@pytest.mark.parametrize("failure", ["coverage", "native unavailable"])
def test_unavailable_extraction_or_native_port_retains_copy(tmp_path, ready, native, failure):
    run, state, output, recovery, disposable, plan = ready
    if failure == "coverage":
        disposable.write_text('{"unknown_schema": "cannot review"}')
        preserved = tmp_path / "retained/unknown.json"
        preserved.write_bytes(disposable.read_bytes())
        git(tmp_path, "add", "retained/unknown.json")
        git(tmp_path, "-c", "user.name=Retention control", "-c", "user.email=retention@example.invalid",
            "commit", "--quiet", "-m", "Preserve unsupported source")
        plan["copies"][0].update(sha256="sha256:" + hashlib.sha256(disposable.read_bytes()).hexdigest(),
            recovery_path="retained/unknown.json", recovery_git_path="retained/unknown.json",
            recovery_git_revision=git(tmp_path, "rev-parse", "HEAD"))
    else:
        native = NativeIntelligenceLifecycle(RustSymbolGameHost(binary=tmp_path / "missing.exe"))
    result = clean(tmp_path, ready, native)
    assert result["status"] == "retained"
    assert disposable.exists()
    assert result["residuals"]


def test_one_bad_copy_prevents_deleting_any_named_copy(tmp_path, ready, native):
    disposable, plan = ready[-2:]
    other = disposable.with_name("bad.json")
    other.write_text("corrupt")
    row = dict(plan["copies"][0])
    row["path"] = other.relative_to(tmp_path).as_posix()
    plan["copies"].append(row)
    result = clean(tmp_path, ready, native)
    assert result["status"] == "retained"
    assert disposable.exists() and other.exists()


def test_relative_checker_input_is_a_live_reference(tmp_path, ready, native, monkeypatch):
    _old_run, state, _output, recovery, disposable, plan = ready
    monkeypatch.chdir(tmp_path)
    task = tmp_path / "second-task"
    task.mkdir()
    command = (sys.executable, "-c", "import pathlib,sys; assert pathlib.Path(sys.argv[1]).read_bytes()",
               disposable.relative_to(tmp_path).as_posix())
    run, _artifact = prepared(task, command=command)
    run = observe(run, recheck(next_action(run), run=run))
    report = tmp_path / "retained/second-final.json"
    digest_file(report, context=context(next_action(run)))
    run = observe(run, digest_output(next_action(run), report))
    run = finish_learning(run, task)
    state.write_text(run.model_dump_json())
    ready = (run, state, _artifact, recovery, disposable, plan)
    result = clean(tmp_path, ready, native)
    assert result["status"] == "retained"
    assert "CLEANUP_LIVE_REFERENCE" in result["copies"][0]["residual"]
    assert disposable.exists()


def test_new_extractor_finding_in_final_readback_keeps_evidence(tmp_path, ready, native, monkeypatch):
    final_path = Path(next(item.intelligence.source_locator for item in reversed(ready[0].observations)
                           if item.intelligence is not None))
    actual_read = teamwork_cleanup_host.read_intelligence

    def revised_read(path, **kwargs):
        result = actual_read(path, **kwargs)
        return result.model_copy(update={"findings": ("Newly understood obstruction",)}) if path == final_path else result

    monkeypatch.setattr(teamwork_cleanup_host, "read_intelligence", revised_read)
    result = clean(tmp_path, ready, native)
    assert result["status"] == "retained"
    assert any("CLEANUP_SOURCE_INTERPRETATION_CHANGED" in residual for residual in result["residuals"])
    assert ready[-2].exists()


def test_new_root_interpretation_keeps_disposable_copy(tmp_path, ready, native, monkeypatch):
    root_path = Path(ready[0].intelligence.source_locator)
    actual_read = teamwork_cleanup_host.read_intelligence

    def revised_read(path, **kwargs):
        result = actual_read(path, **kwargs)
        return result.model_copy(update={"findings": (*result.findings, "New root obstruction")}) \
            if path == root_path else result

    monkeypatch.setattr(teamwork_cleanup_host, "read_intelligence", revised_read)
    result = clean(tmp_path, ready, native)
    assert result["status"] == "retained"
    assert any("CLEANUP_SOURCE_INTERPRETATION_CHANGED" in residual for residual in result["residuals"])
    assert ready[-2].exists()


def test_source_free_v3_completion_does_not_authorize_cleanup():
    from omega_engine_woland.tests.test_teamwork_v3 import new_run

    # No real source/native intake exists yet; pure fixture labels cannot admit cleanup.
    run = new_run()
    with pytest.raises(ValueError, match="CLEANUP_OPEN_WORK"):
        teamwork_cleanup_host._readback(run)


def test_missing_original_root_keeps_disposable_copy(tmp_path, ready, native):
    run = ready[0].model_copy(update={"intelligence": None})
    current = (run, *ready[1:])
    result = clean(tmp_path, current, native)
    assert result["status"] == "retained" and ready[-2].exists()
    assert any("CLEANUP_INITIAL_SOURCE_REQUIRED" in residual for residual in result["residuals"])


@pytest.mark.parametrize("root", [".", "_ic/darpa/woland/runs/old", "_ic/nara/historical/old", "_ic/odni/migrations/old"])
def test_unsafe_working_root_never_authorizes_deletion(tmp_path, ready, native, root):
    ready[-1]["working_root"] = root
    with pytest.raises(ValueError, match="CLEANUP_WORKING_ROOT"):
        clean(tmp_path, ready, native)
    assert ready[-2].exists()
