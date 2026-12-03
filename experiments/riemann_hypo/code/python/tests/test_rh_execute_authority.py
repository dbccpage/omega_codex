"""Regression tests for the RH derivation SPOE authority boundary.

AuthorityEffect: None.
"""

from __future__ import annotations

import ast
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

PLAYPEN = Path(__file__).resolve().parents[1]
if str(PLAYPEN) not in sys.path:
    sys.path.insert(0, str(PLAYPEN))

from rh_execute import DERIVATION_ROOT, resolve_derivation_script  # noqa: E402


def test_integrity_action_cannot_be_selected_to_launch_derivation() -> None:
    """The SPOE must not accept integrity authorization as an execution token."""
    script = PLAYPEN / "experiments" / "exp_c001_finite_wn.py"
    assert script.is_file()
    proc = subprocess.run(
        [
            sys.executable,
            str(PLAYPEN / "rh_execute.py"),
            str(script),
            "--packet",
            "OMEGA-RESEARCH-INTEGRITY-1",
            "--action",
            "integrity",
        ],
        capture_output=True,
        text=True,
        cwd=str(PLAYPEN),
        timeout=30,
    )
    assert proc.returncode == 2
    assert "unrecognized arguments" in proc.stderr


def test_derivation_script_must_resolve_under_experiments() -> None:
    """Absolute paths, .. traversal, and symlinks cannot escape the experiment locus."""
    outside = PLAYPEN / "omega_integrity" / "authority_gate.py"
    assert outside.is_file()
    with pytest.raises(ValueError, match="must be under"):
        resolve_derivation_script(outside)


def test_derivation_script_accepts_real_experiment() -> None:
    script = PLAYPEN / "experiments" / "exp_c001_finite_wn.py"
    resolved = resolve_derivation_script(script)
    assert resolved.is_file()
    assert resolved.is_relative_to(DERIVATION_ROOT)


EXPERIMENT_SCRIPTS = sorted((PLAYPEN / "experiments").rglob("exp_*.py"))


def _first_guard(script: Path) -> ast.If:
    """The routing guard must precede all ordinary imports and computations."""
    tree = ast.parse(script.read_text(encoding="utf-8"))
    body = list(tree.body)
    if body and isinstance(body[0], ast.Expr) and isinstance(body[0].value, ast.Constant):
        body.pop(0)  # module docstring
    while body and isinstance(body[0], ast.ImportFrom) and body[0].module == "__future__":
        body.pop(0)
    assert body and isinstance(body[0], ast.If), f"{script.name}: missing first routing guard"
    guard = body[0]
    assert ast.unparse(guard.test) == "__name__ == '__main__'", script.name
    assert any(
        isinstance(node, ast.ImportFrom)
        and node.module == "omega_integrity.experiment_entrypoint"
        and any(alias.name == "route_direct_entrypoint" for alias in node.names)
        for node in guard.body
    ), script.name
    assert isinstance(guard.body[-1], ast.Expr)
    assert ast.unparse(guard.body[-1].value) == "route_direct_entrypoint(__file__)", script.name
    return guard


def test_legacy_entrypoint_census_is_nonempty() -> None:
    assert len(EXPERIMENT_SCRIPTS) >= 48
    assert len({p.name for p in EXPERIMENT_SCRIPTS}) == len(EXPERIMENT_SCRIPTS)


@pytest.mark.parametrize("script", EXPERIMENT_SCRIPTS, ids=lambda p: p.name)
@pytest.mark.parametrize("blocker", ["stop", "inactive"])
def test_actual_entrypoint_routes_before_any_body(script: Path, blocker: str, spoe_root: Path) -> None:
    """Execute actual source, with tracing forbidding even the first body line."""
    from conftest import NIGHT_STATE_ACTIVE_NO

    guard = _first_guard(script)
    copied = spoe_root / "experiments" / script.relative_to(PLAYPEN / "experiments")
    copied.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(script, copied)
    if blocker == "inactive":
        (spoe_root / "rh_stop").unlink()
        (spoe_root / "rh_night_state.md").write_text(NIGHT_STATE_ACTIVE_NO, encoding="utf-8")
    # Fail immediately if routing is bypassed: never run a numerical experiment
    # even when the guard itself is deliberately broken for a regression check.
    program = (
        "import pathlib, runpy, sys\n"
        "script = pathlib.Path(sys.argv[1]).resolve()\n"
        "script_name = str(script)\n"
        "last = int(sys.argv[2])\n"
        "def trace(frame, event, arg):\n"
        "    if frame.f_code.co_filename != script_name:\n"
        "        return None\n"
        "    if event == 'line' and frame.f_lineno > last:\n"
        "        raise AssertionError('EXPERIMENT_BODY_REACHED')\n"
        "    return trace\n"
        "sys.argv = [str(script), '--packet', 'A3-L2-N5']\n"
        "sys.settrace(trace)\n"
        "runpy.run_path(str(script), run_name='__main__')\n"
    )
    proc = subprocess.run(
        [sys.executable, "-c", program, str(copied), str(guard.end_lineno)],
        capture_output=True, text=True, cwd=spoe_root, timeout=30,
    )
    assert proc.returncode == 2, proc.stdout + proc.stderr
    assert "RH_EXECUTE: BLOCKED:" in proc.stderr
    assert ("stop file present" if blocker == "stop" else "Active is not yes") in proc.stderr
    assert "EXPERIMENT_BODY_REACHED" not in proc.stderr


def _guarded_canary(root: Path) -> Path:
    source = EXPERIMENT_SCRIPTS[0]
    guard = _first_guard(source)
    guard_text = ast.get_source_segment(source.read_text(encoding="utf-8"), guard)
    assert guard_text is not None
    target = root / "experiments" / "exp_canary.py"
    target.write_text(
        guard_text + "\nfrom pathlib import Path\nimport sys\n"
        "marker = Path(__file__).resolve().parents[1] / 'CANARY_RAN'\n"
        "assert not marker.exists(), 'body ran more than once'\n"
        "marker.write_text(repr(sys.argv[1:]), encoding='utf-8')\n",
        encoding="utf-8",
    )
    return target


@pytest.mark.parametrize("via_spoe", [False, True])
def test_authorized_guarded_body_executes_once_and_receives_only_script_args(spoe_root: Path, via_spoe: bool) -> None:
    script = _guarded_canary(spoe_root)
    (spoe_root / "rh_stop").unlink()
    command = [sys.executable]
    if via_spoe:
        command.append(str(spoe_root / "rh_execute.py"))
    command.extend([str(script), "--packet", "A3-L2-N5", "--", "--probe", "value"])
    proc = subprocess.run(command, capture_output=True, text=True, cwd=spoe_root, timeout=30)
    assert proc.returncode == 0, proc.stdout + proc.stderr
    assert (spoe_root / "CANARY_RAN").read_text(encoding="utf-8") == "['--probe', 'value']"


@pytest.mark.parametrize("packet", [None, "UNLISTED", "OMEGA-RESEARCH-INTEGRITY-1"])
def test_direct_entrypoint_cannot_infer_or_mint_a_packet(spoe_root: Path, packet: str | None) -> None:
    script = _guarded_canary(spoe_root)
    (spoe_root / "rh_stop").unlink()
    command = [sys.executable, str(script)]
    if packet is not None:
        command.extend(["--packet", packet])
    proc = subprocess.run(command, capture_output=True, text=True, cwd=spoe_root, timeout=30)
    assert proc.returncode == 2
    assert "derivation packet not listed" in proc.stderr
    assert not (spoe_root / "CANARY_RAN").exists()


@pytest.mark.parametrize("authority", ["missing", "malformed"])
def test_direct_entrypoint_fails_closed_on_unloadable_authority(spoe_root: Path, authority: str) -> None:
    script = _guarded_canary(spoe_root)
    path = spoe_root / "omega_integrity" / "operator_authority.yaml"
    if authority == "missing":
        path.unlink()
    else:
        path.write_text("derivation: [", encoding="utf-8")
    proc = subprocess.run(
        [sys.executable, str(script), "--packet", "A3-L2-N5"],
        capture_output=True, text=True, cwd=spoe_root, timeout=30,
    )
    assert proc.returncode == 2
    assert "RH_EXECUTE: REFUSED: authority could not be loaded" in proc.stderr
    assert not (spoe_root / "CANARY_RAN").exists()


def test_authorized_context_is_path_bound_and_restored_after_failure(monkeypatch, tmp_path: Path) -> None:
    import rh_execute
    from omega_integrity.experiment_entrypoint import authorized_script_context, route_direct_entrypoint

    first = tmp_path / "first.py"
    other = tmp_path / "other.py"
    calls = []
    monkeypatch.setattr(rh_execute, "main", lambda argv: calls.append(argv) or 2)
    monkeypatch.setattr(sys, "argv", [str(first)])
    with pytest.raises(RuntimeError):
        with authorized_script_context(first):
            route_direct_entrypoint(str(first))
            with pytest.raises(SystemExit) as stopped:
                route_direct_entrypoint(str(other))
            assert stopped.value.code == 2
            raise RuntimeError("probe")
    with pytest.raises(SystemExit):
        route_direct_entrypoint(str(first))
    assert [Path(call[0]) for call in calls] == [other, first]


def test_direct_experiment_invocation_refuses_when_rh_stop_present(spoe_root: Path) -> None:
    """STOP still blocks a direct entrypoint when no packet argument is supplied."""
    script = _guarded_canary(spoe_root)

    proc = subprocess.run(
        [sys.executable, str(script)],
        capture_output=True,
        text=True,
        cwd=str(spoe_root),
        timeout=30,
    )
    assert proc.returncode == 2
    assert "RH_EXECUTE: BLOCKED:" in proc.stderr
    assert "stop file present" in proc.stderr
    assert not (spoe_root / "CANARY_RAN").exists()
    assert not list((spoe_root / "experiments").glob("*_result.json"))


def test_compatibility_guard_requires_identity_and_delegates_exact_script(monkeypatch, tmp_path: Path) -> None:
    from omega_integrity.authority_gate import enforce_direct_entrypoint_gate
    from omega_integrity import experiment_entrypoint

    calls = []
    monkeypatch.setattr(experiment_entrypoint, "route_direct_entrypoint", calls.append)
    with pytest.raises(SystemExit, match="explicit script path required"):
        enforce_direct_entrypoint_gate()
    assert calls == []
    script = tmp_path / "experiments" / "exp_canary.py"
    enforce_direct_entrypoint_gate(script)
    assert calls == [str(script)]
