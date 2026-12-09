"""Bounded root-pyproject WDP projection, not full-root distribution certification.

Set WDP_BOUNDARY_WHEELHOUSE to genuine pinned runtime wheels. No dependency is
downloaded by this file, and the isolated consumer cannot use the source tree.
The injected host tests digest/transport binding, not native mathematics.
AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import os
import shutil
import subprocess
import sys
import zipfile
from pathlib import Path

import pytest

CHECKER_MEMBER = "omega_engine/crates_rs/omega_wdp/src/application_kernel.rs"
FRAME_FOLDERS = (
    "kernel", "p1_abstention_governor", "p2_provenance_gate", "p3_guard_transfer",
    "p4_observation_budget", "p5_claim_certification",
)


def run(command, cwd):
    environment = {
        key: value for key, value in os.environ.items()
        if key.upper() not in {"PYTHONPATH", "PYTHONHOME"}
    }
    environment.update(PYTHONDONTWRITEBYTECODE="1", PIP_NO_INDEX="1", PIP_DISABLE_PIP_VERSION_CHECK="1")
    result = subprocess.run(
        command, cwd=cwd, env=environment, capture_output=True, text=True,
        encoding="utf-8", errors="replace", timeout=90, check=False,
    )
    assert result.returncode == 0, (command, result.returncode, result.stdout, result.stderr)
    return result


@pytest.fixture(scope="module")
def projected_wheel(tmp_path_factory):
    root = next(parent for parent in Path(__file__).resolve().parents if (parent / "pyproject.toml").is_file())
    temporary = tmp_path_factory.mktemp("wdp-real-root-projection")
    source = temporary / "source"
    source.mkdir()
    files = [root / name for name in ("pyproject.toml", "README.md", "LICENSE")]
    files += [root / name for name in (
        "omega_engine/__init__.py", CHECKER_MEMBER,
        "omega_engine_applications/__init__.py", "anomalon/omega_engine/operations/__init__.py",
        "anomalon/omega_engine/operations/domain/__init__.py", "anomalon/omega_engine/os/__init__.py",
        "anomalon/omega_engine/os/adapters/__init__.py",
        "anomalon/omega_engine/os/adapters/fixtures.py",
    )]
    for relative in (
        "omega_engine_applications/wdp_products", "anomalon/omega_engine/operations/domain/cicd",
        "anomalon/omega_engine/operations/domain/rop", "anomalon/omega_engine/os/domain",
        "anomalon/omega_engine/os/application", "anomalon/omega_engine/os/adapters/rust_host",
    ):
        files.extend(path for path in (root / relative).rglob("*")
                     if path.is_file() and path.suffix in {".py", ".yaml"})
    for path in files:
        target = source / path.relative_to(root)
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(path, target)
    wheel_directory = temporary / "wheel"
    wheel_directory.mkdir()
    run([sys.executable, "-B", "-c", "import setuptools.build_meta as b; b.build_wheel(" +
         repr(str(wheel_directory)) + ")"], source)
    wheels = list(wheel_directory.glob("*.whl"))
    assert len(wheels) == 1
    return wheels[0], hashlib.sha256((root / CHECKER_MEMBER).read_bytes()).hexdigest()


def test_actual_project_metadata_ships_checker_source_and_all_six_frames(projected_wheel):
    wheel, checker_hash = projected_wheel
    with zipfile.ZipFile(wheel) as archive:
        required = {CHECKER_MEMBER, "omega_engine_applications/wdp_products/kernel/adapter.py"}
        required.update("omega_engine_applications/wdp_products/" + name + "/frame.yaml" for name in FRAME_FOLDERS)
        assert required <= set(archive.namelist()), required - set(archive.namelist())
        assert hashlib.sha256(archive.read(CHECKER_MEMBER)).hexdigest() == checker_hash


@pytest.fixture
def installed(projected_wheel, tmp_path):
    wheel, checker_hash = projected_wheel
    wheelhouse = Path(os.environ["WDP_BOUNDARY_WHEELHOUSE"]).resolve()
    assert wheelhouse.is_dir()
    run([sys.executable, "-B", "-m", "venv", "--without-pip", str(tmp_path / "venv")], tmp_path)
    interpreter = tmp_path / "venv" / ("Scripts/python.exe" if os.name == "nt" else "bin/python")
    run([
        sys.executable, "-B", "-m", "pip", "--isolated", "--disable-pip-version-check",
        "--python", str(interpreter), "install", "--no-index", "--find-links", str(wheelhouse),
        "pydantic==2.13.5", "PyYAML==6.0.3",
    ], tmp_path)
    # Only this WDP closure is exercised; unrelated root requirements are not certified.
    run([
        sys.executable, "-B", "-m", "pip", "--isolated", "--disable-pip-version-check",
        "--python", str(interpreter), "install", "--no-index", "--no-deps", str(wheel),
    ], tmp_path)
    outside = tmp_path / "outside"
    outside.mkdir()
    return interpreter, outside, checker_hash


CONSUMER = r'''
import hashlib, importlib.metadata, json, pathlib, sys
from omega_engine_applications.wdp_products import frame_schema
from omega_engine_applications.wdp_products.kernel import adapter
from anomalon.omega_engine.operations.domain.rop.result import Ok

assert importlib.metadata.version('pydantic') == '2.13.5'
assert importlib.metadata.version('PyYAML') == '6.0.3'
prefix = pathlib.Path(sys.prefix).resolve()
for name, module in tuple(sys.modules.items()):
    if name.split('.')[0].startswith('omega_engine'):
        paths = ([module.__file__] if getattr(module, '__file__', None) else []) + list(getattr(module, '__path__', ()))
        assert paths and all(pathlib.Path(path).resolve().is_relative_to(prefix) for path in paths), (name, paths)
source = adapter.CHECKER_SOURCE
assert source.resolve().is_relative_to(prefix)
assert hashlib.sha256(source.read_bytes()).hexdigest() == sys.argv[1]
frames = frame_schema.load_all_frames()
assert tuple(frames) == ('KERNEL','P1','P2','P3','P4','P5')
assert [frame.stage for frame in frames.values()] == ['frame','frame'] + ['withdrawn'] * 4
assert tuple(frame_schema.load_offered_frames()) == ('KERNEL','P1')
for product_id, frame in frames.items():
    assert frame.authority_effect == 'None'
    assert frame_schema.load_frame(frame_schema.frame_path(pathlib.Path(frame_schema.__file__).parent, product_id)) == frame

class BoundHost:
    def __init__(self):
        self.calls = []
    def invoke_runtime(self, action, payload):
        self.calls.append((action, payload))
        assert action == 'wdp_certificate_check'
        return Ok({'success': True, 'result': {
            'checker_profile': adapter.CHECKER_PROFILE, 'checker_source_sha256': sys.argv[1],
            'model_digest': adapter.model_json_digest(payload['model']),
            'certificate_digest': adapter.model_json_digest(payload['certificate']),
            'authority_effect': 'None', 'check': {'accepted': True, 'claim': 'WIN_OPTIMAL',
                'initial_value': '3', 'model_digest': adapter.model_json_digest(payload['model'])}}})
host = BoundHost()
checker = adapter.WdpCertificateChecker(host)
if sys.argv[2] == 'missing':
    source.unlink()  # Only this test's generated, isolated installation is changed.
    result = checker.check(adapter.declare_pilot_agent_loop_arena(), adapter.pilot_agent_loop_certificate())
    assert result.accepted is False and result.failures[0].startswith('WDP_NATIVE_UNAVAILABLE:')
    assert host.calls == []
    adapter.WdpCertificateChecker = lambda: checker
    report = adapter.evaluate_pilot_kernel_kill_conditions()
    assert report['kill_no_finite_arena'] is None and report['any_kill_condition_holds'] is None
    assert report['kill_receipts_unreplayed'] is False
else:
    result = checker.check(adapter.declare_pilot_agent_loop_arena(), adapter.pilot_agent_loop_certificate())
    assert result.accepted is True and result.initial_value == '3'
    assert len(host.calls) == 1
print(json.dumps({'status': 'INSTALLED_WDP_BOUNDARY_OK', 'mode': sys.argv[2], 'frames': list(frames)}))
'''


@pytest.mark.parametrize("mode", ["bound", "missing"])
def test_installed_checker_binding_and_frames_without_checkout(installed, mode):
    interpreter, outside, checker_hash = installed
    output = run([str(interpreter), "-I", "-B", "-c", CONSUMER, checker_hash, mode], outside)
    assert '"status": "INSTALLED_WDP_BOUNDARY_OK"' in output.stdout
    assert '"mode": "' + mode + '"' in output.stdout
