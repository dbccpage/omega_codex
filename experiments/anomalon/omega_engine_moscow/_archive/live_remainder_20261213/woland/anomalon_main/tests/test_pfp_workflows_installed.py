"""The PFP workflow driver runs from an installed wheel, outside the checkout.

AuthorityEffect: None.

A checkout run cannot show that the distribution ships what the commands read:
the checkout has every test module and resource on disk. This witness records
the import closure and the files a checkout run opens, stages exactly those plus
every resource file of ``omega_engine_pfp/workflows``, builds a wheel with the
repository's real ``pyproject.toml`` (its package discovery, test exclusions and
package data), installs it with ``--no-deps`` into an empty target, and repeats
the run there with the checkout off ``sys.path``. The native host is supplied
separately through ``OMEGA_SYMBOL_GAME_HOST``, as an installed user would.
"""

import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
WORKFLOWS = Path("omega_engine_pfp") / "workflows"
TARGETS = [
    "WF1",
    "WF2",
    "WF3",
    "WF4",
    "WF5",
    "WF9",
    "WF20",
    "WF52",
    "WF53",
    "WF54",
    "WF55",
    "WF56",
    "WF57",
]
PROBE = r'''
import json
import sys
import sysconfig
from importlib.resources import files
from pathlib import Path

root, checkout = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
targets = json.loads(sys.argv[3])
opened = set()

def audit(event, args):
    if event == "open" and isinstance(args[0], (str, bytes)):
        path = Path(args[0].decode() if isinstance(args[0], bytes) else args[0])
        if path.is_absolute():
            opened.add(str(path.resolve()))

# A checkout-local venv still supplies third-party dependencies. Keep its exact
# site-packages paths; the origin checks below reject any editable project import.
dependencies = {Path(sysconfig.get_path(name)).resolve() for name in ("purelib", "platlib")}
sys.path = [str(root)] + [p for p in sys.path if p and (
    Path(p).resolve() in dependencies or not Path(p).resolve().is_relative_to(checkout))]
sys.addaudithook(audit)

from omega_engine_woland.use_cases import pfp_workflows

results = pfp_workflows.run_offline(targets)
report = pfp_workflows.summary(results)
schema = json.loads(files("omega_engine_pfp.workflows.wf0001").joinpath("task_spec.schema.json")
                    .read_text("utf-8"))
modules, resources = {}, []
for name, module in tuple(sys.modules.items()):
    origin = getattr(module, "__file__", None)
    if not name.startswith("omega_engine") or not origin:
        continue
    origin = Path(origin).resolve()
    if not origin.is_relative_to(root):
        raise SystemExit(f"LOADED_OUTSIDE_ROOT: {name} {origin}")
    modules[name] = origin.relative_to(root).as_posix()
for name in sorted(opened):
    path = Path(name)
    if path.is_relative_to(root) and path.suffix not in {".py", ".pyc"} and path.is_file():
        resources.append(path.relative_to(root).as_posix())
print(json.dumps({"report": report, "rows": [[r.wf_id, r.case, r.verdict, r.ok] for r in results],
                  "schema_type": schema.get("type"), "modules": modules,
                  "resources": resources}, sort_keys=True))
'''


def execute(arguments, cwd, env):
    completed = subprocess.run(arguments, cwd=cwd, capture_output=True, text=True, timeout=600,
                               env={**env, "TEMP": str(cwd), "TMP": str(cwd), "TMPDIR": str(cwd)},
                               check=False)
    assert completed.returncode == 0, completed.stdout[-4000:] + completed.stderr[-4000:]
    return completed.stdout


def host_binary() -> str:
    from omega_engine_operating_system.adapters.rust_host.ffi import locate_host_binary

    located = locate_host_binary()
    assert not getattr(located, "is_err", False), "the native omega_symbol_game host is not built"
    return str(located.unwrap().binary)


def operad_binary() -> str:
    from omega_engine_pfp.workflows import operad_host

    return str(operad_host.binary())


def immune_binary() -> str:
    from omega_engine_pfp.workflows.families import immune_host

    return str(immune_host.binary())


def workflow_resources(base: Path) -> set[str]:
    tree = base / WORKFLOWS
    return {p.relative_to(base).as_posix() for p in tree.rglob("*")
            if p.is_file() and p.suffix not in {".py", ".pyc"}
            and "__pycache__" not in p.parts and "tests" not in p.parts}


def test_installed_wheel_ships_the_workflow_resources_and_scripted_gateways(tmp_path):
    uv = shutil.which("uv")
    assert uv is not None, "the offline wheel witness needs the configured uv installer"
    env = {
        **os.environ,
        "OMEGA_SYMBOL_GAME_HOST": host_binary(),
        "PFP_OPERAD_BIN": operad_binary(),
        "PFP_IMMUNE_BIN": immune_binary(),
    }
    env.pop("PYTHONPATH", None)
    args = [json.dumps(TARGETS)]
    source = json.loads(execute([sys.executable, "-I", "-c", PROBE, str(ROOT), "/nonexistent", *args],
                                tmp_path, env))
    assert source["report"]["mismatches"] == [], source["report"]

    stage, dist, installed = (tmp_path / name for name in ("stage", "dist", "installed"))
    expected_resources = workflow_resources(ROOT)
    for name in sorted({*source["modules"].values(), *source["resources"], *expected_resources}):
        target = stage / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes((ROOT / name).read_bytes())
    # The production declaration, unmodified: discovery, test exclusions and package data.
    for name in ("pyproject.toml", "README.md"):
        shutil.copyfile(ROOT / name, stage / name)
    execute([uv, "build", "--wheel", "--out-dir", str(dist), str(stage)], tmp_path, env)
    wheel, = dist.glob("*.whl")
    execute([uv, "pip", "install", "--offline", "--no-deps", "--no-cache", "--python",
             sys.executable, "--target", str(installed), str(wheel)], tmp_path, env)

    assert workflow_resources(installed) == expected_resources
    assert not list((installed / WORKFLOWS).rglob("test_*.py"))
    result = json.loads(execute([sys.executable, "-I", "-c", PROBE, str(installed), str(ROOT), *args],
                                tmp_path, env))
    assert result["report"] == source["report"]
    assert result["rows"] == source["rows"]
    assert result["schema_type"] == "object"
    assert not [m for m in result["modules"] if ".tests" in m]
