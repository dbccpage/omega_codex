"""Seven fake-tool dispatch controls; no real venv/install/native/Lean actions."""
from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

GIT_BASH = Path("C:/Program Files/Git/bin/bash.exe")


def source_root():
    for parent in Path(__file__).resolve().parents:
        if (parent / "pyproject.toml").is_file():
            return parent
    raise RuntimeError("test source checkout missing")


def real_python312():
    """The fake tool must run on a real Python 3.12 (the probe is synthetic on top)."""
    if sys.version_info[:2] == (3, 12):
        return Path(sys.executable)
    found = shutil.which("python3.12")
    return Path(found) if found else None


def bash_path(path):
    path = path.resolve()
    if os.name != "nt":
        return path.as_posix()
    if len(path.drive) != 2 or path.drive[1] != ":":
        raise ValueError("fixture requires a local Windows drive")
    return "/" + path.drive[0].lower() + "/" + "/".join(path.parts[1:])


FAKE_TOOL = r'''
import json,os,sys
from pathlib import Path
tool,args=sys.argv[1],sys.argv[2:]
root=Path(os.environ["WR06_ROOT"])
record={"tool":tool,"argv":args}
if tool=="venv_python" and args and args[0]=="-c":
    record["real_python"]=list(sys.version_info[:3])
    record["synthetic_minor"]=json.loads((root/"venv_minor.json").read_text())
    record["forced_probe_failure"]=os.environ["WR06_PROBE_FAILURE"]=="1"
with (root/"commands.jsonl").open("a",encoding="utf-8") as stream:
    stream.write(json.dumps(record)+"\n")
def refuse():
    raise SystemExit("WR06_FAKE_TOOL_REFUSED")
def create(minor,destination):
    if destination!=".venv" or (root/".venv").exists(): refuse()
    target=root/".venv/bin/python"
    target.parent.mkdir(parents=True)
    target.write_bytes((root/"venv_python_template").read_bytes())
    target.chmod(0o755)
    (root/"venv_minor.json").write_text(json.dumps(minor),encoding="utf-8")
if tool=="uv":
    if os.environ["WR06_HAS_UV"]!="1": refuse()
    if len(args)==4 and args[:3]==["venv",".venv","--python"] and args[3] in {"3.11","3.12"}:
        create(int(args[3].split(".")[1]),args[1])
    elif args in (["lock","--check"],["sync","--locked","--python",".venv/bin/python","--extra","dev"]):
        pass
    else:
        refuse()
elif tool in {"python3.12","python3"}:
    if args!=["-m","venv",".venv"]: refuse()
    create(12 if tool=="python3.12" else 11,args[-1])
elif tool=="venv_python":
    minor=json.loads((root/"venv_minor.json").read_text())
    if len(args)==2 and args[0]=="-c":
        if os.environ["WR06_PROBE_FAILURE"]=="1": raise SystemExit(7)
        # Execute the actual script's tiny probe on real Python3.12, with an
        # explicitly synthetic tuple. This is not a Python3.11 compatibility run.
        sys.version_info=(3,minor)
        exec(compile(args[1],"<owned-bootstrap-version-probe>","exec"))
    elif args==["--version"]:
        print("Python synthetic 3."+str(minor))
    elif args!=["-m","pip","install","-e",".[dev]"]:
        refuse()
elif tool=="cargo":
    if args==["--version"]: print("cargo synthetic")
    elif args!=["build","-j","1","--manifest-path","omega_engine/crates_rs/Cargo.toml","-p","omega_symbol_game"]:
        refuse()
elif tool=="lake":
    if args!=["--version"]: refuse()
    print("lake synthetic")
else:
    refuse()
'''

LAUNCHER = r'''
set -euo pipefail
uv() { "$WR06_REAL_PYTHON" -I -S -B "$WR06_FAKE_TOOL" uv "$@"; }
python3() { "$WR06_REAL_PYTHON" -I -S -B "$WR06_FAKE_TOOL" python3 "$@"; }
python3.12() { "$WR06_REAL_PYTHON" -I -S -B "$WR06_FAKE_TOOL" python3.12 "$@"; }
pip() { "$WR06_REAL_PYTHON" -I -S -B "$WR06_FAKE_TOOL" pip "$@"; }
cargo() { "$WR06_REAL_PYTHON" -I -S -B "$WR06_FAKE_TOOL" cargo "$@"; }
lake() { "$WR06_REAL_PYTHON" -I -S -B "$WR06_FAKE_TOOL" lake "$@"; }
command() {
  if [ "$#" -ge 2 ] && [ "$1" = "-v" ] && [ "$2" = "uv" ] && [ "$WR06_HAS_UV" = "0" ]; then
    return 1
  fi
  builtin command "$@"
}
source "$WR06_BOOTSTRAP"
'''


def wrapper(tool):
    return '#!/bin/sh\nexec "$WR06_REAL_PYTHON" -I -S -B "$WR06_FAKE_TOOL" ' + tool + ' "$@"\n'


@pytest.mark.parametrize(
    "use_uv,existing,minor,probe_failure",
    [
        (True, False, 12, False),
        (False, False, 12, False),
        (True, True, 12, False),
        (False, True, 12, False),
        (True, True, 11, False),
        (False, True, 11, False),
        (True, True, 12, True),
    ],
    ids=["fresh-uv", "fresh-fallback", "existing-uv", "existing-fallback", "wrong-uv", "wrong-fallback", "probe-failed"],
)
def test_bootstrap_fake_tool_dispatch(tmp_path, use_uv, existing, minor, probe_failure):
    bash = str(GIT_BASH) if os.name == "nt" else shutil.which("bash")
    if bash is None or (os.name == "nt" and not GIT_BASH.is_file()):
        pytest.skip("requires bash (Git Bash on Windows)")
    real_python = real_python312()
    if real_python is None:
        pytest.skip("requires a real Python 3.12 to run the fake tool")
    root = tmp_path / "owned-checkout"
    scripts, binary = root / "scripts", root / "fake-bin"
    scripts.mkdir(parents=True)
    binary.mkdir()
    bootstrap = scripts / "bootstrap_linux.sh"
    bootstrap.write_bytes((source_root() / "scripts/bootstrap_linux.sh").read_bytes())
    controller = root / "fake_tool.py"
    controller.write_text(FAKE_TOOL, encoding="utf-8")
    launcher = root / "launcher.sh"
    launcher.write_text(LAUNCHER, encoding="utf-8", newline="\n")
    template = root / "venv_python_template"
    template.write_text(wrapper("venv_python"), encoding="utf-8", newline="\n")
    for tool in ("uv", "python3", "python3.12", "pip", "cargo", "lake"):
        target = binary / tool
        target.write_text(wrapper(tool), encoding="utf-8", newline="\n")
        target.chmod(0o755)
    sentinel = root / "keep.txt"
    sentinel.write_bytes(b"owned fixture sentinel")
    original_python = None
    if existing:
        python = root / ".venv/bin/python"
        python.parent.mkdir(parents=True)
        python.write_bytes(template.read_bytes())
        python.chmod(0o755)
        original_python = python.read_bytes()
        (root / "venv_minor.json").write_text(json.dumps(minor), encoding="utf-8")
    allowed = ("SYSTEMROOT", "WINDIR", "COMSPEC", "SYSTEMDRIVE", "TEMP", "TMP", "USERPROFILE", "APPDATA", "LOCALAPPDATA")
    env = {name: os.environ[name] for name in allowed if name in os.environ}
    env.update(
        PATH=bash_path(binary) + ":/usr/bin:/bin",
        BASH_ENV="", ENV="", OMEGA_CREDENTIAL_DISCOVERY="off",
        WR06_ROOT=root.as_posix(), WR06_FAKE_TOOL=controller.as_posix(),
        WR06_REAL_PYTHON=real_python.as_posix(),
        WR06_BOOTSTRAP=bash_path(bootstrap), WR06_HAS_UV="1" if use_uv else "0",
        WR06_PROBE_FAILURE="1" if probe_failure else "0",
    )
    result = subprocess.run(
        [bash, "--noprofile", "--norc", bash_path(launcher)],
        cwd=root, env=env, capture_output=True, text=True, timeout=15, check=False,
    )
    (root / "stdout.txt").write_text(result.stdout, encoding="utf-8")
    (root / "stderr.txt").write_text(result.stderr, encoding="utf-8")
    log = root / "commands.jsonl"
    assert log.is_file(), result.stderr
    rows = [json.loads(line) for line in log.read_text(encoding="utf-8").splitlines()]
    assert "WR06_FAKE_TOOL_REFUSED" not in result.stderr
    probes = [i for i, row in enumerate(rows) if row["tool"] == "venv_python" and row["argv"][:1] == ["-c"]]
    installs = [
        i for i, row in enumerate(rows)
        if row["argv"][:2] == ["pip", "install"]
        or row["argv"][:3] == ["-m", "pip", "install"]
        or (row["tool"] == "uv" and row["argv"][:2] == ["sync", "--locked"])
    ]
    lock_checks = [i for i, row in enumerate(rows) if row["tool"] == "uv" and row["argv"] == ["lock", "--check"]]
    uv_pip = [row for row in rows if row["tool"] == "uv" and row["argv"][:1] == ["pip"]]
    builds = [i for i, row in enumerate(rows) if row["tool"] == "cargo" and row["argv"][:1] == ["build"]]
    creations = [row for row in rows if row["argv"][:1] == ["venv"] or row["argv"][:2] == ["-m", "venv"]]
    assert len(probes) == 1
    assert rows[probes[0]]["real_python"][:2] == [3, 12]
    assert sentinel.read_bytes() == b"owned fixture sentinel"
    if existing:
        assert creations == []
        assert (root / ".venv/bin/python").read_bytes() == original_python
    elif use_uv:
        assert creations == [{"tool": "uv", "argv": ["venv", ".venv", "--python", "3.12"]}]
    else:
        assert creations == [{"tool": "python3.12", "argv": ["-m", "venv", ".venv"]}]
    if minor != 12 or probe_failure:
        assert result.returncode == 1
        assert "requires Python 3.12" in result.stderr
        assert installs == [] and builds == [] and lock_checks == []
    else:
        assert result.returncode == 0, result.stderr
        assert len(installs) == len(builds) == 1
        assert probes[0] < installs[0] < builds[0]
        assert uv_pip == []
        if use_uv:
            # uv path: lock check, then a locked sync; never `uv pip install -e`.
            assert len(lock_checks) == 1
            assert probes[0] < lock_checks[0] < installs[0]
            assert rows[installs[0]]["argv"] == ["sync", "--locked", "--python", ".venv/bin/python", "--extra", "dev"]
        else:
            assert lock_checks == []
            assert rows[installs[0]]["argv"][-2:] == ["-e", ".[dev]"]
