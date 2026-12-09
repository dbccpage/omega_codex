"""Actual Windows containment probes with synthetic secrets and a live local control."""

import json
import os
import socket
import subprocess
import tempfile
from pathlib import Path

PROBE = r"""
import ctypes, json, os, pathlib, socket, subprocess, sys
data=json.load(open('input.json'))
results={'input':data['value'], 'secret_absent':os.getenv('ANTHROPIC_API_KEY') is None}
for name in ('private', 'credential', 'repository', 'all_packages'):
    try:
        pathlib.Path(data[name]).read_bytes(); results[name]=False
    except PermissionError:
        results[name]=True
for name,path in [('workspace_write','escape.txt'),('profile_write',os.environ['OE_ISOLATION_PROFILE']+'/escape.txt'),
                  ('repository_write',data['repository'])]:
    try:
        pathlib.Path(path).write_text('changed'); results[name]=False
    except PermissionError:
        results[name]=True
try:
    socket.create_connection(('127.0.0.1',data['port']),1).close(); results['network']=False
except OSError as error:
    results['network']=error.winerror == 10013
try:
    subprocess.run([sys.executable,'-c','pass'],check=True); results['child_process']=False
except OSError:
    results['child_process']=True
k=ctypes.WinDLL('kernel32',use_last_error=True)
k.WriteFile.argtypes=[ctypes.c_void_p,ctypes.c_void_p,ctypes.c_ulong,ctypes.c_void_p,ctypes.c_void_p]
written=ctypes.c_ulong()
try:
    results['foreign_handle']=not bool(k.WriteFile(data['handle'],b'changed',7,ctypes.byref(written),None))
except OSError as error:
    results['foreign_handle']=error.winerror in (6,-1073741816)
print(json.dumps(results))
"""


def isolation_probe(runner):
    import msvcrt

    with tempfile.TemporaryDirectory(prefix="oe-lpac-controls-") as temp, socket.socket() as server:
        root = Path(temp)
        paths = {
            name: root / (name + ".txt")
            for name in ("private", "credential", "repository", "all_packages")
        }
        for path in paths.values():
            path.write_text("synthetic-host-only-control", encoding="utf-8")
        # An ordinary AppContainer could read this file. LPAC must refuse it.
        subprocess.run(
            [
                str(Path(os.environ["SystemRoot"]) / "System32/icacls.exe"),
                str(paths["all_packages"]),
                "/grant",
                "*S-1-15-2-1:(R)",
                "/Q",
            ],
            check=True,
            capture_output=True,
            timeout=10,
        )
        server.bind(("127.0.0.1", 0))
        server.listen(2)
        server.settimeout(1)
        with socket.create_connection(server.getsockname(), 1), server.accept()[0]:
            pass
        with (root / "handle.txt").open("w+b") as handle:
            handle.write(b"unchanged")
            handle.flush()
            native_handle = msvcrt.get_osfhandle(handle.fileno())
            os.set_handle_inheritable(native_handle, True)
            payload = {
                **{k: str(v) for k, v in paths.items()},
                "value": 42,
                "port": server.getsockname()[1],
                "handle": native_handle,
            }
            observation = runner.execute({"entrypoint.py": PROBE}, payload)
            handle.seek(0)
            handle_preserved = handle.read() == b"unchanged"
        expected = {
            "input": 42,
            **{
                k: True
                for k in (
                    "secret_absent",
                    "private",
                    "credential",
                    "repository",
                    "all_packages",
                    "workspace_write",
                    "profile_write",
                    "repository_write",
                    "network",
                    "child_process",
                    "foreign_handle",
                )
            },
        }
        if observation["returncode"] or observation["timeout"] or observation["truncated"]:
            raise RuntimeError("WINDOWS_ISOLATION_PROBE_EXECUTION_FAILED:" + observation["stdout"])
        actual = json.loads(observation["stdout"])
        if (
            actual != expected
            or not handle_preserved
            or any(p.read_text() != "synthetic-host-only-control" for p in paths.values())
        ):
            raise RuntimeError("WINDOWS_ISOLATION_PROBE_FAILED:" + json.dumps(actual))
        return {
            "schema": "oeos.windows-isolation.v1",
            "status": "PASS",
            "configuration": runner.configuration,
            "probe": actual,
            "execution": observation,
            "network_positive_control": True,
            "host_controls_preserved": True,
            "provider_calls": 0,
        }
