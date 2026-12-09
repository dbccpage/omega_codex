"""Declared console help routes without root conftest or legacy import aliases.

These subprocess controls load explicit checkout packages. An installed-wheel
consumer must separately supply the wheel target and its actual entry points.
The invoking interpreter supplies third-party dependencies, including its user
site; Omega origins and forbidden imports are checked independently below.
"""

from __future__ import annotations

import os
import subprocess
import sys
from pathlib import Path

import pytest
import tomllib

CONSOLE_PROBE = r'''
import importlib
import importlib.abc
import importlib.machinery
import json
import os
from pathlib import Path
import subprocess
import sys

root, name, target = sys.argv[1:]
root = Path(root).resolve()
assert not any(key == 'conftest' or key.endswith('.conftest') for key in sys.modules)

class ExplicitOmegaPackages(importlib.abc.MetaPathFinder):
    def find_spec(self, fullname, path=None, target=None):
        if fullname.split('.')[0] == 'omega_engine_projects' or fullname == 'conftest' or fullname.endswith('.conftest'):
            raise ModuleNotFoundError('LEGACY_OR_CONFTEST_UNAVAILABLE:' + fullname)
        if fullname.split('.')[0].startswith('omega_engine'):
            return importlib.machinery.PathFinder.find_spec(fullname, [str(root)] if path is None else path)

sys.meta_path.insert(0, ExplicitOmegaPackages())

def guard(event, args):
    if event == 'socket.connect':
        raise RuntimeError('CONSOLE_NETWORK_FORBIDDEN')
    if event == 'import' and args[0].split('.')[0] in {'openai', 'anthropic', 'ollama'}:
        raise RuntimeError('CONSOLE_PROVIDER_IMPORT_FORBIDDEN')
    if event == 'open' and isinstance(args[0], (str, bytes)) and Path(os.fsdecode(args[0])).name.casefold() == '.env':
        raise RuntimeError('CONSOLE_ENV_DISCOVERY_FORBIDDEN')
    if event == 'subprocess.Popen':
        # Python's Windows platform metadata may ask cmd for the OS version.
        argv = args[1]
        rendered = argv if isinstance(argv, str) else subprocess.list2cmdline(list(argv))
        command = str(Path(os.environ.get('SystemRoot', 'C:/Windows')) / 'System32/cmd.exe')
        forms = {command + ' /c ver', '"' + command + '" /c ver',
                 command + ' /c "ver"', '"' + command + '" /c "ver"'}
        allowed = (os.name == 'nt' and args[0] and Path(args[0]).resolve() == Path(command).resolve()
                   and rendered.casefold() in {form.casefold() for form in forms})
        if not allowed:
            raise RuntimeError('CONSOLE_SUBPROCESS_FORBIDDEN:' + str(rendered))

sys.addaudithook(guard)
if name == 'negative-control':
    for module in ('omega_engine_projects.mssn_sn_symgam', 'conftest'):
        try:
            importlib.import_module(module)
        except ModuleNotFoundError as error:
            assert str(error) == 'LEGACY_OR_CONFTEST_UNAVAILABLE:' + module.split('.')[0]
        else:
            raise AssertionError('import fence did not reject ' + module)
else:
    module, attribute = target.split(':')
    entry = getattr(importlib.import_module(module), attribute)
    sys.argv = [name, '--help']
    try:
        status = entry()
    except SystemExit as error:
        status = error.code
    assert status in (None, 0), status

origins = {}
for module_name, module in tuple(sys.modules.items()):
    if not module_name.split('.')[0].startswith('omega_engine'):
        continue
    assert module_name.split('.')[0] != 'omega_engine_projects'
    paths = ([module.__file__] if getattr(module, '__file__', None) else []) + list(getattr(module, '__path__', ()))
    assert paths, module_name
    assert all(Path(path).resolve().is_relative_to(root) for path in paths), (module_name, paths)
    origins[module_name] = [str(Path(path).resolve().relative_to(root)) for path in paths]
assert not any(key == 'conftest' or key.endswith('.conftest') for key in sys.modules)
print('CONSOLE_BOUNDARY_RECEIPT=' + json.dumps({'script': name, 'origins': origins}, sort_keys=True))
'''


@pytest.fixture(scope="module")
def checkout():
    return next(parent for parent in Path(__file__).resolve().parents if (parent / "pyproject.toml").is_file())


def _run(checkout, tmp_path, name, target):
    environment = {
        key: value for key, value in os.environ.items()
        if not any(word in key.upper() for word in ("TOKEN", "SECRET", "PASSWORD", "API_KEY"))
        and key not in {"PYTEST_ADDOPTS", "PYTEST_PLUGINS", "PYTHONPATH"}
    }
    environment["OMEGA_CREDENTIAL_DISCOVERY"] = "off"
    result = subprocess.run(
        [sys.executable, "-E", "-B", "-c", CONSOLE_PROBE, str(checkout), name, target],
        cwd=tmp_path, env=environment, capture_output=True, text=True, encoding="utf-8", timeout=45,
        check=False,
    )
    assert result.returncode == 0, result.stderr
    assert "CONSOLE_BOUNDARY_RECEIPT=" in result.stdout
    assert not list(tmp_path.iterdir())
    return result.stdout


@pytest.mark.parametrize("script", ("pfp", "symbol-game", "level-engine"))
def test_declared_console_help_has_explicit_package_origins(checkout, tmp_path, script):
    metadata = tomllib.loads((checkout / "pyproject.toml").read_text(encoding="utf-8"))
    output = _run(checkout, tmp_path, script, metadata["project"]["scripts"][script])
    assert "usage:" in output.lower()
    assert "--help" in output


def test_import_fence_rejects_legacy_alias_and_conftest(checkout, tmp_path):
    _run(checkout, tmp_path, "negative-control", "unused:unused")
