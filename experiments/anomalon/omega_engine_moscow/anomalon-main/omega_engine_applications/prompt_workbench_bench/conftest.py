"""Execute maintained and frozen CLI suites in isolated copied processes.

Versions use unqualified CLI imports. Their conftest files can affect sys.path
during collection, so isolate the maintained suite as well as every archive.
Execute every unittest case; never mutate a sealed capsule.
"""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import pytest

_SCRIPT_DIRECTORY = str(Path(__file__).resolve().parent)
if _SCRIPT_DIRECTORY not in sys.path:
    sys.path.insert(0, _SCRIPT_DIRECTORY)


collect_ignore = ["test-scratch"]


class ArchivedSuite(pytest.File):
    def collect(self):
        yield ArchivedSuiteItem.from_parent(self, name='isolated-frozen-unittest-suite')


class ArchivedSuiteItem(pytest.Item):
    def runtest(self):
        directory = Path(tempfile.mkdtemp(prefix='workbench-archived-suite-'))
        source = self.path.parent
        for member in source.iterdir():
            if member.is_file() and (member.suffix == '.py' or member.name in {'PROTOCOL.md','PROTOCOL_V5.md','PROTOCOL_V6.md','protocol.md','protocol_v5.md','protocol_v6.md'}):
                shutil.copyfile(member, directory/member.name)
        # -E ignores ambient PYTHONPATH; the copied CLI directory owns imports.
        result = subprocess.run([sys.executable, '-B', '-E', '-m', 'unittest', '-v', self.path.stem], cwd=directory, capture_output=True, text=True)
        if result.returncode:
            pytest.fail(f'Archived suite {source} failed in {directory}:\n{result.stdout}\n{result.stderr}')


def pytest_pycollect_makemodule(module_path, parent):
    path = Path(module_path)
    if path.name in {'test_bench.py','test_hard.py'} and (str(path.parent.resolve()) == _SCRIPT_DIRECTORY or (path.parent.name == 'implementation-used' and 'evidence' in path.parts)):
        return ArchivedSuite.from_parent(parent, path=module_path)
    return None
