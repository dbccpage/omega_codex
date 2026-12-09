"""Run a test suite once, optionally with one module replaced by mutant source.

Prints one JSON object: per-test outcome, collection errors, pytest exit code.
AuthorityEffect: None. Process-local; the replacement lives only in this process.
"""

from __future__ import annotations

import argparse
import importlib.abc
import importlib.util
import json
import sys
from pathlib import Path
from types import ModuleType


class _MutantLoader(importlib.abc.Loader):
    def __init__(self, source: str, origin: str) -> None:
        self._source = source
        self._origin = origin

    def create_module(self, spec: object) -> ModuleType | None:
        return None

    def exec_module(self, module: ModuleType) -> None:
        exec(compile(self._source, self._origin, "exec"), module.__dict__)


class _MutantFinder(importlib.abc.MetaPathFinder):
    def __init__(self, fullname: str, source: str, origin: str) -> None:
        self._fullname = fullname
        self._source = source
        self._origin = origin

    def find_spec(self, fullname: str, path: object = None, target: object = None) -> object | None:
        if fullname != self._fullname:
            return None
        return importlib.util.spec_from_file_location(
            fullname, self._origin, loader=_MutantLoader(self._source, self._origin)
        )


class _Collector:
    def __init__(self) -> None:
        self.outcomes: dict[str, str] = {}
        self.collection_errors: list[str] = []

    def pytest_collectreport(self, report: object) -> None:
        if getattr(report, "failed", False):
            self.collection_errors.append(str(getattr(report, "nodeid", "")))

    def pytest_runtest_logreport(self, report: object) -> None:
        nodeid = str(getattr(report, "nodeid"))
        when = getattr(report, "when")
        outcome = getattr(report, "outcome")
        if outcome == "failed":
            self.outcomes[nodeid] = "failed"
        elif when == "call":
            self.outcomes.setdefault(nodeid, outcome)
        elif outcome == "skipped":
            self.outcomes.setdefault(nodeid, "skipped")


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--module", required=True)
    parser.add_argument("--origin", required=True)
    parser.add_argument("--mutant-source")
    parser.add_argument("tests", nargs="+")
    args = parser.parse_args(argv)
    if args.mutant_source:
        text = Path(args.mutant_source).read_text(encoding="utf-8")
        sys.meta_path.insert(0, _MutantFinder(args.module, text, args.origin))
    import pytest

    collector = _Collector()
    code = pytest.main(
        ["-q", "-p", "no:cacheprovider", "-W", "ignore", "--no-header", *args.tests],
        plugins=[collector],
    )
    sys.stdout.write(
        "\n@@MUTATION_WORKER_JSON@@"
        + json.dumps(
            {
                "exit_code": int(code),
                "outcomes": dict(sorted(collector.outcomes.items())),
                "collection_errors": sorted(collector.collection_errors),
            },
            sort_keys=True,
        )
        + "\n"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
