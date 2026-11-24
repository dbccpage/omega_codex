"""Thin unittest re-export of test_computation_road TestCase classes.

Does not execute receipt writing on import or discovery.
"""

from __future__ import annotations

import importlib.util
from pathlib import Path
import sys

CODE_DIR = Path(__file__).resolve().parent.parent


def _load_suite_module():
    if "test_computation_road" in sys.modules:
        return sys.modules["test_computation_road"]
    mod_path = CODE_DIR.joinpath("test_computation_road.py")
    spec = importlib.util.spec_from_file_location("test_computation_road", str(mod_path))
    if spec is None or spec.loader is None:
        raise ImportError(f"Cannot load {mod_path}")
    module = importlib.util.module_from_spec(spec)
    sys.modules["test_computation_road"] = module
    spec.loader.exec_module(module)
    return module


_suite_mod = _load_suite_module()

TestModuleFunctionalInvariants = _suite_mod.TestModuleFunctionalInvariants
TestDoubleRunReplayDeterminism = _suite_mod.TestDoubleRunReplayDeterminism
TestZeroFloatASTScanner = _suite_mod.TestZeroFloatASTScanner
TestClaimHygieneAndTerms = _suite_mod.TestClaimHygieneAndTerms
