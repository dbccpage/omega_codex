"""Stages subpackage for paper review swarm.

AuthorityEffect: None.
"""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from .common import _configure_console_utf8, _get_python_runner, _run_cmd, extract_paper_metadata, find_repo_root, resolve_paper_paths
    from .handoff import trigger_autop_handoff, trigger_paper_review_digestion
    from .models import StageResult, SwarmReviewReceipt
    from .orchestrator import run_all
    from .stages_0_to_3 import run_stage_0, run_stage_1, run_stage_2, run_stage_3
    from .stages_4_to_gate import run_republication_gate, run_stage_4, run_stage_5, run_stage_6

__all__ = ['StageResult', 'SwarmReviewReceipt', '_configure_console_utf8', '_get_python_runner', '_run_cmd', 'resolve_paper_paths', 'extract_paper_metadata', 'find_repo_root', 'run_stage_0', 'run_stage_1', 'run_stage_2', 'run_stage_3', 'run_stage_4', 'run_stage_5', 'run_stage_6', 'run_republication_gate', 'trigger_autop_handoff', 'trigger_paper_review_digestion', 'run_all']

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    '_configure_console_utf8': ('.common', '_configure_console_utf8'),
    '_get_python_runner': ('.common', '_get_python_runner'),
    '_run_cmd': ('.common', '_run_cmd'),
    'extract_paper_metadata': ('.common', 'extract_paper_metadata'),
    'find_repo_root': ('.common', 'find_repo_root'),
    'resolve_paper_paths': ('.common', 'resolve_paper_paths'),
    'trigger_autop_handoff': ('.handoff', 'trigger_autop_handoff'),
    'trigger_paper_review_digestion': ('.handoff', 'trigger_paper_review_digestion'),
    'StageResult': ('.models', 'StageResult'),
    'SwarmReviewReceipt': ('.models', 'SwarmReviewReceipt'),
    'run_all': ('.orchestrator', 'run_all'),
    'run_stage_0': ('.stages_0_to_3', 'run_stage_0'),
    'run_stage_1': ('.stages_0_to_3', 'run_stage_1'),
    'run_stage_2': ('.stages_0_to_3', 'run_stage_2'),
    'run_stage_3': ('.stages_0_to_3', 'run_stage_3'),
    'run_republication_gate': ('.stages_4_to_gate', 'run_republication_gate'),
    'run_stage_4': ('.stages_4_to_gate', 'run_stage_4'),
    'run_stage_5': ('.stages_4_to_gate', 'run_stage_5'),
    'run_stage_6': ('.stages_4_to_gate', 'run_stage_6'),
}


def __getattr__(name: str) -> Any:
    target = _LAZY_IMPORTS.get(name)
    if target is not None:
        mod_name, attr_name = target
        mod = importlib.import_module(mod_name, __name__)
        val = getattr(mod, attr_name)
        globals()[name] = val
        return val
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(__all__))
