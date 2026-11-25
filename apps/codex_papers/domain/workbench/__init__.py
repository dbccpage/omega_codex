"""Domain models and ports for the research-paper workbench.

AuthorityEffect: None.
"""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from apps.codex_papers.domain.workbench.boundary import PaperFolderFacts, SourceLoad, VerifierExecution
    from apps.codex_papers.domain.workbench.codec import fraction_text, to_jsonable
    from apps.codex_papers.domain.workbench.models import DemoCase, DemoReport, DemoRun, PaperRecord, SourceDescriptor
    from apps.codex_papers.domain.workbench.ports import PaperInventoryPort, ReceiptStorePort, RepositoryRootPort, SourceLoaderPort, VerifierPort

__all__ = ['DemoCase', 'DemoReport', 'DemoRun', 'PaperFolderFacts', 'PaperInventoryPort', 'PaperRecord', 'ReceiptStorePort', 'RepositoryRootPort', 'SourceDescriptor', 'SourceLoad', 'SourceLoaderPort', 'VerifierExecution', 'VerifierPort', 'fraction_text', 'to_jsonable']

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    'PaperFolderFacts': ('apps.codex_papers.domain.workbench.boundary', 'PaperFolderFacts'),
    'SourceLoad': ('apps.codex_papers.domain.workbench.boundary', 'SourceLoad'),
    'VerifierExecution': ('apps.codex_papers.domain.workbench.boundary', 'VerifierExecution'),
    'fraction_text': ('apps.codex_papers.domain.workbench.codec', 'fraction_text'),
    'to_jsonable': ('apps.codex_papers.domain.workbench.codec', 'to_jsonable'),
    'DemoCase': ('apps.codex_papers.domain.workbench.models', 'DemoCase'),
    'DemoReport': ('apps.codex_papers.domain.workbench.models', 'DemoReport'),
    'DemoRun': ('apps.codex_papers.domain.workbench.models', 'DemoRun'),
    'PaperRecord': ('apps.codex_papers.domain.workbench.models', 'PaperRecord'),
    'SourceDescriptor': ('apps.codex_papers.domain.workbench.models', 'SourceDescriptor'),
    'PaperInventoryPort': ('apps.codex_papers.domain.workbench.ports', 'PaperInventoryPort'),
    'ReceiptStorePort': ('apps.codex_papers.domain.workbench.ports', 'ReceiptStorePort'),
    'RepositoryRootPort': ('apps.codex_papers.domain.workbench.ports', 'RepositoryRootPort'),
    'SourceLoaderPort': ('apps.codex_papers.domain.workbench.ports', 'SourceLoaderPort'),
    'VerifierPort': ('apps.codex_papers.domain.workbench.ports', 'VerifierPort'),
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
