"""Domain models and ports for the research-paper workbench.

AuthorityEffect: None.
"""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from anomalon.omega_engine.research_papers.domain.workbench.boundary import PaperFolderFacts, SourceLoad, VerifierExecution
    from anomalon.omega_engine.research_papers.domain.workbench.codec import fraction_text, to_jsonable
    from anomalon.omega_engine.research_papers.domain.workbench.models import DemoCase, DemoReport, DemoRun, PaperRecord, SourceDescriptor
    from anomalon.omega_engine.research_papers.domain.workbench.ports import PaperInventoryPort, ReceiptStorePort, RepositoryRootPort, SourceLoaderPort, VerifierPort

__all__ = ['DemoCase', 'DemoReport', 'DemoRun', 'PaperFolderFacts', 'PaperInventoryPort', 'PaperRecord', 'ReceiptStorePort', 'RepositoryRootPort', 'SourceDescriptor', 'SourceLoad', 'SourceLoaderPort', 'VerifierExecution', 'VerifierPort', 'fraction_text', 'to_jsonable']

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    'PaperFolderFacts': ('anomalon.omega_engine.research_papers.domain.workbench.boundary', 'PaperFolderFacts'),
    'SourceLoad': ('anomalon.omega_engine.research_papers.domain.workbench.boundary', 'SourceLoad'),
    'VerifierExecution': ('anomalon.omega_engine.research_papers.domain.workbench.boundary', 'VerifierExecution'),
    'fraction_text': ('anomalon.omega_engine.research_papers.domain.workbench.codec', 'fraction_text'),
    'to_jsonable': ('anomalon.omega_engine.research_papers.domain.workbench.codec', 'to_jsonable'),
    'DemoCase': ('anomalon.omega_engine.research_papers.domain.workbench.models', 'DemoCase'),
    'DemoReport': ('anomalon.omega_engine.research_papers.domain.workbench.models', 'DemoReport'),
    'DemoRun': ('anomalon.omega_engine.research_papers.domain.workbench.models', 'DemoRun'),
    'PaperRecord': ('anomalon.omega_engine.research_papers.domain.workbench.models', 'PaperRecord'),
    'SourceDescriptor': ('anomalon.omega_engine.research_papers.domain.workbench.models', 'SourceDescriptor'),
    'PaperInventoryPort': ('anomalon.omega_engine.research_papers.domain.workbench.ports', 'PaperInventoryPort'),
    'ReceiptStorePort': ('anomalon.omega_engine.research_papers.domain.workbench.ports', 'ReceiptStorePort'),
    'RepositoryRootPort': ('anomalon.omega_engine.research_papers.domain.workbench.ports', 'RepositoryRootPort'),
    'SourceLoaderPort': ('anomalon.omega_engine.research_papers.domain.workbench.ports', 'SourceLoaderPort'),
    'VerifierPort': ('anomalon.omega_engine.research_papers.domain.workbench.ports', 'VerifierPort'),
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
