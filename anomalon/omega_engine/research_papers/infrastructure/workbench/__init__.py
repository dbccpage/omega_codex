"""Infrastructure adapters for the research-paper workbench.

AuthorityEffect: None.
"""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from anomalon.omega_engine.research_papers.infrastructure.workbench.paper_inventory import count_source_suffixes, inspect_paper_folder, verifier_present
    from anomalon.omega_engine.research_papers.infrastructure.workbench.receipt_store import FilesystemReceiptStore
    from anomalon.omega_engine.research_papers.infrastructure.workbench.repository_root import locate_repository_root
    from anomalon.omega_engine.research_papers.infrastructure.workbench.source_loader import load_source, require_source
    from anomalon.omega_engine.research_papers.infrastructure.workbench.verifier_runner import run_verifier

__all__ = ['FilesystemReceiptStore', 'count_source_suffixes', 'inspect_paper_folder', 'load_source', 'locate_repository_root', 'require_source', 'run_verifier', 'verifier_present']

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    'count_source_suffixes': ('anomalon.omega_engine.research_papers.infrastructure.workbench.paper_inventory', 'count_source_suffixes'),
    'inspect_paper_folder': ('anomalon.omega_engine.research_papers.infrastructure.workbench.paper_inventory', 'inspect_paper_folder'),
    'verifier_present': ('anomalon.omega_engine.research_papers.infrastructure.workbench.paper_inventory', 'verifier_present'),
    'FilesystemReceiptStore': ('anomalon.omega_engine.research_papers.infrastructure.workbench.receipt_store', 'FilesystemReceiptStore'),
    'locate_repository_root': ('anomalon.omega_engine.research_papers.infrastructure.workbench.repository_root', 'locate_repository_root'),
    'load_source': ('anomalon.omega_engine.research_papers.infrastructure.workbench.source_loader', 'load_source'),
    'require_source': ('anomalon.omega_engine.research_papers.infrastructure.workbench.source_loader', 'require_source'),
    'run_verifier': ('anomalon.omega_engine.research_papers.infrastructure.workbench.verifier_runner', 'run_verifier'),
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
