"""Infrastructure adapters for the paper-rules ports.

Importing this package registers the native paper-rules adapter.
"""

from anomalon.omega_engine.research_papers.infrastructure.rules.filesystem_package_reader import (
    FilesystemPackageReader,
)
from anomalon.omega_engine.research_papers.infrastructure.rules.rust_paper_rules import RustPaperRules

__all__ = ["FilesystemPackageReader", "RustPaperRules"]
