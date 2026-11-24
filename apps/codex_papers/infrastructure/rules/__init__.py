"""Infrastructure adapters for the paper-rules ports.

Importing this package registers the native paper-rules adapter.
"""

from .filesystem_package_reader import (
    FilesystemPackageReader,
)
from .rust_paper_rules import RustPaperRules

__all__ = ["FilesystemPackageReader", "RustPaperRules"]
