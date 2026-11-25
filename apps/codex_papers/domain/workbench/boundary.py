"""Load results and filesystem facts admitted into the workbench domain.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
from types import ModuleType
from typing import Optional

from apps.codex_papers.domain.workbench.codec import require_count, require_flag
from apps.codex_papers.domain.workbench.models import SourceDescriptor


@dataclass(frozen=True)
class PaperFolderFacts:
    """Filesystem facts collected outside the domain and handed in as values."""

    is_directory: bool
    readme_present: bool
    python_file_count: int
    lean_file_count: int
    verifier_present: bool

    def __post_init__(self) -> None:
        require_flag(self.is_directory, "is_directory")
        require_flag(self.readme_present, "readme_present")
        require_flag(self.verifier_present, "verifier_present")
        require_count(self.python_file_count, "python_file_count")
        require_count(self.lean_file_count, "lean_file_count")

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.is_directory == other.is_directory
            and self.readme_present == other.readme_present
            and self.python_file_count == other.python_file_count
            and self.lean_file_count == other.lean_file_count
            and self.verifier_present == other.verifier_present
        )

    def __hash__(self) -> int:
        return hash(
            (
                type(self),
                self.is_directory,
                self.readme_present,
                self.python_file_count,
                self.lean_file_count,
                self.verifier_present,
            )
        )


@dataclass(frozen=True)
class SourceLoad:
    """The result of attempting to load one explicitly declared source file."""

    descriptor: SourceDescriptor
    available: bool
    module: Optional[ModuleType]
    error: Optional[str] = None

    def __post_init__(self) -> None:
        if type(self.descriptor) is not SourceDescriptor:
            raise TypeError("descriptor must be a SourceDescriptor")
        require_flag(self.available, "available")
        if self.module is not None and not isinstance(self.module, ModuleType):
            raise TypeError("module must be a module or None")
        if self.error is not None and type(self.error) is not str:
            raise ValueError("error must be a string or None")
        if self.available and self.module is None:
            raise ValueError("an available source load requires a module")
        if not self.available and self.module is not None:
            raise ValueError("an unavailable source load cannot carry a module")

    @property
    def path(self) -> Path:
        return self.descriptor.relative_path

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.descriptor == other.descriptor
            and self.available == other.available
            and self.module == other.module
            and self.error == other.error
        )

    def __hash__(self) -> int:
        return hash((type(self), self.descriptor, self.available, self.module, self.error))


@dataclass(frozen=True)
class VerifierExecution:
    """Subprocess facts translated at the infrastructure boundary."""

    argv: tuple[str, ...]
    returncode: int
    stdout: str
    stderr: str

    def __post_init__(self) -> None:
        if type(self.argv) is not tuple or any(type(part) is not str or not part for part in self.argv):
            raise ValueError("argv must be a tuple of non-empty strings")
        if type(self.returncode) is not int:
            raise ValueError("returncode must be an int")
        if type(self.stdout) is not str or type(self.stderr) is not str:
            raise ValueError("stdout and stderr must be strings")

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.argv == other.argv
            and self.returncode == other.returncode
            and self.stdout == other.stdout
            and self.stderr == other.stderr
        )

    def __hash__(self) -> int:
        return hash((type(self), self.argv, self.returncode, self.stdout, self.stderr))


__all__ = ["PaperFolderFacts", "SourceLoad", "VerifierExecution"]
