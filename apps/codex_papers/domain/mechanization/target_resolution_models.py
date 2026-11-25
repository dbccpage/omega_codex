"""Lean target-resolution values and ports.

File existence is a port. Proof execution stays on Lean4VerifierPort.
This module does not invoke lake.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path
from types import MappingProxyType
from typing import Protocol

from apps.codex_papers.domain.rop import Refusal, Result

EXTERNAL_ROOTS: frozenset[str] = frozenset(
    {
        "Mathlib",
        "Std",
        "Lean",
        "Init",
        "Aesop",
        "Batteries",
        "Qq",
        "Cli",
        "Plausible",
        "ProofWidgets",
        "ImportGraph",
        "LeanSearchClient",
    }
)


def _mapping_key(mapping: Mapping[object, object]) -> tuple[tuple[object, object], ...]:
    return tuple(sorted(mapping.items(), key=lambda item: str(item[0])))


def _freeze_counts(value: Mapping[str, int] | None) -> MappingProxyType:
    if value is None:
        return MappingProxyType({})
    frozen: dict[str, int] = {}
    for key, count in value.items():
        if type(key) is not str or type(count) is not int:
            raise TypeError("unresolvable target counts must map str to int")
        frozen[key] = count
    return MappingProxyType(frozen)


def _freeze_collisions(value: Mapping[str, Sequence[str]] | None) -> MappingProxyType:
    if value is None:
        return MappingProxyType({})
    frozen: dict[str, tuple[str, ...]] = {}
    for key, roots in value.items():
        if type(key) is not str or isinstance(roots, (str, bytes)) or not isinstance(roots, Sequence):
            raise TypeError("collisions must map str to a sequence of str")
        names = tuple(roots)
        if any(type(name) is not str for name in names):
            raise TypeError("collision roots must be strings")
        frozen[key] = names
    return MappingProxyType(frozen)


@dataclass(frozen=True)
class LakeLibSpec:
    """Declared lean_lib specification in a lakefile."""

    name: str
    src_dir: str
    roots: Sequence[str]

    def __post_init__(self) -> None:
        if type(self.name) is not str or type(self.src_dir) is not str:
            raise TypeError("lake lib name and srcDir must be strings")
        if isinstance(self.roots, (str, bytes)) or not isinstance(self.roots, Sequence):
            raise TypeError("lake lib roots must be a sequence of strings")
        roots = tuple(self.roots)
        if any(type(root) is not str for root in roots):
            raise TypeError("lake lib roots must be strings")
        object.__setattr__(self, "roots", roots)

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.name == other.name
            and self.src_dir == other.src_dir
            and self.roots == other.roots
        )

    def __hash__(self) -> int:
        return hash((type(self), self.name, self.src_dir, self.roots))

    def to_dict(self) -> dict[str, object]:
        return {
            "lib": self.name,
            "srcDir": self.src_dir,
            "roots": list(self.roots),
        }


@dataclass(frozen=True)
class TargetResolutionReport:
    """Summary of unbuildable targets and unresolvable roots."""

    unresolvable_targets: Mapping[str, int] | None = None
    total_unresolvable_roots: int = 0
    clean_target_count: int = 0

    def __post_init__(self) -> None:
        if type(self.total_unresolvable_roots) is not int or type(self.clean_target_count) is not int:
            raise TypeError("target resolution counts must be exact ints")
        object.__setattr__(self, "unresolvable_targets", _freeze_counts(self.unresolvable_targets))

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.unresolvable_targets == other.unresolvable_targets
            and self.total_unresolvable_roots == other.total_unresolvable_roots
            and self.clean_target_count == other.clean_target_count
        )

    def __hash__(self) -> int:
        targets = self.unresolvable_targets
        assert targets is not None
        return hash(
            (
                type(self),
                _mapping_key(targets),
                self.total_unresolvable_roots,
                self.clean_target_count,
            )
        )


@dataclass(frozen=True)
class CollisionReport:
    """Report of root modules claimed across differing srcDirs."""

    collisions: Mapping[str, Sequence[str]] | None = None

    def __post_init__(self) -> None:
        object.__setattr__(self, "collisions", _freeze_collisions(self.collisions))

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return self.collisions == other.collisions

    def __hash__(self) -> int:
        collisions = self.collisions
        assert collisions is not None
        return hash((type(self), _mapping_key(collisions)))

    @property
    def has_collisions(self) -> bool:
        collisions = self.collisions
        assert collisions is not None
        return len(collisions) > 0


@dataclass(frozen=True)
class BaselineComparison:
    """Ratchet delta comparison between current state and recorded baseline."""

    new_unbuildable: tuple[str, ...]
    regressed: tuple[str, ...]
    improved: tuple[str, ...]
    new_collisions: tuple[str, ...]

    def __post_init__(self) -> None:
        object.__setattr__(self, "new_unbuildable", tuple(self.new_unbuildable))
        object.__setattr__(self, "regressed", tuple(self.regressed))
        object.__setattr__(self, "improved", tuple(self.improved))
        object.__setattr__(self, "new_collisions", tuple(self.new_collisions))
        for label, names in (
            ("new_unbuildable", self.new_unbuildable),
            ("regressed", self.regressed),
            ("improved", self.improved),
            ("new_collisions", self.new_collisions),
        ):
            if any(type(name) is not str for name in names):
                raise TypeError(f"{label} must be a sequence of strings")

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.new_unbuildable == other.new_unbuildable
            and self.regressed == other.regressed
            and self.improved == other.improved
            and self.new_collisions == other.new_collisions
        )

    def __hash__(self) -> int:
        return hash(
            (
                type(self),
                self.new_unbuildable,
                self.regressed,
                self.improved,
                self.new_collisions,
            )
        )

    @property
    def is_blocking(self) -> bool:
        return bool(self.new_unbuildable or self.regressed or self.new_collisions)


class LeanWorkspacePort(Protocol):
    """Read and write workspace text. The adapter lives in infrastructure."""

    def is_file(self, path: Path) -> bool:
        """Return whether path is an existing file."""
        ...

    def is_dir(self, path: Path) -> bool:
        """Return whether path is an existing directory."""
        ...

    def read_text(self, path: Path) -> str:
        """Read path as UTF-8 text."""
        ...

    def write_text(self, path: Path, text: str) -> None:
        """Replace path with UTF-8 text."""
        ...


class LakefileParserProtocol(Protocol):
    """Protocol for parsing Lean 4 lakefiles."""

    def parse(self, lakefile_path: Path) -> Result[tuple[LakeLibSpec, ...], Refusal]:
        """Parse all declared lean_lib targets."""
        ...


class TargetResolverProtocol(Protocol):
    """Protocol for resolving Lean module paths on disk."""

    def measure(self, root_dir: Path) -> Result[Mapping[str, int], Refusal]:
        """Map each library to its count of unresolvable root files."""
        ...

    def collisions(self, root_dir: Path) -> Result[Mapping[str, tuple[str, ...]], Refusal]:
        """Find modules declared across distinct source directories."""
        ...
