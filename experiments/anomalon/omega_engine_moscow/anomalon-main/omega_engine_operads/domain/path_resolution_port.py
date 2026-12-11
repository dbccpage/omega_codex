"""Confined path resolution input port."""

from os import PathLike
from typing import Protocol
from omega_engine_operations.domain.rop.result import Result
from .path_resolution_error import PathResolutionError


class PathResolutionPort(Protocol):
    def resolve(
        self, root: PathLike[str], target: PathLike[str] | str
    ) -> Result[PathLike[str], PathResolutionError]: ...
