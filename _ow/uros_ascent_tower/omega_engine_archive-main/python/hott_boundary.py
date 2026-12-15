"""Homotopy Type Theory (HoTT) discipline boundaries.

Defines authority records as dependent pairs (value + path equivalence witness).
"""

from typing import Any, Callable
from omega_types.terminal import AuthorityTerminal


class PathWitness:
    """Certified path/equivalence between two objects source and target."""

    def __init__(self, source: Any, target: Any, certificate: Any) -> None:
        self.source = source
        self.target = target
        self.certificate = certificate

    def __repr__(self) -> str:
        return f"PathWitness({self.source!r} == {self.target!r})"


class DependentPair:
    """Dependent pair Sigma(x : A) B(x) with validation."""

    def __init__(
        self, first: Any, second: Any, B_pred: Callable[[Any, Any], bool]
    ) -> None:
        self.first = first
        self.second = second
        if not B_pred(first, second):
            raise TypeError(
                f"Second element {second} fails dependent predicate B({first})"
            )

    def __repr__(self) -> str:
        return f"DependentPair({self.first!r}, {self.second!r})"


class AuthorityRecord:
    """The authority record: Dependent pair of AuthorityTerminal + PathWitness."""

    def __init__(self, terminal: AuthorityTerminal, path_witness: PathWitness) -> None:
        self.terminal = terminal
        self.path_witness = path_witness

        # Ensure that the path witness target matches the authority terminal token
        if path_witness.target != terminal.token:
            raise ValueError(
                f"Authority record mismatch: witness target {path_witness.target} does not match terminal token {terminal.token}"
            )

    def __repr__(self) -> str:
        return (
            f"AuthorityRecord(terminal={self.terminal!r}, path={self.path_witness!r})"
        )


class ContractibleWitness:
    """Witness that a space is contractible (unique center and paths to it)."""

    def __init__(
        self, center: Any, path_to_center_func: Callable[[Any], PathWitness]
    ) -> None:
        self.center = center
        self.path_to_center_func = path_to_center_func

    def get_path_to_center(self, x: Any) -> PathWitness:
        return self.path_to_center_func(x)
