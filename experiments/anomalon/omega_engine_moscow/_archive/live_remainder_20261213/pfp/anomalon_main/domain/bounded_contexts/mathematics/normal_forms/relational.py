"""Functional dependencies, relational schemas and the classical normal forms.

AuthorityEffect: None.

The checks run in the native host action `relational_normal_form_evaluate`
(`omega_solvers::cert_normal_forms`). This module holds the value objects and
the request shapes. A host refusal raises `ValueError` with the host's message,
as the retired Python checks did; a missing host raises `NativeUnavailable`.
Violation messages render sets in sorted order.
"""

from __future__ import annotations

from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass, field
from typing import Any

from ..exact.native import NativeRefusal, invoke

ACTION = "relational_normal_form_evaluate"


@dataclass(frozen=True)
class FunctionalDependency:
    """A functional dependency X -> Y over attribute names."""

    determinant: frozenset[str]
    dependent: frozenset[str]

    def __post_init__(self) -> None:
        if not self.determinant:
            raise ValueError("Determinant of functional dependency cannot be empty")
        if not self.dependent:
            raise ValueError("Dependent of functional dependency cannot be empty")

    @classmethod
    def from_str(cls, det: str, dep: str) -> FunctionalDependency:
        det_set = frozenset(x.strip() for x in det.split(",") if x.strip())
        dep_set = frozenset(x.strip() for x in dep.split(",") if x.strip())
        return cls(det_set, dep_set)

    def is_trivial(self) -> bool:
        return self.dependent.issubset(self.determinant)

    def __repr__(self) -> str:
        return f"{','.join(sorted(self.determinant))} -> {','.join(sorted(self.dependent))}"


@dataclass(frozen=True)
class RelationalSchema:
    """A relational schema (Attributes, Dependencies, optional Attribute Domains)."""

    attributes: frozenset[str]
    dependencies: frozenset[FunctionalDependency]
    attribute_domains: Mapping[str, str] | None = field(default=None, compare=False, hash=False)

    def attribute_closure(self, attrs: Iterable[str]) -> frozenset[str]:
        return compute_attribute_closure(attrs, self.dependencies)

    def is_superkey(self, attrs: Iterable[str]) -> bool:
        return bool(_call("is_superkey", schema=_schema(self), attributes=sorted(attrs)))

    def candidate_keys(self) -> list[frozenset[str]]:
        """All minimal candidate keys, by increasing size then name order."""
        return [frozenset(key) for key in _call("candidate_keys", schema=_schema(self))]

    def prime_attributes(self) -> frozenset[str]:
        return frozenset(_call("prime_attributes", schema=_schema(self)))


def _call(op: str, **payload: Any) -> Any:
    try:
        return invoke(ACTION, {"op": op, **payload})
    except NativeRefusal as refusal:
        raise ValueError(refusal.message) from refusal


def _fd(dependency: FunctionalDependency) -> dict[str, list[str]]:
    return {"determinant": sorted(dependency.determinant), "dependent": sorted(dependency.dependent)}


def _fds(dependencies: Iterable[FunctionalDependency]) -> list[dict[str, list[str]]]:
    return [_fd(dependency) for dependency in dependencies]


def _from_fd(wire: Mapping[str, Sequence[str]]) -> FunctionalDependency:
    return FunctionalDependency(frozenset(wire["determinant"]), frozenset(wire["dependent"]))


def _schema(schema: RelationalSchema) -> dict[str, Any]:
    domains = schema.attribute_domains
    return {
        "attributes": sorted(schema.attributes),
        "dependencies": _fds(schema.dependencies),
        "attribute_domains": dict(domains) if isinstance(domains, Mapping) else domains,
    }


def _verdict(answer: Sequence[Any]) -> tuple[bool, str | None]:
    return bool(answer[0]), answer[1]


def compute_attribute_closure(
    attributes: Iterable[str], dependencies: Iterable[FunctionalDependency]
) -> frozenset[str]:
    """The attribute closure X^+ under Armstrong's axioms."""
    return frozenset(_call("closure", attributes=sorted(attributes), dependencies=_fds(dependencies)))


def find_candidate_keys(schema: RelationalSchema) -> list[frozenset[str]]:
    return schema.candidate_keys()


def check_1nf(
    schema: RelationalSchema, attribute_domains: Mapping[str, str] | None = None
) -> tuple[bool, str | None]:
    """Non-empty atomic attribute names and atomic declared domains."""
    payload: dict[str, Any] = {"schema": _schema(schema)}
    if attribute_domains is not None:
        payload["attribute_domains"] = (
            dict(attribute_domains) if isinstance(attribute_domains, Mapping) else attribute_domains
        )
    return _verdict(_call("check_1nf", **payload))


def check_2nf(schema: RelationalSchema) -> tuple[bool, str | None]:
    return _verdict(_call("check_2nf", schema=_schema(schema)))


def check_3nf(schema: RelationalSchema) -> tuple[bool, str | None]:
    return _verdict(_call("check_3nf", schema=_schema(schema)))


def check_bcnf(schema: RelationalSchema) -> tuple[bool, str | None]:
    return _verdict(_call("check_bcnf", schema=_schema(schema)))


@dataclass(frozen=True)
class ChaseStep:
    """One substitution step of the relational chase."""

    step_number: int
    fd_applied: FunctionalDependency
    rows_matched: tuple[int, int]
    attribute_equated: str
    old_symbol: str
    new_symbol: str


@dataclass(frozen=True)
class ChaseResult:
    """Whether the dependencies entail a join dependency, with the tableau trace."""

    is_implied: bool | None
    heading: tuple[str, ...]
    components: tuple[tuple[str, ...], ...]
    steps: tuple[ChaseStep, ...]
    initial_tableau: tuple[dict[str, str], ...]
    final_tableau: tuple[dict[str, str], ...]
    distinguished_row_index: int | None
    spurious_tuple_witness: dict[str, str] | None
    status: str = "Accept"

    def __repr__(self) -> str:
        res = (
            "IMPLIED"
            if self.is_implied is True
            else ("NOT_IMPLIED" if self.is_implied is False else "BUDGET_UNKNOWN")
        )
        return f"ChaseResult({res}, status={self.status}, steps={len(self.steps)}, dist_row={self.distinguished_row_index})"


def _chase_result(wire: Mapping[str, Any]) -> ChaseResult:
    steps = tuple(
        ChaseStep(
            step["step_number"],
            _from_fd(step["fd_applied"]),
            (step["rows_matched"][0], step["rows_matched"][1]),
            step["attribute_equated"],
            step["old_symbol"],
            step["new_symbol"],
        )
        for step in wire["steps"]
    )
    return ChaseResult(
        is_implied=wire["is_implied"],
        heading=tuple(wire["heading"]),
        components=tuple(tuple(c) for c in wire["components"]),
        steps=steps,
        initial_tableau=tuple(wire["initial_tableau"]),
        final_tableau=tuple(wire["final_tableau"]),
        distinguished_row_index=wire["distinguished_row_index"],
        spurious_tuple_witness=wire["spurious_tuple_witness"],
        status=wire["status"],
    )


def _keys(candidate_keys: Iterable[Iterable[str]] | None) -> list[list[str]] | None:
    return None if not candidate_keys else [sorted(key) for key in candidate_keys]


def chase_join_dependency(
    heading: Iterable[str],
    dependencies: Iterable[FunctionalDependency],
    components: Sequence[Iterable[str]],
    candidate_keys: Iterable[Iterable[str]] | None = None,
    max_iterations: int = 1000,
    early_exit: bool = True,
) -> ChaseResult:
    """Decide FD/key entailment of a join dependency by the exact chase.

    Budget exhaustion is ``BudgetUnknown``, never a proof of non-implication.
    """
    wire = _call(
        "chase",
        heading=sorted(set(heading)),
        dependencies=_fds(dependencies),
        components=[sorted(set(component)) for component in components],
        candidate_keys=_keys(candidate_keys),
        max_iterations=max_iterations,
        early_exit=early_exit,
    )
    return _chase_result(wire)


def compute_minimal_cover(
    dependencies: Iterable[FunctionalDependency],
) -> list[FunctionalDependency]:
    """A minimal cover: singleton right sides, no extraneous left attributes, no redundancy."""
    return [_from_fd(fd) for fd in _call("minimal_cover", dependencies=_fds(dependencies))]


def chase_join_dependency_confluence(
    heading: Iterable[str],
    dependencies: Sequence[FunctionalDependency],
    components: Sequence[Iterable[str]],
    candidate_keys: Iterable[Iterable[str]] | None = None,
    permutations: Sequence[Sequence[int]] | None = None,
) -> tuple[bool, int, list[frozenset[frozenset[tuple[int, str]]]]]:
    """Whether every order of applying the dependencies ends in the same cell partition."""
    wire = _call(
        "confluence",
        heading=sorted(set(heading)),
        dependencies=_fds(dependencies),
        components=[sorted(set(component)) for component in components],
        candidate_keys=_keys(candidate_keys),
        permutations=[list(p) for p in permutations] if permutations else None,
    )
    partitions = [
        frozenset(frozenset((row, col) for row, col in cells) for cells in partition)
        for partition in wire["partitions"]
    ]
    return bool(wire["confluent"]), int(wire["orders"]), partitions


def check_lossless_decomposition(
    schema: RelationalSchema, sub_schemas: Sequence[frozenset[str]]
) -> tuple[bool, str | None]:
    """Lossless join reconstruction, decided by the chase."""
    return _verdict(
        _call("lossless", schema=_schema(schema), sub_schemas=[sorted(s) for s in sub_schemas])
    )


def check_dependency_preservation(
    schema: RelationalSchema, sub_schemas: Sequence[frozenset[str]]
) -> tuple[bool, str | None]:
    """Whether the projections onto the sub-schemas imply every original dependency."""
    return _verdict(
        _call(
            "dependency_preservation",
            schema=_schema(schema),
            sub_schemas=[sorted(s) for s in sub_schemas],
        )
    )
