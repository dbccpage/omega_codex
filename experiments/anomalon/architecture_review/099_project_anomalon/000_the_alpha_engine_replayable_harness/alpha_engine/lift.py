"""Driver B — the Lift Driver (specs/SPEC_reasoning_upgrade.md §5).

A finite chain complex with coefficients in GF(2) (a chain is the set of cells
it contains; addition is symmetric difference). An *obstruction* is a k-cycle
that is not yet a boundary — a nonzero homology class. The lift admits a capping
(k+1)-cell ``c`` with ``∂c = ω`` through an ordinary, guarded ``AdmitCell``
event, then certifies that ``ω`` is now a boundary (B2), that ``∂² = 0`` still
holds (B3), that prior cells are untouched (B5), and that the enlarged complex
equals the replay of the event (B4). It fires only on a witnessed obstruction
(B1). The lift is a declared construction, never a forced consequence.

Coefficients are a declaration (GF(2)); the integer-signed generalization is a
separate construction.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Optional, Sequence

from .dcnf import check_kind_and_grade
from .grades import Grade

Chain = frozenset[str]


class LiftRefusal(ValueError):
    """The lift did not fire or did not certify; the message names the contract."""


@dataclass(frozen=True)
class Cell:
    cell_id: str
    dim: int
    boundary: Chain


@dataclass(frozen=True)
class Complex:
    cells: tuple[Cell, ...]

    def has(self, cell_id: str) -> bool:
        return any(c.cell_id == cell_id for c in self.cells)

    def cell(self, cell_id: str) -> Cell:
        for c in self.cells:
            if c.cell_id == cell_id:
                return c
        raise LiftRefusal(f"unknown cell {cell_id!r}")

    def of_dim(self, k: int) -> tuple[Cell, ...]:
        return tuple(c for c in self.cells if c.dim == k)


@dataclass(frozen=True)
class AdmitCell:
    """The one new event kind: admit a cell with a declared boundary chain."""

    cell_id: str
    dim: int
    boundary: Chain


@dataclass(frozen=True)
class ObstructionWitness:
    omega: tuple[str, ...]
    dim: int


@dataclass(frozen=True)
class LiftRecord:
    node_id: str
    dimension: tuple[int, int]
    obstruction: tuple[str, ...]
    capping_cell: str
    boundary_check: str
    exactness_certificate: str
    d2_zero_preserved: bool
    prior_cells_unchanged: bool
    policy_id: str
    justification: str
    kind: str = "constructed"
    grade: Grade = Grade.REPRESENTATION
    scope: str = ""


@dataclass(frozen=True)
class LiftResult:
    record: LiftRecord
    event: AdmitCell
    after: Complex


def boundary(cx: Complex, chain: Chain) -> Chain:
    """∂ of a chain: the GF(2) sum of its cells' boundaries."""
    out: Chain = frozenset()
    for cell_id in sorted(chain):
        out = out ^ cx.cell(cell_id).boundary
    return out


def is_cycle(cx: Complex, chain: Chain) -> bool:
    return boundary(cx, chain) == frozenset()


def _reduce(vector: Chain, basis: Sequence[tuple[str, Chain]]) -> Chain:
    """One ascending pass over an echelon basis (pivot = min element)."""
    v = vector
    for pivot, b in basis:
        if pivot in v:
            v = v ^ b
    return v


def in_span(vectors: Sequence[Chain], target: Chain) -> bool:
    """GF(2) membership of ``target`` in the span of ``vectors`` (Gaussian elimination)."""
    basis: list[tuple[str, Chain]] = []
    for vec in vectors:
        v = _reduce(vec, basis)
        if v:
            basis.append((min(v), v))
            basis.sort(key=lambda pv: pv[0])
    return _reduce(target, basis) == frozenset()


def _check_k_chain(cx: Complex, chain: Chain, k: int, what: str) -> None:
    for cell_id in chain:
        if not cx.has(cell_id):
            raise LiftRefusal(f"{what} names unknown cell {cell_id!r}")
        if cx.cell(cell_id).dim != k:
            raise LiftRefusal(
                f"{what} is not a {k}-chain: {cell_id!r} has dim {cx.cell(cell_id).dim}"
            )


def is_boundary(cx: Complex, chain: Chain, k: int) -> bool:
    """Is the k-chain ``chain`` in the image of ∂ from (k+1)-cells?"""
    _check_k_chain(cx, chain, k, "chain")
    return in_span([c.boundary for c in cx.of_dim(k + 1)], chain)


def witness_obstruction(cx: Complex, omega: Chain, k: int) -> Optional[ObstructionWitness]:
    """A witnessed nonzero class: ``omega`` is a k-cycle and not a boundary."""
    _check_k_chain(cx, omega, k, "omega")
    if not is_cycle(cx, omega):
        return None
    if is_boundary(cx, omega, k):
        return None
    return ObstructionWitness(tuple(sorted(omega)), k)


def d2_zero(cx: Complex) -> bool:
    """∂∘∂ = 0 on every cell of the complex."""
    return all(boundary(cx, c.boundary) == frozenset() for c in cx.cells)


def attach(cx: Complex, event: AdmitCell) -> Complex:
    """Guarded admission of a cell. Refuses anything that would break ∂² = 0."""
    if cx.has(event.cell_id):
        raise LiftRefusal(f"cell {event.cell_id!r} already exists")
    if event.dim < 1:
        raise LiftRefusal("a capping cell has dimension >= 1")
    _check_k_chain(cx, event.boundary, event.dim - 1, "boundary")
    if not is_cycle(cx, event.boundary):
        raise LiftRefusal(
            f"B3: boundary of {event.cell_id!r} is not a cycle; admitting it would break ∂²=0"
        )
    return Complex(cx.cells + (Cell(event.cell_id, event.dim, event.boundary),))


def replay_lift(cx: Complex, events: Sequence[AdmitCell]) -> Complex:
    out = cx
    for event in events:
        out = attach(out, event)
    return out


def certify_lift(
    before: Complex, after: Complex, omega: Chain, k: int, cell_id: str
) -> tuple[bool, str]:
    """B2, B3, B5 on a claimed lift. Returns (ok, reason naming the failed contract)."""
    n = len(before.cells)
    if after.cells[:n] != before.cells:
        return False, "B5: a prior cell was altered by the lift"
    if not after.has(cell_id) or after.cell(cell_id).dim != k + 1:
        return False, f"B2: capping cell {cell_id!r} absent or not of dimension {k + 1}"
    if after.cell(cell_id).boundary != omega:
        return False, "B2: ∂c != omega; the cap does not cap the obstruction"
    if not is_boundary(after, omega, k):
        return False, "B2: omega is still not a boundary after the lift"
    if not d2_zero(after):
        return False, "B3: ∂²=0 fails in the enlarged complex"
    return True, "B2 (∂c=omega, [omega]=0), B3 (∂²=0), B5 (prior cells unchanged) certified"


def lift(
    cx: Complex,
    omega: Chain,
    k: int,
    cell_id: str,
    policy_id: str,
    justification: str,
    node_id: str = "root",
    scope: str = "",
) -> LiftResult:
    """Fire only on a witnessed obstruction; admit the cap; certify; record."""
    witness = witness_obstruction(cx, omega, k)
    if witness is None:
        raise LiftRefusal(
            "B1: no witnessed obstruction — omega is not a cycle or is already a boundary; "
            "the lift does not fire"
        )
    event = AdmitCell(cell_id, k + 1, omega)
    after = attach(cx, event)
    ok, reason = certify_lift(cx, after, omega, k, cell_id)
    if not ok:
        raise LiftRefusal(reason)
    if replay_lift(cx, [event]) != after:
        raise LiftRefusal("B4: the enlarged complex is not the replay of the AdmitCell event")
    record = LiftRecord(
        node_id=node_id,
        dimension=(k, k + 1),
        obstruction=witness.omega,
        capping_cell=cell_id,
        boundary_check="∂c = omega",
        exactness_certificate="[omega] = 0 after admit",
        d2_zero_preserved=True,
        prior_cells_unchanged=True,
        policy_id=policy_id,
        justification=justification,
        scope=scope,
    )
    check_kind_and_grade(record.kind, record.grade, record.justification, record.scope)
    return LiftResult(record, event, after)


def hollow_triangle() -> Complex:
    """Three vertices and three edges: the boundary of a triangle with no face.
    The edge cycle is a nonzero class — the canonical obstruction."""
    v = [Cell(x, 0, frozenset()) for x in ("a", "b", "c")]
    e = [
        Cell("ab", 1, frozenset({"a", "b"})),
        Cell("bc", 1, frozenset({"b", "c"})),
        Cell("ca", 1, frozenset({"c", "a"})),
    ]
    return Complex(tuple(v + e))


def triangle_cycle() -> Chain:
    return frozenset({"ab", "bc", "ca"})


def filled_triangle() -> Complex:
    """The hollow triangle with its face already admitted: the cycle is exact."""
    return attach(hollow_triangle(), AdmitCell("abc", 2, triangle_cycle()))
