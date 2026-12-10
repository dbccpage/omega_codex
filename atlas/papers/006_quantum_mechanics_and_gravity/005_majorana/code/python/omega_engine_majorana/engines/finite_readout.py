# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Jeremy H. Carroll
# AuthorityEffect: None.
# Integer replay of the declared Kitaev pairings and the 2x2 face syndrome.
# A positive bulk-gap integer is a required witness, not a cease-threshold.

from __future__ import annotations

from dataclasses import dataclass, replace


class MissingReadoutTerm(Exception):
    def __init__(self, missing: tuple[str, ...]) -> None:
        self.missing = missing
        super().__init__(",".join(missing))


def _require_int(value: object, name: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise TypeError(f"{name} requires an int, got {type(value).__name__}")
    return value


def xor(a: int, b: int) -> int:
    return a ^ b


def nat_to_v4(n: int) -> tuple[int, int, int, int]:
    return (n % 2, (n // 2) % 2, (n // 4) % 2, (n // 8) % 2)


def nat_to_e8(n: int) -> tuple[int, ...]:
    return tuple((n // (1 << i)) % 2 for i in range(8))


def d0(v: tuple[int, int, int, int]) -> tuple[int, ...]:
    b0, b1, b2, b3 = v
    return (
        xor(b0, b1),
        xor(b1, b0),
        xor(b2, b3),
        xor(b3, b2),
        xor(b0, b2),
        xor(b1, b3),
        xor(b2, b0),
        xor(b3, b1),
    )


def d1(e: tuple[int, ...]) -> tuple[int, int, int, int]:
    e0, e1, e2, e3, e4, e5, e6, e7 = e
    return (
        xor(xor(e0, e5), xor(e2, e4)),
        xor(xor(e1, e4), xor(e3, e5)),
        xor(xor(e2, e7), xor(e0, e6)),
        xor(xor(e3, e6), xor(e1, e7)),
    )


def loops(e: tuple[int, ...]) -> tuple[int, int]:
    return (xor(e[0], e[1]), xor(e[4], e[6]))


def weight(e: tuple[int, ...]) -> int:
    return sum(e)


ZERO_E8: tuple[int, ...] = (0, 0, 0, 0, 0, 0, 0, 0)
COL0_LOOP_E8: tuple[int, ...] = (1, 0, 1, 0, 0, 0, 0, 0)
SINGLE_EDGE_E8: tuple[int, ...] = (1, 0, 0, 0, 0, 0, 0, 0)


def coboundary_images() -> set[tuple[int, ...]]:
    return {d0(nat_to_v4(m)) for m in range(16)}


@dataclass(frozen=True)
class TorusClosedSplit:
    closed: int
    coboundaries: int
    loop_classes: int
    light_nontrivial: int
    min_nontrivial_weight: int
    weight_one_closed: int


def torus_closed_split() -> TorusClosedSplit:
    images = coboundary_images()
    closed: list[tuple[int, ...]] = []
    weight_one_closed = 0
    for n in range(256):
        edge = nat_to_e8(n)
        if d1(edge) == (0, 0, 0, 0):
            closed.append(edge)
            if weight(edge) == 1:
                weight_one_closed += 1
    nontrivial = [edge for edge in closed if edge not in images]
    if not nontrivial:
        raise ValueError("no nontrivial closed record on this 8-edge carrier")
    return TorusClosedSplit(
        closed=len(closed),
        coboundaries=len(images),
        loop_classes=len({loops(edge) for edge in closed}),
        light_nontrivial=sum(1 for edge in nontrivial if weight(edge) < 2),
        min_nontrivial_weight=min(weight(edge) for edge in nontrivial),
        weight_one_closed=weight_one_closed,
    )


def zeros(n: int) -> list[list[int]]:
    return [[0 for _ in range(n)] for _ in range(n)]


def onsite_matrix(sites: int) -> list[list[int]]:
    size = 2 * sites
    matrix = zeros(size)
    for i in range(size):
        if i % 2 == 0:
            matrix[i][i + 1] = 1
        else:
            matrix[i][i - 1] = -1
    return matrix


def intersite_matrix(sites: int, twist: int) -> list[list[int]]:
    size = 2 * sites
    last = size - 1
    matrix = zeros(size)
    matrix[0][last] = -twist
    matrix[last][0] = twist
    for i in range(1, last):
        if i % 2 == 1:
            matrix[i][i + 1] = 1
        else:
            matrix[i][i - 1] = -1
    return matrix


def pfaffian(matrix: list[list[int]]) -> int:
    size = len(matrix)
    if size == 0:
        return 1
    total = 0
    for j in range(size - 1):
        entry = matrix[0][j + 1]
        if entry == 0:
            continue
        sign = 1 if j % 2 == 0 else -1
        minor = []
        for row in range(1, size):
            if row == j + 1:
                continue
            minor.append(
                [matrix[row][col] for col in range(1, size) if col != j + 1]
            )
        total += sign * entry * pfaffian(minor)
    return total


def squares_to_neg_id(matrix: list[list[int]]) -> bool:
    size = len(matrix)
    for i in range(size):
        for j in range(size):
            acc = sum(matrix[i][k] * matrix[k][j] for k in range(size))
            if acc != (-1 if i == j else 0):
                return False
    return True


def kitaev_scaled3(t2: int, d2: int, mu2: int, twist: int) -> list[list[int]]:
    matrix = zeros(6)
    pairs = {
        (0, 1): -mu2,
        (1, 0): mu2,
        (2, 3): -mu2,
        (3, 2): mu2,
        (4, 5): -mu2,
        (5, 4): mu2,
        (0, 3): d2 - t2,
        (3, 0): -(d2 - t2),
        (1, 2): t2 + d2,
        (2, 1): -(t2 + d2),
        (2, 5): d2 - t2,
        (5, 2): -(d2 - t2),
        (3, 4): t2 + d2,
        (4, 3): -(t2 + d2),
        (0, 5): -twist * (t2 + d2),
        (5, 0): twist * (t2 + d2),
        (1, 4): -twist * (d2 - t2),
        (4, 1): twist * (d2 - t2),
    }
    for (i, j), value in pairs.items():
        matrix[i][j] = value
    return matrix


def coordinate_split(left: tuple[int, int], right: tuple[int, int]) -> tuple[int, int]:
    return (left[0] - right[0], left[1] - right[1])


@dataclass(frozen=True)
class AlgebraicParity:
    sites: int
    onsite_product: int
    intersite_product: int


def algebraic_parity_or_refuse(
    sites: object,
    nonlocal_bulk_gap: object,
    boundary_twist: object,
) -> AlgebraicParity:
    """Pfaffian products for one length, after the two named witnesses.

    `nonlocal_bulk_gap > 0` only records that a gap integer was supplied.
    The magnitude is not a disorder-to-gap ratio and is not a cease-threshold.
    """
    sites_int = _require_int(sites, "sites")
    missing: list[str] = []
    if sites_int < 2:
        missing.append("sites")
    if nonlocal_bulk_gap is None:
        missing.append("nonlocal_bulk_gap")
    else:
        gap = _require_int(nonlocal_bulk_gap, "nonlocal_bulk_gap")
        if gap <= 0:
            missing.append("nonlocal_bulk_gap")
    if boundary_twist is None:
        missing.append("boundary_twist")
    else:
        twist = _require_int(boundary_twist, "boundary_twist")
        if twist not in (1, -1):
            missing.append("boundary_twist")
    if missing:
        raise MissingReadoutTerm(tuple(missing))
    onsite_pf = pfaffian(onsite_matrix(sites_int))
    intersite_product = pfaffian(intersite_matrix(sites_int, 1)) * pfaffian(
        intersite_matrix(sites_int, -1)
    )
    return AlgebraicParity(
        sites=sites_int,
        onsite_product=onsite_pf * onsite_pf,
        intersite_product=intersite_product,
    )


def _nat(value: object, name: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise TypeError(f"{name} requires a non-negative int, got {type(value).__name__}")
    if value < 0:
        raise ValueError(f"{name} requires a non-negative int, got {value}")
    return value


@dataclass(frozen=True)
class ClearedCarrier:
    delta0: int
    sigma_v: int
    gamma_num: int
    gamma_den: int
    tau_num: int
    tau_den: int
    length: int


def _checked(s: ClearedCarrier) -> ClearedCarrier:
    return ClearedCarrier(
        delta0=_nat(s.delta0, "delta0"),
        sigma_v=_nat(s.sigma_v, "sigma_v"),
        gamma_num=_nat(s.gamma_num, "gamma_num"),
        gamma_den=_nat(s.gamma_den, "gamma_den"),
        tau_num=_nat(s.tau_num, "tau_num"),
        tau_den=_nat(s.tau_den, "tau_den"),
        length=_nat(s.length, "length"),
    )


def residual_gap(s: ClearedCarrier) -> int:
    carrier = _checked(s)
    return carrier.delta0 - carrier.sigma_v


def exposure_den(s: ClearedCarrier) -> int:
    carrier = _checked(s)
    return carrier.gamma_den * carrier.tau_den


def left_cleared(s: ClearedCarrier) -> int:
    carrier = _checked(s)
    return (residual_gap(carrier) ** carrier.length) * exposure_den(carrier)


def right_cleared(s: ClearedCarrier) -> int:
    carrier = _checked(s)
    return (carrier.gamma_num * carrier.tau_num) * (carrier.delta0 ** carrier.length)


def exposure_dominated(s: ClearedCarrier) -> bool:
    carrier = _checked(s)
    return (
        residual_gap(carrier) > 0
        and carrier.delta0 > 0
        and exposure_den(carrier) > 0
        and left_cleared(carrier) <= right_cleared(carrier)
    )


def quarter() -> ClearedCarrier:
    return ClearedCarrier(2, 1, 1, 1, 1, 4, 3)


def sixteenth() -> ClearedCarrier:
    return replace(quarter(), tau_den=16)


def closed_gap() -> ClearedCarrier:
    return replace(quarter(), sigma_v=2)


def zero_gamma() -> ClearedCarrier:
    return replace(quarter(), gamma_den=0)


def zero_tau() -> ClearedCarrier:
    return replace(quarter(), tau_den=0)


def length_zero() -> ClearedCarrier:
    return replace(quarter(), length=0)


def m_r6_bridge_or_refuse(
    device_hamiltonian_and_bath: object,
    two_loop_correlator: object,
    carrier_identification: object,
) -> None:
    missing: list[str] = []
    if device_hamiltonian_and_bath is None:
        missing.append("device_hamiltonian_and_bath")
    if two_loop_correlator is None:
        missing.append("two_loop_correlator")
    if carrier_identification is None:
        missing.append("carrier_identification")
    if missing:
        raise MissingReadoutTerm(tuple(missing))
    raise MissingReadoutTerm(("bridge_lemma",))
