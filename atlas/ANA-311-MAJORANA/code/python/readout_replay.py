# SPDX-License-Identifier: Apache-2.0
# Finite readout replay for the local Majorana note.
# AuthorityEffect: None.
# Replays the 2x2 GF(2) carrier, the Kitaev pairing Pfaffians for L = 2..12,
# the 3-site gap-closing control, and the engine demo trichotomy.

from __future__ import annotations

import sys
from pathlib import Path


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


def coboundaries() -> set[tuple[int, ...]]:
    return {d0(nat_to_v4(m)) for m in range(16)}


def torus_census() -> dict[str, int]:
    images = coboundaries()
    closed = []
    for n in range(256):
        edge = nat_to_e8(n)
        if d1(edge) == (0, 0, 0, 0):
            closed.append(edge)
    classes = {loops(edge) for edge in closed}
    nontrivial = [edge for edge in closed if edge not in images]
    light = [edge for edge in nontrivial if weight(edge) < 2]
    weight_one_closed = [
        nat_to_e8(n)
        for n in range(256)
        if weight(nat_to_e8(n)) == 1 and d1(nat_to_e8(n)) == (0, 0, 0, 0)
    ]
    return {
        "closed": len(closed),
        "coboundaries": len(images),
        "loop_classes": len(classes),
        "light_nontrivial": len(light),
        "min_nontrivial_weight": min(weight(edge) for edge in nontrivial),
        "weight_one_closed": len(weight_one_closed),
        "repair_radius": (2 - 1) // 2,
    }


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


def pairing_census() -> dict[str, int]:
    onsite_pf = []
    intersite_product = []
    for sites in range(2, 13):
        onsite = onsite_matrix(sites)
        periodic = intersite_matrix(sites, 1)
        antiperiodic = intersite_matrix(sites, -1)
        if not (
            squares_to_neg_id(onsite)
            and squares_to_neg_id(periodic)
            and squares_to_neg_id(antiperiodic)
        ):
            raise SystemExit(f"pairing square failed at L={sites}")
        onsite_value = pfaffian(onsite)
        onsite_pf.append(onsite_value)
        intersite_product.append(pfaffian(periodic) * pfaffian(antiperiodic))
    gap = pfaffian(kitaev_scaled3(1, 1, -2, 1))
    scaled_onsite = pfaffian(kitaev_scaled3(0, 0, -2, 1)) * pfaffian(
        kitaev_scaled3(0, 0, -2, -1)
    )
    scaled_intersite = pfaffian(kitaev_scaled3(1, 1, 0, 1)) * pfaffian(
        kitaev_scaled3(1, 1, 0, -1)
    )
    return {
        "onsite_pf_all_one": int(all(value == 1 for value in onsite_pf)),
        "intersite_product_all_minus_one": int(all(value == -1 for value in intersite_product)),
        "gap3_pf": gap,
        "scaled_onsite_product": scaled_onsite,
        "scaled_intersite_product": scaled_intersite,
    }


def engine_trichotomy() -> dict[str, str]:
    root = Path(__file__).resolve().parent
    if str(root) not in sys.path:
        sys.path.insert(0, str(root))
    from omega_engine_majorana.engines.terminalizer import (
        D0_DEMO,
        D1_DEMO,
        RESIDUALS_DEMO,
        terminalize,
        validate_complex,
    )

    if not validate_complex(D0_DEMO, D1_DEMO):
        raise SystemExit("engine demo complex failed validation")
    return {
        name: terminalize(D0_DEMO, D1_DEMO, residual)["terminal_status"]
        for name, residual in RESIDUALS_DEMO.items()
    }


def main() -> None:
    torus = torus_census()
    pairing = pairing_census()
    engine = engine_trichotomy()
    expected_torus = {
        "closed": 32,
        "coboundaries": 8,
        "loop_classes": 4,
        "light_nontrivial": 0,
        "min_nontrivial_weight": 2,
        "weight_one_closed": 0,
        "repair_radius": 0,
    }
    expected_pairing = {
        "onsite_pf_all_one": 1,
        "intersite_product_all_minus_one": 1,
        "gap3_pf": 0,
        "scaled_onsite_product": 64,
        "scaled_intersite_product": -64,
    }
    expected_engine = {
        "exact": "Exact",
        "closed": "ClosedResidual",
        "open": "OpenObstruction",
    }
    if torus != expected_torus or pairing != expected_pairing or engine != expected_engine:
        raise SystemExit(f"replay mismatch torus={torus} pairing={pairing} engine={engine}")
    print("closed=32")
    print("coboundaries=8")
    print("loop_classes=4")
    print("min_nontrivial_weight=2")
    print("repair_radius=0")
    print("weight_one_closed=0")
    print("onsite_pf=1")
    print("intersite_product=-1")
    print("gap3_pf=0")
    print("scaled_onsite_product=64")
    print("scaled_intersite_product=-64")
    print("engine_exact=Exact")
    print("engine_closed=ClosedResidual")
    print("engine_open=OpenObstruction")
    print("authority_effect=None")


if __name__ == "__main__":
    main()
