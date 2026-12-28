"""Exact checks for the two-site coefficient, the XX path, and K_{2,3}.

The trace norm is the sum of absolute eigenvalues. The operator norm is the
maximum absolute eigenvalue. Neither is an entrywise absolute value.
"""

from __future__ import annotations

from fractions import Fraction
from itertools import product

import sympy as sp

import short_time_jets as jets


def operator_norm(matrix: sp.Matrix):
    values = [sp.Abs(value) for value in matrix.eigenvals()]
    if len(values) == 1:
        return values[0]
    return sp.Max(*values)


def trace_norm(matrix: sp.Matrix):
    return sp.simplify(
        sum(sp.Abs(value) * multiplicity for value, multiplicity in matrix.eigenvals().items())
    )


def _heisenberg(hamiltonian: sp.Matrix, observable: sp.Matrix, time) -> sp.Matrix:
    """Spectral form of e^{i t H} O e^{-i t H}."""
    basis = []
    phases = []
    for value, _multiplicity, vectors in hamiltonian.eigenvects():
        for vector in vectors:
            basis.append(vector)
            phases.append(sp.exp(-sp.I * value * time))
    change = sp.Matrix.hstack(*basis)
    unitary = sp.simplify(change * sp.diag(*phases) * change.inv())
    return sp.simplify(unitary.H * observable * unitary)


def yx_coefficient_gap():
    """Primal and dual values of q(Y⊗X), computed from eigenvalues."""
    yx = jets.tensor(jets.Y, jets.X)
    # Both partial traces vanish, so the zero subtraction is feasible.
    upper = operator_norm(yx)
    nuclear = trace_norm(yx)
    witness = yx / nuclear
    lower = sp.Abs(sp.trace(yx * witness))
    return {
        "partial_left": jets.partial_trace(yx, (2, 2), (0,)),
        "partial_right": jets.partial_trace(yx, (2, 2), (1,)),
        "upper": sp.simplify(upper),
        "lower": sp.simplify(lower),
        "trace_norm": sp.simplify(nuclear),
    }


def section_61_evolution(angle):
    """Return e^{i angle X⊗X} (Z⊗I) e^{-i angle X⊗X}."""
    return _heisenberg(jets.tensor(jets.X, jets.X), jets.tensor(jets.Z, jets.I2), angle)


def local_projection(operator: sp.Matrix) -> sp.Matrix:
    """Hilbert--Schmidt projection onto B⊗I + I⊗C for two qubits."""
    left = jets.partial_trace(operator, (2, 2), (0,))
    right = jets.partial_trace(operator, (2, 2), (1,))
    total = sp.trace(operator)
    eye = jets.I2
    return sp.simplify(
        jets.tensor(left, eye) / 2
        + jets.tensor(eye, right) / 2
        - total * sp.eye(4) / 4
    )


def xx_path_comparison():
    """Two-edge XX path. Norms and the evolved observable are computed."""
    j, t = sp.symbols("J t", real=True)
    h12 = j * jets.tensor(jets.X, jets.X, jets.I2)
    h23 = j * jets.tensor(jets.I2, jets.X, jets.X)
    hamiltonian = sp.simplify(h12 + h23)
    commutator = sp.simplify(h12 * h23 - h23 * h12)
    z1 = jets.tensor(jets.Z, jets.I2, jets.I2)
    z1_with_far = sp.simplify(z1 * h23 - h23 * z1)

    projector = sp.zeros(8)
    projector[0, 0] = 1
    bond_leakage = []
    for bond in (h12, h23):
        bond_residual = sp.simplify(-sp.I * (bond * projector - projector * bond))
        bond_leakage.append(trace_norm(bond_residual))
    residual = sp.simplify(-sp.I * (hamiltonian * projector - projector * hamiltonian))
    marginals = [
        jets.partial_trace(residual, (2, 2, 2), (site,)) for site in range(3)
    ]

    evolved = _heisenberg(hamiltonian, z1, t)
    initial = sp.zeros(8, 1)
    initial[0] = 1
    expectation = sp.simplify((initial.H * evolved * initial)[0])
    error = sp.simplify(1 - expectation)

    coefficients = []
    remainders = []
    near_reduced = None
    for spectator in (2, 0):
        reduced = _contract_spectator(evolved, spectator=spectator)
        if spectator == 2:
            near_reduced = reduced
        remainder = sp.simplify(reduced - local_projection(reduced))
        remainders.append(remainder)
        upper = sp.simplify(operator_norm(remainder))
        nuclear = trace_norm(remainder)
        if nuclear == 0:
            lower = 0
        else:
            lower = sp.simplify(sp.Abs(sp.trace(reduced * remainder)) / nuclear)
        coefficients.append((upper, lower))
    return {
        "bonds_commute": commutator,
        "z1_commutes_with_far_bond": z1_with_far,
        "marginals": marginals,
        "leakage": bond_leakage,
        "expectation": expectation,
        "error": error,
        "near": coefficients[0],
        "near_reduced": near_reduced,
        "far_remainder": remainders[1],
        "far": coefficients[1],
    }


def _contract_spectator(operator: sp.Matrix, spectator: int) -> sp.Matrix:
    """Expectation of one qubit in |0>, as a 4 by 4 operator on the other two."""
    sites = [q for q in range(3) if q != spectator]
    out = sp.zeros(4)
    for left in product((0, 1), repeat=2):
        for right in product((0, 1), repeat=2):
            bra = [0, 0, 0]
            ket = [0, 0, 0]
            bra[spectator] = 0
            ket[spectator] = 0
            for offset, site in enumerate(sites):
                bra[site] = left[offset]
                ket[site] = right[offset]
            row = bra[0] * 4 + bra[1] * 2 + bra[2]
            col = ket[0] * 4 + ket[1] * 2 + ket[2]
            out[left[0] * 2 + left[1], right[0] * 2 + right[1]] = operator[row, col]
    return sp.simplify(out)


def _k23_edges(sign_13: int, sign_14: int):
    return (
        (0, 2, 1),
        (0, 3, 1),
        (0, 4, 1),
        (1, 2, 1),
        (1, 3, sign_13),
        (1, 4, sign_14),
    )


def cut_purity(edges, frozen):
    """Exact cut purity of A={0,1} for diagonal Ising phases at θ=π/8."""
    theta = sp.pi / 8
    amplitude = {}
    for bits in product((0, 1), repeat=5):
        if any(bits[site] != 0 for site in frozen):
            continue
        sign = [1 if bit == 0 else -1 for bit in bits]
        energy = sum(weight * sign[left] * sign[right] for left, right, weight in edges)
        amplitude[bits] = sp.exp(-sp.I * theta * energy)
    scale = sp.Integer(2) ** (-(5 - len(frozen)))
    reduced = sp.zeros(4)
    for left_bits in product((0, 1), repeat=2):
        for right_bits in product((0, 1), repeat=2):
            entry = 0
            for bath in product((0, 1), repeat=3):
                if any(bath[site - 2] != 0 for site in frozen):
                    continue
                bra = left_bits + bath
                ket = right_bits + bath
                entry += amplitude[bra] * sp.conjugate(amplitude[ket])
            row = left_bits[0] * 2 + left_bits[1]
            col = right_bits[0] * 2 + right_bits[1]
            reduced[row, col] = sp.simplify(scale * entry)
    purity = sp.simplify(sp.trace(reduced * reduced))
    return sp.simplify(sp.together(purity))


def k23_table():
    """All-|+> purity and two chordless-square preparations on K_{2,3}."""
    rows = {}
    for name, signs in {
        "++": (1, 1),
        "+-": (1, -1),
        "-+": (-1, 1),
        "--": (-1, -1),
    }.items():
        edges = _k23_edges(*signs)
        rows[name] = {
            "all_active": cut_purity(edges=edges, frozen=()),
            "first_square": cut_purity(edges=edges, frozen=(4,)),
            "second_square": cut_purity(edges=edges, frozen=(3,)),
            "third_square": cut_purity(edges=edges, frozen=(2,)),
        }
    return rows


def as_fraction(value) -> Fraction:
    simplified = sp.simplify(value)
    if simplified.is_rational:
        return Fraction(int(simplified.p), int(simplified.q))
    raise ValueError(f"not rational: {simplified}")
