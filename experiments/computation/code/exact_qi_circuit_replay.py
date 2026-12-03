#!/usr/bin/env python3
"""Exact Z[i] quantum circuit replay with explicit 2^m scale exponents.

Zero floats, zero true division, Python 3.12 standard library only.
Bridges BookedPhase/*.lean, CheapPhases/*.lean, DiscreteGroverSearch.lean,
RationalCircuitError.lean, and QuantumCircuitBridge.lean.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
from typing import Any

PACKAGE_DIR = Path(__file__).resolve().parents[1].joinpath("from_u0_to_computation")
DEFAULT_OUTPUT_PATH = PACKAGE_DIR.parent.joinpath("docs", "evidence", "quantum_bridge_receipt.json")

GI = tuple[int, int]
Mat = list[list[GI]]
Vec = list[GI]

GI_ZERO: GI = (0, 0)
GI_ONE: GI = (1, 0)
GI_NEG_ONE: GI = (-1, 0)
GI_I: GI = (0, 1)


def gi_add(a: GI, b: GI) -> GI:
    return (a[0] + b[0], a[1] + b[1])


def gi_mul(a: GI, b: GI) -> GI:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def gi_conj(a: GI) -> GI:
    return (a[0], -a[1])


def gi_norm_sq(a: GI) -> int:
    return a[0] * a[0] + a[1] * a[1]


def scalar_eye(dim: int, scalar: int = 1) -> Mat:
    return [[(scalar, 0) if i == j else GI_ZERO for j in range(dim)] for i in range(dim)]


def mat_mul(a: Mat, b: Mat) -> Mat:
    rows = len(a)
    inner = len(b)
    cols = len(b[0])
    out: Mat = [[GI_ZERO for _ in range(cols)] for _ in range(rows)]
    for i in range(rows):
        for k in range(inner):
            aik = a[i][k]
            if aik == GI_ZERO:
                continue
            for j in range(cols):
                out[i][j] = gi_add(out[i][j], gi_mul(aik, b[k][j]))
    return out


def mat_adj(a: Mat) -> Mat:
    rows = len(a)
    cols = len(a[0])
    return [[gi_conj(a[j][i]) for j in range(rows)] for i in range(cols)]


def mat_vec(a: Mat, v: Vec) -> Vec:
    out: Vec = []
    for row in a:
        acc = GI_ZERO
        for mij, vj in zip(row, v):
            acc = gi_add(acc, gi_mul(mij, vj))
        out.append(acc)
    return out


def vec_norm_sq(v: Vec) -> int:
    return sum(gi_norm_sq(x) for x in v)


def kron(a: Mat, b: Mat) -> Mat:
    ra, ca = len(a), len(a[0])
    rb, cb = len(b), len(b[0])
    out: Mat = [[GI_ZERO for _ in range(ca * cb)] for _ in range(ra * rb)]
    for ia in range(ra):
        for ja in range(ca):
            aij = a[ia][ja]
            for ib in range(rb):
                for jb in range(cb):
                    out[ia * rb + ib][ja * cb + jb] = gi_mul(aij, b[ib][jb])
    return out


def is_scaled_unitary(u: Mat, scale_m: int) -> bool:
    dim = len(u)
    target = scalar_eye(dim, 1 << scale_m)
    u_dag = mat_adj(u)
    return mat_mul(u_dag, u) == target and mat_mul(u, u_dag) == target


def basis_vec(dim: int, idx: int) -> Vec:
    return [GI_ONE if i == idx else GI_ZERO for i in range(dim)]


I2: Mat = scalar_eye(2, 1)
X_GATE: Mat = [[GI_ZERO, GI_ONE], [GI_ONE, GI_ZERO]]
Z_GATE: Mat = [[GI_ONE, GI_ZERO], [GI_ZERO, GI_NEG_ONE]]
S_GATE: Mat = [[GI_ONE, GI_ZERO], [GI_ZERO, GI_I]]
H_SCALED: Mat = [[GI_ONE, GI_ONE], [GI_ONE, GI_NEG_ONE]]

CNOT_GATE: Mat = [
    [GI_ONE, GI_ZERO, GI_ZERO, GI_ZERO],
    [GI_ZERO, GI_ONE, GI_ZERO, GI_ZERO],
    [GI_ZERO, GI_ZERO, GI_ZERO, GI_ONE],
    [GI_ZERO, GI_ZERO, GI_ONE, GI_ZERO],
]

CCZ_GATE: Mat = [
    [GI_NEG_ONE if (i == j and i == 7) else (GI_ONE if i == j else GI_ZERO) for j in range(8)]
    for i in range(8)
]


def classical_toffoli_mat() -> Mat:
    mat = [[GI_ZERO for _ in range(8)] for _ in range(8)]
    for idx in range(8):
        a = (idx >> 2) & 1
        b = (idx >> 1) & 1
        c = idx & 1
        out_c = c ^ (a & b)
        out_idx = (a << 2) | (b << 1) | out_c
        mat[out_idx][idx] = GI_ONE
    return mat


def check_gate_unitarity_and_booked_phase() -> tuple[dict[str, Any], dict[str, Any]]:
    if not (is_scaled_unitary(I2, 0)):
        raise AssertionError
    if not (is_scaled_unitary(X_GATE, 0) and mat_mul(X_GATE, X_GATE) == I2):
        raise AssertionError
    if not (is_scaled_unitary(Z_GATE, 0) and mat_mul(Z_GATE, Z_GATE) == I2):
        raise AssertionError
    if not (is_scaled_unitary(S_GATE, 0)):
        raise AssertionError
    s_sq = mat_mul(S_GATE, S_GATE)
    if s_sq != Z_GATE:
        raise AssertionError
    if mat_mul(s_sq, s_sq) != I2:
        raise AssertionError
    if not (is_scaled_unitary(H_SCALED, 1) and mat_mul(H_SCALED, H_SCALED) == scalar_eye(2, 2)):
        raise AssertionError
    if not (is_scaled_unitary(CNOT_GATE, 0) and mat_mul(CNOT_GATE, CNOT_GATE) == scalar_eye(4, 1)):
        raise AssertionError
    if not (is_scaled_unitary(CCZ_GATE, 0) and mat_mul(CCZ_GATE, CCZ_GATE) == scalar_eye(8, 1)):
        raise AssertionError

    i_i_h = kron(kron(I2, I2), H_SCALED)
    toffoli_scaled = mat_mul(mat_mul(i_i_h, CCZ_GATE), i_i_h)
    if not (is_scaled_unitary(toffoli_scaled, 2)):
        raise AssertionError
    toffoli_2x = [[gi_mul((2, 0), entry) for entry in row] for row in classical_toffoli_mat()]
    if toffoli_scaled != toffoli_2x:
        raise AssertionError

    h3 = kron(kron(H_SCALED, H_SCALED), H_SCALED)
    hcczh = mat_mul(mat_mul(h3, CCZ_GATE), h3)
    if not (is_scaled_unitary(hcczh, 6)):
        raise AssertionError
    ket000 = basis_vec(8, 0)
    hcczh_ket000 = mat_vec(hcczh, ket000)
    if hcczh_ket000[0] != (6, 0):
        raise AssertionError

    hsh = mat_mul(mat_mul(H_SCALED, S_GATE), H_SCALED)
    if not (is_scaled_unitary(hsh, 2)):
        raise AssertionError
    hsh_ket0 = mat_vec(hsh, basis_vec(2, 0))
    if hsh_ket0 != [(1, 1), (1, -1)]:
        raise AssertionError

    gate_unitarity = {
        "CCZ": {"dim": 8, "scale_factor_sq": 1, "scale_m": 0, "unitary_scaled": True},
        "CNOT": {"dim": 4, "scale_factor_sq": 1, "scale_m": 0, "unitary_scaled": True},
        "H_scaled": {"dim": 2, "scale_factor_sq": 2, "scale_m": 1, "unitary_scaled": True},
        "S": {
            "dim": 2,
            "s_pow4_eq_i": True,
            "s_sq_eq_z": True,
            "scale_factor_sq": 1,
            "scale_m": 0,
            "unitary_scaled": True,
        },
        "X": {"dim": 2, "scale_factor_sq": 1, "scale_m": 0, "unitary_scaled": True},
        "Z": {"dim": 2, "scale_factor_sq": 1, "scale_m": 0, "unitary_scaled": True},
    }
    booked_phase = {
        "h3_ccz_h3_000": {"im": 0, "m": 6, "re": 6, "unitary_scaled": True},
        "hsh_on_0": {"m": 2, "vec": [[1, 1], [1, -1]]},
        "toffoli_via_h_ccz_h": {"equals_2_times_toffoli": True, "m": 2, "unitary_scaled": True},
    }
    return gate_unitarity, booked_phase


def oracle_matrix_2bit(truth: tuple[int, int, int, int]) -> Mat:
    mat: Mat = [[GI_ZERO for _ in range(8)] for _ in range(8)]
    for x in range(4):
        fx = truth[x]
        for y in (0, 1):
            in_idx = (x << 1) | y
            out_idx = (x << 1) | (y ^ fx)
            mat[out_idx][in_idx] = GI_ONE
    return mat


def phase_oracle_2bit(truth: tuple[int, int, int, int]) -> Mat:
    return [
        [
            (GI_NEG_ONE if truth[i] == 1 else GI_ONE) if i == j else GI_ZERO
            for j in range(4)
        ]
        for i in range(4)
    ]


def check_deutsch_jozsa_2bit() -> dict[str, Any]:
    h2 = kron(H_SCALED, H_SCALED)
    h3 = kron(kron(H_SCALED, H_SCALED), H_SCALED)
    h2_i = kron(kron(H_SCALED, H_SCALED), I2)
    ket00 = basis_vec(4, 0)
    ket001 = basis_vec(8, 1)

    constant_results: list[dict[str, Any]] = []
    balanced_results: list[dict[str, Any]] = []
    non_promise_count = 0
    promise_functions: list[tuple[str, tuple[int, int, int, int]]] = []
    all_16_correspondence = True

    for mask in range(16):
        truth = tuple((mask >> x) & 1 for x in range(4))
        u_f = oracle_matrix_2bit(truth)
        if not (is_scaled_unitary(u_f, 0)):
            raise AssertionError
        psi1 = mat_vec(h3, ket001)
        psi2 = mat_vec(u_f, psi1)
        psi3 = mat_vec(h2_i, psi2)
        total_sq = vec_norm_sq(psi3)
        if total_sq != 32:
            raise AssertionError

        o_f = phase_oracle_2bit(truth)
        if not (is_scaled_unitary(o_f, 0)):
            raise AssertionError
        psi_lean = mat_vec(h2, mat_vec(o_f, mat_vec(h2, ket00)))
        lean_total_sq = vec_norm_sq(psi_lean)
        if lean_total_sq != 16:
            raise AssertionError
        for x in range(4):
            lx = psi_lean[x]
            neg_lx = (-lx[0], -lx[1])
            if psi3[(x << 1) | 0] != lx or psi3[(x << 1) | 1] != neg_lx:
                all_16_correspondence = False
                raise AssertionError

        wt = sum(truth)
        if wt in (0, 4):
            kind = "constant"
            promise_functions.append((kind, truth))
        elif wt == 2:
            kind = "balanced"
            promise_functions.append((kind, truth))
        else:
            non_promise_count += 1
            continue

        weight_00 = gi_norm_sq(psi3[0]) + gi_norm_sq(psi3[1])
        lean_weight_00 = gi_norm_sq(psi_lean[0])

        rec = {
            "lean_amp_00": [psi_lean[0][0], psi_lean[0][1]],
            "lean_total_norm_sq": lean_total_sq,
            "lean_weight_00_num": lean_weight_00,
            "mask": mask,
            "total_norm_sq": total_sq,
            "truth_table": list(truth),
            "unitary_oracle": True,
            "weight_00_num": weight_00,
        }
        if kind == "constant":
            if weight_00 != 32 or lean_weight_00 != 16:
                raise AssertionError
            constant_results.append(rec)
        else:
            if weight_00 != 0 or lean_weight_00 != 0:
                raise AssertionError
            balanced_results.append(rec)

    if len(constant_results) != 2:
        raise AssertionError
    if len(balanced_results) != 6:
        raise AssertionError
    if non_promise_count != 8:
        raise AssertionError

    separating_positions = 0
    for qx in range(4):
        const_vals = {truth[qx] for kind, truth in promise_functions if kind == "constant"}
        bal_vals = {truth[qx] for kind, truth in promise_functions if kind == "balanced"}
        if const_vals.isdisjoint(bal_vals):
            separating_positions += 1
    if separating_positions != 0:
        raise AssertionError

    return {
        "all_16_truth_tables_match_lean_ancilla_correspondence": all_16_correspondence,
        "balanced_count": len(balanced_results),
        "balanced_results": balanced_results,
        "classical_1query_separating_positions": separating_positions,
        "constant_count": len(constant_results),
        "constant_results": constant_results,
        "dj_promise_functions_total": len(constant_results) + len(balanced_results),
        "lean_constant_weight_00_num": 16,
        "lean_total_norm_sq": 16,
        "non_promise_count": non_promise_count,
        "python_constant_weight_00_num": 32,
        "python_total_norm_sq": 32,
        "representation_and_scale": {
            "correspondence_identity": "psi_Python_DJ(x, b) = (-1)^b * psi_Lean_DJ(x) across all 16 2-bit Boolean functions",
            "lean": "2-qubit phase oracle O_f without ancilla; H2^(x2) O_f H2^(x2) |00>; ScaledUnitary 4; total_norm_sq = 16; constant amplitude +-4 (weight 16/16)",
            "python": "3-qubit reversible Boolean oracle U_f retaining unnormalized |0>-|1> ancilla; (H2^(x2) x I2) U_f H2^(x3) |001>; total_norm_sq = 32; constant ancilla-summed weight 32/32",
        },
        "separation_exact": True,
        "total_boolean_functions_2bit": 16,
    }


def check_grover_n4() -> dict[str, Any]:
    h2 = kron(H_SCALED, H_SCALED)
    v_uniform = mat_vec(h2, basis_vec(4, 0))
    if v_uniform != [GI_ONE, GI_ONE, GI_ONE, GI_ONE]:
        raise AssertionError
    if vec_norm_sq(v_uniform) != 4:
        raise AssertionError

    d_tilde: Mat = [
        [GI_NEG_ONE if i == j else GI_ONE for j in range(4)]
        for i in range(4)
    ]
    if not (is_scaled_unitary(d_tilde, 2)):
        raise AssertionError

    z0: Mat = [
        [GI_ONE if (i == j and i == 0) else (GI_NEG_ONE if i == j else GI_ZERO) for j in range(4)]
        for i in range(4)
    ]
    h2_z0_h2 = mat_mul(mat_mul(h2, z0), h2)
    two_d_tilde = [[gi_mul((2, 0), entry) for entry in row] for row in d_tilde]
    if h2_z0_h2 != two_d_tilde:
        raise AssertionError

    targets: list[dict[str, Any]] = []
    lean_scale_matches_all = True
    for marked in range(4):
        r_oracle: Mat = [
            [GI_NEG_ONE if (i == j and i == marked) else (GI_ONE if i == j else GI_ZERO) for j in range(4)]
            for i in range(4)
        ]
        if not (is_scaled_unitary(r_oracle, 0)):
            raise AssertionError
        v_oracle = mat_vec(r_oracle, v_uniform)
        v_final = mat_vec(d_tilde, v_oracle)
        v_lean = mat_vec(h2_z0_h2, v_oracle)
        if v_lean != [gi_mul((2, 0), c) for c in v_final]:
            lean_scale_matches_all = False
            raise AssertionError
        total_sq = vec_norm_sq(v_final)
        target_sq = gi_norm_sq(v_final[marked])
        lean_total_sq = vec_norm_sq(v_lean)
        lean_target_sq = gi_norm_sq(v_lean[marked])
        if not (total_sq == 16 and target_sq == 16):
            raise AssertionError
        if not (lean_total_sq == 64 and lean_target_sq == 64):
            raise AssertionError
        if v_final[marked] != (4, 0) or v_lean[marked] != (8, 0):
            raise AssertionError
        for idx in range(4):
            if idx != marked:
                if v_final[idx] != GI_ZERO or v_lean[idx] != GI_ZERO:
                    raise AssertionError
        pct = (100 * target_sq) // total_sq
        if pct != 100:
            raise AssertionError
        targets.append(
            {
                "final_vector": [[c[0], c[1]] for c in v_final],
                "lean_compiled_final_vector": [[c[0], c[1]] for c in v_lean],
                "lean_compiled_target_weight_sq": lean_target_sq,
                "lean_compiled_total_norm_sq": lean_total_sq,
                "marked_state": marked,
                "target_weight_pct": pct,
                "target_weight_sq": target_sq,
                "total_norm_sq": total_sq,
            }
        )

    s_rec = [1, 2]
    for _ in range(5):
        s_rec.append(s_rec[-1] - s_rec[-2])
    if s_rec != [1, 2, 1, -1, -2, -1, 1]:
        raise AssertionError

    return {
        "all_4_targets_100pct": True,
        "diffusion_matches_h2_z0_h2_over_2": True,
        "diffusion_unitary_m2": True,
        "lean_state_eq_2_times_python_all_4_targets": lean_scale_matches_all,
        "representation_and_scale": {
            "correspondence_identity": "psi_Lean_Grover = 2 * psi_Python_Grover across all 4 marked targets",
            "lean": "Compiled diffuser H2^(x2) O_{!=0} H2^(x2) = 2 * D_tilde (ScaledUnitary 4); circuit ScaledUnitary 6; target amplitude 8; squared weight 64/64",
            "python": "Reduced-scale diffuser D_tilde (ScaledUnitary 2); circuit ScaledUnitary 4; target amplitude 4; squared weight 16/16",
        },
        "s_rec_period6": s_rec,
        "targets": targets,
    }


def build_receipt() -> dict[str, Any]:
    gate_unitarity, booked_phase = check_gate_unitarity_and_booked_phase()
    dj = check_deutsch_jozsa_2bit()
    grover = check_grover_n4()

    return {
        "all_checks_passed": True,
        "booked_phase_fixtures": booked_phase,
        "deutsch_jozsa_2bit": dj,
        "gate_unitarity": gate_unitarity,
        "grover_n4": grover,
        "module": "exact_qi_circuit_replay",
        "schema_version": "1.0.0",
        "scope_fence": {
            "does_not_support": "Uniform BQP complexity-class closure (OWE-60), Solovay-Kitaev synthesis, or NP vs BQP separation.",
            "narrowest_claim": "Checks exact Z[i] with 2^m scale unitarity for elementary gates, 1-query Deutsch-Jozsa separation across all 8 promise 2-bit oracles, and 1-step Grover N=4 amplification across all 4 targets.",
            "supports": "Finite exact algebraic quantum circuit witnesses matching BookedPhase and DiscreteGroverSearch.",
        },
        "terms_and_hygiene": {
            "float_count": 0,
            "terminology": "terms",
        },
        "zero_float_mode": True,
    }


def render_json(payload: dict[str, Any]) -> str:
    return json.dumps(payload, indent=2, sort_keys=True) + "\n"


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Run exact Z[i] quantum circuit replay checks.")
    parser.add_argument("--output", type=Path, default=DEFAULT_OUTPUT_PATH, help="Output JSON receipt path.")
    parser.add_argument("--stdout", action="store_true", help="Print JSON to stdout without writing disk.")
    parser.add_argument("--check", action="store_true", help="Verify --output matches regenerated JSON byte-for-byte.")
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    rendered = render_json(build_receipt())
    if args.stdout:
        sys.stdout.buffer.write(rendered.encode("utf-8"))
        sys.stdout.buffer.flush()
        return 0
    out_path: Path = args.output
    if args.check:
        if not out_path.is_file():
            sys.stderr.write(f"Missing receipt for --check: {out_path}\n")
            return 1
        if out_path.read_bytes() != rendered.encode("utf-8"):
            sys.stderr.write(f"Receipt byte mismatch at {out_path}\n")
            return 1
        return 0
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(rendered, encoding="utf-8", newline="\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
