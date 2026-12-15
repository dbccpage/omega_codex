"""Discrete integration of f(x) = x on the grid {0..10}, recorded as a DDA trajectory.

This demo works **inside one exhibited finite carrier** and refuses to leave it.

Carrier
-------
Path graph on 11 vertices. ``C0`` = functions on vertices, ``C1`` = functions on
the 10 edges, ``C2 = 0``. The coboundary is the difference operator
``(d0 F)(i, i+1) = F(i+1) - F(i)``. Coefficients are exact rationals; floating
point is forbidden by the cochain carrier itself.

The question actually asked
---------------------------
The left-Riemann integrand is the 1-cochain ``w(i, i+1) = f(x_i) * dx``. The
honest question is not "what is the area" but **is ``w`` exact?** — does some
``F`` in ``C0`` satisfy ``d0 F = w``? On a path graph ``H^1 = 0``, so it is, and
the primitive ``F`` returned by the solver is the discrete antiderivative. Then
``F(10) - F(0) = 45`` is exact *in this carrier*.

What is NOT claimed
-------------------
The continuum value 50 does **not** live in this carrier. Reaching it requires a
refinement functor ``dx -> 0`` between the grid complex and a continuum carrier,
and that functor is not built here. The 5 unit gap is therefore recorded as a
**typed refusal (M)** naming an open obstruction — not as a residual that some
"exact repair" step silently discharged. Reporting 50 from a computation carried
out on the grid would be a carrier swap, not a repair.

Import ledger
-------------
- imported: the finite grid {0..10}, the edge set, integer coefficients.
- NOT imported: the real line, Lebesgue measure, "area", limits, f as a map on R.
"""

from fractions import Fraction

from omega_homology.finite_cochain_complex import (
    FiniteCochainComplex,
)
from omega_discrete_deformation_algebra.trajectory_recorder import (
    RealWorldDdaTrajectoryRecorder,
)
from omega_discrete_deformation_algebra.types import DdaLetter
from omega_representation.projection_context_congruence import (
    ProjectionContextCongruenceEngine,
)
from omega_solvers.finite_cochain_obstruction_solver import (
    Verdict,
    analyze_finite_cochain,
)

N_VERTICES = 11
N_EDGES = N_VERTICES - 1
CONTINUUM_CLAIM = Fraction(50)


def _path_graph_complex() -> FiniteCochainComplex:
    """C0 (11) -> C1 (10) -> C2 (0) with the difference operator as d0."""
    d0 = []
    for edge in range(N_EDGES):
        row = [0] * N_VERTICES
        row[edge] = -1
        row[edge + 1] = 1
        d0.append(tuple(row))
    return FiniteCochainComplex.from_rows(
        dimensions=(N_VERTICES, N_EDGES, 0), d0=tuple(d0), d1=()
    )


def run_calculus_integration_dda_demo():
    complex_ = _path_graph_complex()
    recorder = RealWorldDdaTrajectoryRecorder(
        "discrete_integration_f_x_grid", cochain_complex=complex_
    )

    # Step 1 [C] — exhibit the carrier. No continuum is admitted.
    recorder.record_step(
        action_name="Exhibit finite carrier: path graph on 11 vertices",
        input_state_desc="Grid {0..10} with edge set, no antiderivative declared",
        output_state_desc=f"C0={N_VERTICES}, C1={N_EDGES}, C2=0; d0 = difference operator",
        dda_letter=DdaLetter.C,
        witness_desc="FiniteCochainComplex.from_rows over exact rationals; floats refused",
        residual_obstruction_energy=0.0,
        cochain_dim="C0",
        coboundary_map="d0",
        invariant_claim="Carrier is finite and exhibited; R is not imported",
        lift_label="lift(grid) -> C0",
        projection_label="project(C0) -> 'vertices {0..10}'",
    )

    # Step 2 [Lambda] — structural lift of the integrand to a 1-cochain.
    omega = tuple(Fraction(edge) for edge in range(N_EDGES))  # w(i,i+1) = f(x_i)*dx
    recorder.record_step(
        action_name="Lift integrand f(x)=x to the 1-cochain w",
        input_state_desc="f sampled at left endpoints of each edge",
        output_state_desc=f"w = {tuple(int(v) for v in omega)} in C1",
        dda_letter=DdaLetter.LAMBDA,
        witness_desc=f"sum(w) over edges = {int(sum(omega))}",
        residual_obstruction_energy=0.0,
        cochain_dim="C1",
        coboundary_map="d0",
        invariant_claim="w is a 1-cochain on the exhibited edge set",
        lift_label="lift(f) -> w in C1",
        projection_label="project(C1) -> 'left-Riemann integrand'",
    )

    # Step 3 [E] — is w exact? The solver decides; it is not asserted.
    analysis = analyze_finite_cochain(complex_, omega)
    if analysis.verdict is not Verdict.EXACT_REPAIR:
        raise AssertionError(
            f"expected EXACT_REPAIR on a path graph, got {analysis.verdict}"
        )

    primitive = analysis.primitive_witness
    discrete_integral = primitive[N_VERTICES - 1] - primitive[0]
    if complex_.primitive_difference(primitive) != omega:
        raise AssertionError("primitive witness does not satisfy d0 F = w")

    recorder.record_step(
        action_name="Solve d0 F = w (discrete fundamental theorem)",
        input_state_desc="1-cochain w with no declared primitive",
        output_state_desc=f"F exhibited; F(10) - F(0) = {discrete_integral}",
        dda_letter=DdaLetter.E,
        witness_desc=(
            f"solver verdict {analysis.verdict.value}; d0 F == w re-checked; "
            f"H^1 = 0 on a path graph"
        ),
        residual_obstruction_energy=0.0,
        cochain_dim="C1",
        coboundary_map="d0",
        invariant_claim="d0 F = w verified by recomputation",
        lift_label="lift(w) -> primitive F in C0",
        projection_label="project(C0) -> 'discrete antiderivative'",
    )

    # Step 4 [I] — behavioural quotient under the shift context, using F as the
    # observation. F is not injective (F(0) = F(1) = 0), so this refinement does
    # real work and emits a genuine returning witness.
    grid = list(range(N_VERTICES))
    observation = {v: primitive[v] for v in grid}
    engine = ProjectionContextCongruenceEngine(
        grid,
        {"shift": lambda x: min(N_VERTICES - 1, x + 1)},
        observation_fn=lambda x: observation[x],
    )
    core = engine.compute_core_c()
    witness_note = (
        "; ".join(
            f"{w.state_x}~{w.state_y} split by {''.join(w.context_word)}"
            for w in core.witnesses
        )
        or "no returning pairs"
    )

    recorder.record_step(
        action_name="Compute X / Core_C(ker F) under the shift context",
        input_state_desc=f"{len(grid)} vertices observed through the primitive F",
        output_state_desc=f"blocks={len(core.final_blocks)}, splits={core.splits_count}",
        dda_letter=DdaLetter.I,
        witness_desc=f"returning witnesses: {witness_note}; receipt {core.receipt_hash[:16]}",
        residual_obstruction_energy=0.0,
        cochain_dim="C0",
        coboundary_map="d0",
        invariant_claim="Core_C(ker F) is the coarsest congruence refining ker F",
        lift_label="lift(shift-action) -> Core_C quotient",
        projection_label="project(C0) -> 'behavioural blocks'",
    )

    # Step 5 [M] — typed refusal. The continuum value is not reachable here.
    carrier_gap = CONTINUUM_CLAIM - discrete_integral
    recorder.record_step(
        action_name="Refuse the continuum value 50 as unreachable in this carrier",
        input_state_desc=f"discrete exact value {discrete_integral} on the grid complex",
        output_state_desc=f"continuum claim {CONTINUUM_CLAIM} NOT derived; gap {carrier_gap} OPEN",
        dda_letter=DdaLetter.M,
        witness_desc=(
            f"gap {carrier_gap} is a carrier mismatch, not a coboundary defect: "
            "w is already exact here"
        ),
        refusal_reason=(
            "OPEN OBSTRUCTION: reaching the continuum value requires a refinement "
            "functor dx -> 0 from the grid complex to a continuum carrier. That "
            "functor is not constructed, so 50 is not derivable in this carrier."
        ),
        residual_obstruction_energy=float(carrier_gap),
        cochain_dim="C1",
        coboundary_map="d0",
        invariant_claim="No value is imported across carriers without an exhibited functor",
        lift_label="lift refused: no dx -> 0 functor exhibited",
        projection_label="project(C1) -> 'grid-local exact value only'",
    )

    # Step 6 [T] — terminalize.
    recorder.record_step(
        action_name="Terminalize discrete integration trajectory",
        input_state_desc=f"exact grid value {discrete_integral}, one open carrier obstruction",
        output_state_desc=f"certificate: discrete integral {discrete_integral}; continuum OPEN",
        dda_letter=DdaLetter.T,
        witness_desc=f"square-zero {recorder.square_zero_status()}; Law 1 {recorder.engine.check_law1_all_none()}",
        residual_obstruction_energy=float(carrier_gap),
        cochain_dim="T_absorbed",
        coboundary_map="d_terminal",
        invariant_claim="Law 1 (AuthorityEffect None) & terminal absorption",
        lift_label="lift(terminalize) -> certificate",
        projection_label="project(T) -> 'discrete integration certificate'",
    )

    print(f"discrete integral (exact, on the grid): {discrete_integral}")
    print(
        f"continuum claim {CONTINUUM_CLAIM}: REFUSED, gap {carrier_gap} recorded as open"
    )
    print(
        f"square-zero: {recorder.square_zero_status()}  (C2 = 0, so no composite exists to check)"
    )
    print(f"trajectory: {recorder.markdown_path}")


if __name__ == "__main__":
    run_calculus_integration_dda_demo()
