"""Exact float-free Sorkin decoherence functional and Born-rule restriction over Q(i).

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction

from gr_l1.domain.presheaf.basic_matrix import (
    BasicMatrix,
    GaussianRational,
    adjoint,
    trace_gaussian,
)
from gr_l1.domain.presheaf.causal_set import CausalEvent
from gr_l1.domain.presheaf.density import DensityMatrix, DensityMatrixCandidate
from gr_l1.domain.presheaf.quantum_presheaf import QuantumPresheaf, StateCarrier
from gr_l1.domain.result import DomainError, Err, Ok, Result


def _validate_density_state(
    state: StateCarrier, label: str
) -> Result[DensityMatrix, DomainError]:
    if isinstance(state, DensityMatrix):
        return Ok(state)
    if isinstance(state, DensityMatrixCandidate):
        return state.validate()
    return Err(
        DomainError("INVALID_DENSITY_MATRIX", f"{label} must be DensityMatrix"),
        refusal=True,
    )


def _cayley_unitary_phase(delta: Fraction) -> GaussianRational:
    """Return exact unitary phase ((1 - t^2) + 2i*t)/(1 + t^2) in Q(i) with |u|^2 == 1."""
    t = delta / Fraction(2, 1)
    denom = Fraction(1, 1) + t * t
    return GaussianRational(
        re=(Fraction(1, 1) - t * t) / denom,
        im=(Fraction(2, 1) * t) / denom,
    )


def _subblock_overlap(
    rho_a: DensityMatrix, rho_b: DensityMatrix
) -> GaussianRational:
    dim = min(rho_a.dim, rho_b.dim)
    acc = GaussianRational.zero()
    for i in range(dim):
        for k in range(dim):
            acc = acc + (rho_a.entry(i, k) * rho_b.entry(k, i))
    return acc


def _edge_step_amplitude(
    a: CausalEvent,
    b: CausalEvent,
    rho_a: DensityMatrix | None,
    rho_b: DensityMatrix | None,
) -> GaussianRational:
    if rho_a is None or rho_b is None:
        return GaussianRational(Fraction(1, 2), Fraction(0, 1))
    overlap = _subblock_overlap(rho_a, rho_b)
    if a.coords and b.coords:
        delta = Fraction(b.coords[0]) - Fraction(a.coords[0])
        return overlap * _cayley_unitary_phase(delta)
    return overlap


def _validate_basic_operator(
    op: BasicMatrix[GaussianRational], dim: int
) -> Result[BasicMatrix[GaussianRational], DomainError]:
    if op.shape() != (dim, dim):
        return Err(
            DomainError(
                "SHAPE_MISMATCH",
                f"Operator must have shape ({dim}, {dim}), got {op.shape()}",
            ),
            refusal=True,
        )
    for item in op.as_slice():
        if not isinstance(item, GaussianRational):
            return Err(
                DomainError("INVALID_SCALAR", "Operator entries must be GaussianRational"),
                refusal=True,
            )
    return Ok(op)


def _coerce_operator_matrix(
    op: BasicMatrix[GaussianRational] | Sequence[Sequence[object]],
    dim: int,
) -> Result[BasicMatrix[GaussianRational], DomainError]:
    if isinstance(op, BasicMatrix):
        return _validate_basic_operator(op, dim)
    if not isinstance(op, Sequence) or len(op) != dim:
        return Err(
            DomainError("SHAPE_MISMATCH", f"Operator must have {dim} rows"),
            refusal=True,
        )
    flat: list[GaussianRational] = []
    for row in op:
        if not isinstance(row, Sequence) or len(row) != dim:
            return Err(
                DomainError("SHAPE_MISMATCH", f"Operator rows must have length {dim}"),
                refusal=True,
            )
        for item in row:
            g_res = GaussianRational.try_from(item)
            if isinstance(g_res, Err):
                return g_res
            flat.append(g_res.value)
    mat_res = BasicMatrix.from_row_major(dim, dim, flat)
    if isinstance(mat_res, Err):
        return Err(mat_res.error.to_domain_error(), refusal=True)
    return Ok(mat_res.value)


@dataclass(frozen=True, slots=True)
class DecoherenceFunctional:
    """Exact bilinear Sorkin decoherence functional D(alpha, beta) over Q(i)."""

    quantum_presheaf: QuantumPresheaf
    initial_state: StateCarrier

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, DecoherenceFunctional):
            return False
        return (self.quantum_presheaf, self.initial_state) == (
            other.quantum_presheaf,
            other.initial_state,
        )

    def __hash__(self) -> int:
        return hash((DecoherenceFunctional, self.quantum_presheaf, self.initial_state))

    def _validate_chain_states(
        self, chain: Sequence[CausalEvent]
    ) -> Result[dict[int, DensityMatrix], DomainError]:
        validated: dict[int, DensityMatrix] = {}
        for ev in chain:
            raw = self.quantum_presheaf.get_state(ev)
            if raw is not None:
                res = _validate_density_state(raw, f"local state at event {ev.label}")
                if isinstance(res, Err):
                    return res
                validated[ev.label] = res.value
        return Ok(validated)

    def try_amplitude(
        self, chain: Sequence[CausalEvent]
    ) -> Result[GaussianRational, DomainError]:
        """Validate assigned local states along chain and return exact Q(i) amplitude."""
        states_res = self._validate_chain_states(chain)
        if isinstance(states_res, Err):
            return states_res
        if len(chain) < 2:
            return Ok(GaussianRational.one())
        amp = GaussianRational.one()
        cs = self.quantum_presheaf.causal_set
        local_map = states_res.value
        for idx in range(len(chain) - 1):
            a, b = chain[idx], chain[idx + 1]
            if not cs.precedes(a, b):
                return Ok(GaussianRational.zero())
            amp = amp * _edge_step_amplitude(
                a, b, local_map.get(a.label), local_map.get(b.label)
            )
        return Ok(amp)

    def amplitude(self, chain: Sequence[CausalEvent]) -> GaussianRational:
        """Compute exact Q(i) transition amplitude T(chain), raising ValueError on refusal."""
        res = self.try_amplitude(chain)
        if isinstance(res, Err):
            raise ValueError(f"{res.error.code}: {res.error.message}")
        return res.value

    def evaluate(
        self,
        chain_a: Sequence[CausalEvent],
        chain_b: Sequence[CausalEvent],
    ) -> Result[GaussianRational, DomainError]:
        """Evaluate exact D(alpha, beta) = conj(T(alpha)) * Tr(rho_init^2) * T(beta)."""
        init_res = _validate_density_state(self.initial_state, "initial_state")
        if isinstance(init_res, Err):
            return init_res
        amp_a = self.try_amplitude(chain_a)
        if isinstance(amp_a, Err):
            return amp_a
        amp_b = self.try_amplitude(chain_b)
        if isinstance(amp_b, Err):
            return amp_b
        weight = GaussianRational(init_res.value.purity(), Fraction(0, 1))
        return Ok(amp_a.value.conjugate() * weight * amp_b.value)

    def evaluate_operators(
        self,
        c_a: BasicMatrix[GaussianRational] | Sequence[Sequence[object]],
        c_b: BasicMatrix[GaussianRational] | Sequence[Sequence[object]],
    ) -> Result[GaussianRational, DomainError]:
        """Evaluate exact bilinear Sorkin functional Tr(C_a rho C_b^dagger) over Q(i)."""
        init_res = _validate_density_state(self.initial_state, "initial_state")
        if isinstance(init_res, Err):
            return init_res
        rho = init_res.value
        op_a_res = _coerce_operator_matrix(c_a, rho.dim)
        if isinstance(op_a_res, Err):
            return op_a_res
        op_b_res = _coerce_operator_matrix(c_b, rho.dim)
        if isinstance(op_b_res, Err):
            return op_b_res
        adj_b = adjoint(op_b_res.value)
        if isinstance(adj_b, Err):
            return Err(adj_b.error.to_domain_error(), refusal=True)
        left_prod = op_a_res.value.mul(rho.matrix, GaussianRational.zero())
        if isinstance(left_prod, Err):
            return Err(left_prod.error.to_domain_error(), refusal=True)
        full_prod = left_prod.value.mul(adj_b.value, GaussianRational.zero())
        if isinstance(full_prod, Err):
            return Err(full_prod.error.to_domain_error(), refusal=True)
        tr_res = trace_gaussian(full_prod.value)
        if isinstance(tr_res, Err):
            return Err(tr_res.error.to_domain_error(), refusal=True)
        return Ok(tr_res.value)

    def try_born_probability(
        self, chain: Sequence[CausalEvent]
    ) -> Result[Fraction, DomainError]:
        """Checked exact rational diagonal Born weight |T(chain)|^2 * Tr(rho_init^2)."""
        init_res = _validate_density_state(self.initial_state, "initial_state")
        if isinstance(init_res, Err):
            return init_res
        amp_res = self.try_amplitude(chain)
        if isinstance(amp_res, Err):
            return amp_res
        return Ok(amp_res.value.norm_sq() * init_res.value.purity())

    def born_probability(self, chain: Sequence[CausalEvent]) -> Fraction:
        res = self.try_born_probability(chain)
        if isinstance(res, Err):
            raise ValueError(f"{res.error.code}: {res.error.message}")
        return res.value

    def interference(
        self, chain_a: Sequence[CausalEvent], chain_b: Sequence[CausalEvent]
    ) -> Fraction:
        """Return exact Re(D(alpha, beta)) over Fraction."""
        res = self.evaluate(chain_a, chain_b)
        if isinstance(res, Err):
            raise ValueError(f"{res.error.code}: {res.error.message}")
        return res.value.re

    def sorkin_third_order(
        self,
        chain_a: Sequence[CausalEvent],
        chain_b: Sequence[CausalEvent],
        chain_c: Sequence[CausalEvent],
    ) -> Fraction:
        """Evaluate exact rational Sorkin third-order interference I_3(A, B, C)."""
        init_res = _validate_density_state(self.initial_state, "initial_state")
        if isinstance(init_res, Err):
            raise ValueError(f"{init_res.error.code}: {init_res.error.message}")
        weight = init_res.value.purity()
        t_a = self.amplitude(chain_a)
        t_b = self.amplitude(chain_b)
        t_c = self.amplitude(chain_c)

        p_a = t_a.norm_sq() * weight
        p_b = t_b.norm_sq() * weight
        p_c = t_c.norm_sq() * weight
        p_ab = (t_a + t_b).norm_sq() * weight
        p_ac = (t_a + t_c).norm_sq() * weight
        p_bc = (t_b + t_c).norm_sq() * weight
        p_abc = (t_a + t_b + t_c).norm_sq() * weight
        return p_abc - p_ab - p_ac - p_bc + p_a + p_b + p_c


__all__ = ["DecoherenceFunctional"]
