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
from gr_l1.domain.presheaf.density import (
    DensityMatrix,
    DensityMatrixCandidate,
    try_partial_trace_qubits,
)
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
class SorkinReceipt:
    """Exact rational Sorkin I_3 check with explicit Born-rule postulate status."""

    i3_value: Fraction
    born_rule_postulated: bool = True
    born_rule_derived: bool = False
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, SorkinReceipt):
            return False
        return (
            self.i3_value,
            self.born_rule_postulated,
            self.born_rule_derived,
            self.authority_effect,
        ) == (
            other.i3_value,
            other.born_rule_postulated,
            other.born_rule_derived,
            other.authority_effect,
        )


@dataclass(frozen=True, slots=True)
class DecoherenceFunctional:
    """Exact bilinear Sorkin decoherence functional D(alpha, beta) over Q(i)."""

    quantum_presheaf: QuantumPresheaf
    initial_state: StateCarrier
    initial_factors: tuple[int, ...] | None = None
    link_phases: tuple[tuple[tuple[int, int], GaussianRational], ...] = ()

    def __post_init__(self) -> None:
        if self.initial_factors is not None:
            object.__setattr__(self, "initial_factors", tuple(self.initial_factors))
        frozen_phases = tuple(((pair[0], pair[1]), ph) for pair, ph in self.link_phases)
        object.__setattr__(self, "link_phases", frozen_phases)

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, DecoherenceFunctional):
            return False
        return (
            self.quantum_presheaf,
            self.initial_state,
            self.initial_factors,
            self.link_phases,
        ) == (
            other.quantum_presheaf,
            other.initial_state,
            other.initial_factors,
            other.link_phases,
        )

    def __hash__(self) -> int:
        return hash(
            (
                DecoherenceFunctional,
                self.quantum_presheaf,
                self.initial_state,
                self.initial_factors,
                self.link_phases,
            )
        )

    def _resolve_event_operator(
        self,
        ev: CausalEvent,
        target_dim: int,
    ) -> Result[DensityMatrix | None, DomainError]:
        raw = self.quantum_presheaf.get_state(ev)
        if raw is None:
            return Ok(None)
        val_res = _validate_density_state(raw, f"local state at event {ev.label}")
        if isinstance(val_res, Err):
            return val_res
        rho_ev = val_res.value
        if self.initial_factors is not None or self.quantum_presheaf.event_indexed_qubits:
            keep = (
                self.initial_factors
                if self.initial_factors is not None
                else self.quantum_presheaf.causal_set.causal_past_labels(ev)
            )
            past_ev = self.quantum_presheaf.causal_set.causal_past_labels(ev)
            if rho_ev.dim == target_dim and past_ev == keep:
                return Ok(rho_ev)
            red_res = try_partial_trace_qubits(rho_ev, past_ev, keep)
            if isinstance(red_res, Err):
                return red_res
            if red_res.value.dim != target_dim:
                return Err(
                    DomainError(
                        "INCOMPATIBLE_DIMENSION",
                        f"Restricted event {ev.label} dim {red_res.value.dim} != {target_dim}",
                    ),
                    refusal=True,
                )
            return Ok(red_res.value)
        if rho_ev.dim != target_dim:
            return Err(
                DomainError(
                    "INCOMPATIBLE_DIMENSION",
                    f"Event {ev.label} dim {rho_ev.dim} != initial_state dim {target_dim}",
                ),
                refusal=True,
            )
        return Ok(rho_ev)

    def _resolve_chain_operators(
        self,
        chain: Sequence[CausalEvent],
        target_dim: int,
    ) -> Result[list[DensityMatrix | None], DomainError]:
        local_ops: list[DensityMatrix | None] = []
        for ev in chain:
            op_res = self._resolve_event_operator(ev, target_dim)
            if isinstance(op_res, Err):
                return op_res
            local_ops.append(op_res.value)
        return Ok(local_ops)

    def _scale_operator_matrix(
        self,
        mat: BasicMatrix[GaussianRational],
        phase: GaussianRational,
    ) -> Result[BasicMatrix[GaussianRational], DomainError]:
        def _mul_phase(entry: GaussianRational) -> GaussianRational:
            return phase * entry

        scaled_res = mat.map(_mul_phase)
        if isinstance(scaled_res, Err):
            return Err(scaled_res.error.to_domain_error(), refusal=True)
        return Ok(scaled_res.value)

    def _is_causal_chain(self, chain: Sequence[CausalEvent]) -> bool:
        cs = self.quantum_presheaf.causal_set
        return all(
            cs.precedes(chain[idx], chain[idx + 1]) for idx in range(len(chain) - 1)
        )

    def _build_chain_operator(
        self,
        chain: Sequence[CausalEvent],
        target_dim: int,
    ) -> Result[BasicMatrix[GaussianRational], DomainError]:
        zero = GaussianRational.zero()
        one = GaussianRational.one()
        ident_res = BasicMatrix.identity(target_dim, zero, one)
        if isinstance(ident_res, Err):
            return Err(ident_res.error.to_domain_error(), refusal=True)
        ident = ident_res.value
        if not chain:
            return Ok(ident)

        ops_res = self._resolve_chain_operators(chain, target_dim)
        if isinstance(ops_res, Err):
            return ops_res
        local_ops = ops_res.value

        if not self._is_causal_chain(chain):
            zero_mat = BasicMatrix.from_row_major(
                target_dim, target_dim, [zero] * (target_dim * target_dim)
            )
            if isinstance(zero_mat, Err):
                return Err(zero_mat.error.to_domain_error(), refusal=True)
            return Ok(zero_mat.value)

        phase_map = dict(self.link_phases)
        k_op = local_ops[0].matrix if local_ops[0] is not None else ident
        for idx in range(len(chain) - 1):
            a, b = chain[idx], chain[idx + 1]
            step_op = local_ops[idx + 1]
            step_mat = step_op.matrix if step_op is not None else ident
            phase = phase_map.get((a.label, b.label), one)
            if phase != one:
                scaled_res = self._scale_operator_matrix(step_mat, phase)
                if isinstance(scaled_res, Err):
                    return scaled_res
                step_mat = scaled_res.value
            prod_res = step_mat.mul(k_op, zero)
            if isinstance(prod_res, Err):
                return Err(prod_res.error.to_domain_error(), refusal=True)
            k_op = prod_res.value
        return Ok(k_op)

    def try_amplitude(
        self, chain: Sequence[CausalEvent]
    ) -> Result[GaussianRational, DomainError]:
        """Validate assigned local states and return Tr(K(chain) * rho_init)."""
        init_res = _validate_density_state(self.initial_state, "initial_state")
        if isinstance(init_res, Err):
            return init_res
        rho_init = init_res.value
        k_res = self._build_chain_operator(chain, rho_init.dim)
        if isinstance(k_res, Err):
            return k_res
        prod_res = k_res.value.mul(rho_init.matrix, GaussianRational.zero())
        if isinstance(prod_res, Err):
            return Err(prod_res.error.to_domain_error(), refusal=True)
        tr_res = trace_gaussian(prod_res.value)
        if isinstance(tr_res, Err):
            return Err(tr_res.error.to_domain_error(), refusal=True)
        return Ok(tr_res.value)

    def amplitude(self, chain: Sequence[CausalEvent]) -> GaussianRational:
        """Compute exact Q(i) chain amplitude Tr(K(chain) * rho_init)."""
        res = self.try_amplitude(chain)
        if isinstance(res, Err):
            raise ValueError(f"{res.error.code}: {res.error.message}")
        return res.value

    def evaluate(
        self,
        chain_a: Sequence[CausalEvent],
        chain_b: Sequence[CausalEvent],
    ) -> Result[GaussianRational, DomainError]:
        """Evaluate exact bilinear D(alpha, beta) = Tr(K(beta) rho_init K(alpha)^dag)."""
        init_res = _validate_density_state(self.initial_state, "initial_state")
        if isinstance(init_res, Err):
            return init_res
        rho = init_res.value
        k_a_res = self._build_chain_operator(chain_a, rho.dim)
        if isinstance(k_a_res, Err):
            return k_a_res
        k_b_res = self._build_chain_operator(chain_b, rho.dim)
        if isinstance(k_b_res, Err):
            return k_b_res
        return self.evaluate_operators(k_b_res.value, k_a_res.value)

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
        """Checked exact rational diagonal Born weight D(chain, chain) = Tr(K rho K^dag)."""
        res = self.evaluate(chain, chain)
        if isinstance(res, Err):
            return res
        return Ok(res.value.re)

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

    def try_sorkin_third_order(
        self,
        chain_a: Sequence[CausalEvent],
        chain_b: Sequence[CausalEvent],
        chain_c: Sequence[CausalEvent],
    ) -> Result[SorkinReceipt, DomainError]:
        """Evaluate exact bilinear Sorkin I_3(A, B, C) via D(sum, sum) expansion."""
        init_res = _validate_density_state(self.initial_state, "initial_state")
        if isinstance(init_res, Err):
            return init_res
        dim = init_res.value.dim
        ka_res = self._build_chain_operator(chain_a, dim)
        if isinstance(ka_res, Err):
            return ka_res
        kb_res = self._build_chain_operator(chain_b, dim)
        if isinstance(kb_res, Err):
            return kb_res
        kc_res = self._build_chain_operator(chain_c, dim)
        if isinstance(kc_res, Err):
            return kc_res
        ka, kb, kc = ka_res.value, kb_res.value, kc_res.value

        kab_res = ka.add(kb)
        kac_res = ka.add(kc)
        kbc_res = kb.add(kc)
        if isinstance(kab_res, Err) or isinstance(kac_res, Err) or isinstance(kbc_res, Err):
            return Err(DomainError("MATRIX_ADD_ERROR", "Operator sum failed"), refusal=True)
        kabc_res = kab_res.value.add(kc)
        if isinstance(kabc_res, Err):
            return Err(kabc_res.error.to_domain_error(), refusal=True)

        terms: list[Fraction] = []
        for op in (ka, kb, kc, kab_res.value, kac_res.value, kbc_res.value, kabc_res.value):
            d_res = self.evaluate_operators(op, op)
            if isinstance(d_res, Err):
                return d_res
            terms.append(d_res.value.re)
        p_a, p_b, p_c, p_ab, p_ac, p_bc, p_abc = terms
        i3 = p_abc - p_ab - p_ac - p_bc + p_a + p_b + p_c
        return Ok(
            SorkinReceipt(
                i3_value=i3,
                born_rule_postulated=True,
                born_rule_derived=False,
            )
        )

    def sorkin_third_order(
        self,
        chain_a: Sequence[CausalEvent],
        chain_b: Sequence[CausalEvent],
        chain_c: Sequence[CausalEvent],
    ) -> Fraction:
        """Evaluate exact rational Sorkin third-order interference I_3(A, B, C)."""
        res = self.try_sorkin_third_order(chain_a, chain_b, chain_c)
        if isinstance(res, Err):
            raise ValueError(f"{res.error.code}: {res.error.message}")
        return res.value.i3_value


__all__ = ["DecoherenceFunctional", "SorkinReceipt"]
