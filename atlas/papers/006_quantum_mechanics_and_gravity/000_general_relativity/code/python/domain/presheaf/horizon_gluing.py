"""Container-free causal-diamond patch gluing, exact simplex LP, and Schur capacity.

Unifies:
- Feature F4: CausalDiamondPatch and OverlapTerms purely via shared Terms
  (observer state-effect pairings <E, rho>_O and boundary terms) with zero global
  Hilbert-space container.
- Feature F5: Exact Fraction Bland-rule Simplex marginal-gluing LP + Hermitian
  global consistency quotient LP + Cech H^1 overlap nerve + Schur-complement
  rank/trace + observable-fibre bit deficit.
- Feature F6: Null-cone C12 and C12b finite-family descent-deficit witnesses.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
from typing import TypeVar

from gr_l1.domain.presheaf.basic_matrix import (
    BasicMatrix,
    GaussianRational,
    coerce_exact_fraction,
)
from gr_l1.domain.presheaf.causal_set import CausalEvent, CausalSet
from gr_l1.domain.presheaf.density import (
    DensityMatrix,
    try_entrywise_l1_distance,
    try_partial_trace_qubits,
)
from gr_l1.domain.presheaf.quantum_presheaf import (
    CechCohomology,
    ObserverEffectPairing,
    QuantumPresheaf,
    StateCarrier,
    _ensure_validated_state,
    try_observer_pairing,
)
from gr_l1.domain.result import DomainError, Err, Ok, Result
from gr_l1.domain.solvers.exact_lp import solve_exact_l1_quotient_checked
from gr_l1.domain.solvers.gram_audit import (
    GramSchurReport,
    gram_schur_from_vectors,
    gram_schur_report,
)

K = TypeVar("K")

_DEFAULT_GLUE_SCOPE = (
    "Scoped to supplied patches, shared_effects, and global_candidates/diagonal "
    "basis; certifies exact rational marginal/Hermitian consistency on those terms only."
)
_DEFAULT_CAPACITY_SCOPE = (
    "Scoped to supplied finite PatchNetwork, finite family (P, C), and declared "
    "observable values; does not claim impossibility over unexamined extensions."
)


def _validate_nonempty_str(value: object, label: str) -> Result[str, DomainError]:
    if not isinstance(value, str) or not value:
        return Err(
            DomainError("INVALID_IDENTIFIER", f"{label} must be a non-empty string"),
            refusal=True,
        )
    return Ok(value)


def _validate_event_labels(labels: object, label: str) -> Result[tuple[int, ...], DomainError]:
    if isinstance(labels, (str, bytes)) or not isinstance(labels, Sequence):
        return Err(
            DomainError("INVALID_DIMENSION", f"{label} must be a non-empty sequence of ints"),
            refusal=True,
        )
    if len(labels) == 0:
        return Err(
            DomainError("INVALID_DIMENSION", f"{label} must be non-empty"),
            refusal=True,
        )
    out: list[int] = []
    seen: set[int] = set()
    for item in labels:
        if isinstance(item, bool) or not isinstance(item, int):
            return Err(
                DomainError("INVALID_LABEL", f"{label} must contain ints, got {item!r}"),
                refusal=True,
            )
        if item in seen:
            return Err(
                DomainError("DUPLICATE_EVENT", f"{label} contains duplicate event {item}"),
                refusal=True,
            )
        seen.add(item)
        out.append(item)
    return Ok(tuple(out))


def _extract_term_items(raw: object) -> Result[list[object], DomainError]:
    if isinstance(raw, Mapping):
        return Ok(list(raw.items()))
    if not isinstance(raw, (str, bytes)) and isinstance(raw, Sequence):
        return Ok(list(raw))
    return Err(
        DomainError(
            "INVALID_TERMS",
            "boundary_terms must be a mapping or sequence of (key, value) pairs",
        ),
        refusal=True,
    )


def _validate_boundary_terms(
    raw: object,
) -> Result[tuple[tuple[str, Fraction], ...], DomainError]:
    items_res = _extract_term_items(raw)
    if isinstance(items_res, Err):
        return items_res
    parsed: dict[str, Fraction] = {}
    for entry in items_res.value:
        if not isinstance(entry, tuple) or len(entry) != 2:
            return Err(
                DomainError("INVALID_TERMS", "boundary_terms entries must be (key, value) pairs"),
                refusal=True,
            )
        key_raw, val_raw = entry
        key_res = _validate_nonempty_str(key_raw, "boundary_terms key")
        if isinstance(key_res, Err):
            return key_res
        if key_res.value in parsed:
            return Err(
                DomainError("DUPLICATE_TERM", f"Duplicate boundary term {key_res.value!r}"),
                refusal=True,
            )
        val_res = coerce_exact_fraction(val_raw)
        if isinstance(val_res, Err):
            return val_res
        parsed[key_res.value] = val_res.value
    return Ok(tuple(sorted(parsed.items())))


def _validate_str_tuple(raw: object, label: str) -> Result[tuple[str, ...], DomainError]:
    if isinstance(raw, (str, bytes)) or not isinstance(raw, Sequence):
        return Err(
            DomainError("INVALID_IDENTIFIER_LIST", f"{label} must be a sequence of strings"),
            refusal=True,
        )
    out: set[str] = set()
    for item in raw:
        res = _validate_nonempty_str(item, label)
        if isinstance(res, Err):
            return res
        out.add(res.value)
    return Ok(tuple(sorted(out)))


def _validate_shared_effects(
    shared_effects: object,
) -> Result[dict[str, BasicMatrix[GaussianRational]], DomainError]:
    if shared_effects is None:
        return Ok({})
    if not isinstance(shared_effects, Mapping):
        return Err(
            DomainError("INVALID_EFFECT", "shared_effects must be a Mapping or None"),
            refusal=True,
        )
    validated: dict[str, BasicMatrix[GaussianRational]] = {}
    for eff_name in shared_effects:
        name_res = _validate_nonempty_str(eff_name, "effect_name")
        if isinstance(name_res, Err):
            return name_res
        eff_mat = shared_effects[eff_name]
        if not isinstance(eff_mat, BasicMatrix) or not all(
            isinstance(x, GaussianRational) for x in eff_mat.as_slice()
        ):
            return Err(
                DomainError(
                    "INVALID_EFFECT",
                    f"Effect {eff_name!r} must be a BasicMatrix of GaussianRational entries",
                ),
                refusal=True,
            )
        validated[name_res.value] = eff_mat
    return Ok(validated)


@dataclass(frozen=True, slots=True)
class CausalDiamondPatch:
    """Finite causal-diamond patch carrying local state and boundary Terms without container."""

    patch_id: str
    event_labels: tuple[int, ...]
    local_state: DensityMatrix
    boundary_terms: tuple[tuple[str, Fraction], ...] = ()
    holds_on: tuple[str, ...] = ()
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, CausalDiamondPatch):
            return False
        return (
            self.patch_id,
            self.event_labels,
            self.local_state,
            self.boundary_terms,
            self.holds_on,
            self.authority_effect,
        ) == (
            other.patch_id,
            other.event_labels,
            other.local_state,
            other.boundary_terms,
            other.holds_on,
            other.authority_effect,
        )

    def __hash__(self) -> int:
        return hash(
            (
                CausalDiamondPatch,
                self.patch_id,
                self.event_labels,
                self.local_state,
                self.boundary_terms,
                self.holds_on,
                self.authority_effect,
            )
        )

    @classmethod
    def try_create(
        cls,
        patch_id: object,
        event_labels: Sequence[object],
        local_state: StateCarrier,
        boundary_terms: Mapping[str, object] | Sequence[tuple[str, object]] = (),
        holds_on: Sequence[str] = (),
    ) -> Result[CausalDiamondPatch, DomainError]:
        pid_res = _validate_nonempty_str(patch_id, "patch_id")
        if isinstance(pid_res, Err):
            return pid_res
        lbl_res = _validate_event_labels(event_labels, "event_labels")
        if isinstance(lbl_res, Err):
            return lbl_res
        state_res = _ensure_validated_state(local_state, f"patch {pid_res.value}")
        if isinstance(state_res, Err):
            return state_res
        expected_dim = 1 << len(lbl_res.value)
        if state_res.value.dim != expected_dim:
            return Err(
                DomainError(
                    "INCOMPATIBLE_DIMENSION",
                    f"Patch {pid_res.value} has {len(lbl_res.value)} events "
                    f"(expected dim {expected_dim}), got {state_res.value.dim}",
                ),
                refusal=True,
            )
        bt_res = _validate_boundary_terms(boundary_terms)
        if isinstance(bt_res, Err):
            return bt_res
        ho_res = _validate_str_tuple(holds_on, "holds_on")
        if isinstance(ho_res, Err):
            return ho_res
        return Ok(
            cls(
                patch_id=pid_res.value,
                event_labels=lbl_res.value,
                local_state=state_res.value,
                boundary_terms=bt_res.value,
                holds_on=ho_res.value,
            )
        )


@dataclass(frozen=True, slots=True)
class OverlapTerms:
    """Shared overlap Terms between two causal diamonds (pairings + intrinsic boundary terms)."""

    patch_a: str
    patch_b: str
    shared_events: tuple[int, ...] = ()
    observer_pairings: tuple[tuple[str, ObserverEffectPairing, ObserverEffectPairing], ...] = ()
    boundary_mismatches: tuple[tuple[str, Fraction, Fraction], ...] = ()
    shared_terms: tuple[str, ...] = ()
    marginal_l1_distance: Fraction = Fraction(0, 1)
    pairing_l1_discrepancy: Fraction = Fraction(0, 1)
    is_compatible: bool = True
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, OverlapTerms):
            return False
        return (
            self.patch_a,
            self.patch_b,
            self.shared_events,
            self.observer_pairings,
            self.boundary_mismatches,
            self.shared_terms,
            self.marginal_l1_distance,
            self.pairing_l1_discrepancy,
            self.is_compatible,
            self.authority_effect,
        ) == (
            other.patch_a,
            other.patch_b,
            other.shared_events,
            other.observer_pairings,
            other.boundary_mismatches,
            other.shared_terms,
            other.marginal_l1_distance,
            other.pairing_l1_discrepancy,
            other.is_compatible,
            other.authority_effect,
        )

    def __hash__(self) -> int:
        return hash(
            (
                OverlapTerms,
                self.patch_a,
                self.patch_b,
                self.shared_events,
                self.observer_pairings,
                self.boundary_mismatches,
                self.shared_terms,
                self.marginal_l1_distance,
                self.pairing_l1_discrepancy,
                self.is_compatible,
                self.authority_effect,
            )
        )


def _evaluate_shared_effects(
    red_a: DensityMatrix,
    red_b: DensityMatrix,
    shared_effects: Mapping[str, BasicMatrix[GaussianRational]] | None,
) -> Result[
    tuple[tuple[tuple[str, ObserverEffectPairing, ObserverEffectPairing], ...], Fraction],
    DomainError,
]:
    if not shared_effects:
        return Ok(((), Fraction(0, 1)))
    pairings: list[tuple[str, ObserverEffectPairing, ObserverEffectPairing]] = []
    discrepancy = Fraction(0, 1)
    for eff_name in sorted(shared_effects):
        name_res = _validate_nonempty_str(eff_name, "effect_name")
        if isinstance(name_res, Err):
            return name_res
        eff_mat = shared_effects[eff_name]
        if not isinstance(eff_mat, BasicMatrix) or not all(
            isinstance(x, GaussianRational) for x in eff_mat.as_slice()
        ):
            return Err(
                DomainError(
                    "INVALID_EFFECT",
                    f"Effect {eff_name!r} must be a BasicMatrix of GaussianRational entries",
                ),
                refusal=True,
            )
        if eff_mat.shape() != (red_a.dim, red_a.dim):
            continue
        pa_res = try_observer_pairing(eff_mat, red_a)
        if isinstance(pa_res, Err):
            return pa_res
        pb_res = try_observer_pairing(eff_mat, red_b)
        if isinstance(pb_res, Err):
            return pb_res
        discrepancy += (pa_res.value.expectation - pb_res.value.expectation).l1_component_norm()
        pairings.append((name_res.value, pa_res.value, pb_res.value))
    return Ok((tuple(pairings), discrepancy))


def compute_overlap_terms(
    patch_a: CausalDiamondPatch,
    patch_b: CausalDiamondPatch,
    shared_effects: Mapping[str, BasicMatrix[GaussianRational]] | None = None,
) -> Result[OverlapTerms, DomainError]:
    """Compare two patches solely on shared overlap events, shared effects, and boundary Terms."""
    if not isinstance(patch_a, CausalDiamondPatch) or not isinstance(patch_b, CausalDiamondPatch):
        return Err(
            DomainError("INVALID_PATCH", "Both operands must be CausalDiamondPatch instances"),
            refusal=True,
        )
    eff_val_res = _validate_shared_effects(shared_effects)
    if isinstance(eff_val_res, Err):
        return eff_val_res
    validated_effects = eff_val_res.value
    shared_events = tuple(sorted(set(patch_a.event_labels) & set(patch_b.event_labels)))
    marginal_l1 = Fraction(0, 1)
    pairing_disc = Fraction(0, 1)
    pairings: tuple[tuple[str, ObserverEffectPairing, ObserverEffectPairing], ...] = ()

    if shared_events:
        red_a_res = try_partial_trace_qubits(
            patch_a.local_state, patch_a.event_labels, shared_events
        )
        if isinstance(red_a_res, Err):
            return red_a_res
        red_b_res = try_partial_trace_qubits(
            patch_b.local_state, patch_b.event_labels, shared_events
        )
        if isinstance(red_b_res, Err):
            return red_b_res
        dist_res = try_entrywise_l1_distance(red_a_res.value, red_b_res.value)
        if isinstance(dist_res, Err):
            return dist_res
        marginal_l1 = dist_res.value
        eff_res = _evaluate_shared_effects(red_a_res.value, red_b_res.value, validated_effects)
        if isinstance(eff_res, Err):
            return eff_res
        pairings, pairing_disc = eff_res.value

    terms_a = dict(patch_a.boundary_terms)
    terms_b = dict(patch_b.boundary_terms)
    common_keys = sorted(set(terms_a) & set(terms_b))
    mismatches = tuple(
        (key, terms_a[key], terms_b[key]) for key in common_keys if terms_a[key] != terms_b[key]
    )
    shared_terms = tuple(sorted((set(patch_a.holds_on) & set(patch_b.holds_on)) | set(common_keys)))
    is_compat = marginal_l1 == 0 and pairing_disc == 0 and len(mismatches) == 0
    return Ok(
        OverlapTerms(
            patch_a=patch_a.patch_id,
            patch_b=patch_b.patch_id,
            shared_events=shared_events,
            observer_pairings=pairings,
            boundary_mismatches=mismatches,
            shared_terms=shared_terms,
            marginal_l1_distance=marginal_l1,
            pairing_l1_discrepancy=pairing_disc,
            is_compatible=is_compat,
        )
    )


def _validate_patch_list(patches: object) -> Result[list[CausalDiamondPatch], DomainError]:
    if isinstance(patches, (str, bytes)) or not isinstance(patches, Sequence):
        return Err(
            DomainError("INVALID_PATCH", "patches must be a sequence of CausalDiamondPatch"),
            refusal=True,
        )
    if not patches:
        return Err(
            DomainError("EMPTY_NETWORK", "PatchNetwork requires at least one patch"),
            refusal=True,
        )
    seen_ids: set[str] = set()
    patch_list: list[CausalDiamondPatch] = []
    for patch in patches:
        if not isinstance(patch, CausalDiamondPatch):
            return Err(
                DomainError("INVALID_PATCH", "All patches must be CausalDiamondPatch"),
                refusal=True,
            )
        if patch.patch_id in seen_ids:
            return Err(
                DomainError("DUPLICATE_PATCH", f"Duplicate patch_id {patch.patch_id!r}"),
                refusal=True,
            )
        seen_ids.add(patch.patch_id)
        patch_list.append(patch)
    return Ok(patch_list)


@dataclass(frozen=True, slots=True)
class PatchNetwork:
    """Finite network of overlapping causal diamonds and shared Terms."""

    patches: tuple[CausalDiamondPatch, ...]
    overlaps: tuple[OverlapTerms, ...]
    supplied_terms: tuple[str, ...] = ()
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, PatchNetwork):
            return False
        return (self.patches, self.overlaps, self.supplied_terms, self.authority_effect) == (
            other.patches,
            other.overlaps,
            other.supplied_terms,
            other.authority_effect,
        )

    def __hash__(self) -> int:
        return hash(
            (PatchNetwork, self.patches, self.overlaps, self.supplied_terms, self.authority_effect)
        )

    @classmethod
    def try_from_patches(
        cls,
        patches: Sequence[CausalDiamondPatch],
        shared_effects: Mapping[str, BasicMatrix[GaussianRational]] | None = None,
        supplied_terms: Sequence[str] = (),
    ) -> Result[PatchNetwork, DomainError]:
        patch_res = _validate_patch_list(patches)
        if isinstance(patch_res, Err):
            return patch_res
        patch_list = patch_res.value

        eff_res = _validate_shared_effects(shared_effects)
        if isinstance(eff_res, Err):
            return eff_res
        validated_effects = eff_res.value

        sup_res = _validate_str_tuple(supplied_terms, "supplied_terms")
        if isinstance(sup_res, Err):
            return sup_res

        overlaps: list[OverlapTerms] = []
        for idx_a in range(len(patch_list)):
            for idx_b in range(idx_a + 1, len(patch_list)):
                ov_res = compute_overlap_terms(
                    patch_list[idx_a], patch_list[idx_b], shared_effects=validated_effects
                )
                if isinstance(ov_res, Err):
                    return ov_res
                ov = ov_res.value
                if ov.shared_events or ov.shared_terms or ov.boundary_mismatches:
                    overlaps.append(ov)

        return Ok(
            cls(
                patches=tuple(patch_list),
                overlaps=tuple(overlaps),
                supplied_terms=sup_res.value,
            )
        )

    def all_event_labels(self) -> tuple[int, ...]:
        labels: set[int] = set()
        for patch in self.patches:
            labels.update(patch.event_labels)
        return tuple(sorted(labels))

    def to_overlap_nerve_presheaf(
        self,
    ) -> Result[tuple[QuantumPresheaf, tuple[tuple[int, int], ...]], DomainError]:
        """Build bipartite overlap-nerve CausalSet and QuantumPresheaf (O_ab < P_a, P_b)."""
        patch_idx = {p.patch_id: i for i, p in enumerate(self.patches)}
        events: list[CausalEvent] = [CausalEvent(i) for i in range(len(self.patches))]
        dims: list[tuple[int, int]] = [(i, p.local_state.dim) for i, p in enumerate(self.patches)]
        states: list[tuple[int, StateCarrier]] = [
            (i, p.local_state) for i, p in enumerate(self.patches)
        ]
        pairs: list[tuple[int, int]] = []
        next_lbl = len(self.patches)
        for ov in self.overlaps:
            if not ov.shared_events:
                continue
            pa = self.patches[patch_idx[ov.patch_a]]
            red_res = try_partial_trace_qubits(pa.local_state, pa.event_labels, ov.shared_events)
            if isinstance(red_res, Err):
                return red_res
            ov_lbl = next_lbl
            next_lbl += 1
            events.append(CausalEvent(ov_lbl))
            dims.append((ov_lbl, red_res.value.dim))
            states.append((ov_lbl, red_res.value))
            pairs.append((ov_lbl, patch_idx[ov.patch_a]))
            pairs.append((ov_lbl, patch_idx[ov.patch_b]))
        cs = CausalSet.from_relations(events, pairs)
        presheaf = QuantumPresheaf(
            causal_set=cs,
            dimensions=tuple(sorted(dims)),
            states=tuple(sorted(states)),
            event_indexed_qubits=False,
        )
        return Ok((presheaf, tuple(pairs)))


@dataclass(frozen=True, slots=True)
class GlueResidualReceipt:
    """Certified exact rational gluing residual receipt over a PatchNetwork."""

    phi_glue: Fraction
    phi_hermitian: Fraction
    phi_marginal: Fraction
    duality_gap: Fraction
    is_certified: bool
    is_globally_compatible: bool
    pairwise_compatible: bool
    cech_h1_betti: int
    optimal_global_weights: tuple[Fraction, ...]
    marginal_dual_witness: tuple[Fraction, ...]
    hermitian_dual_witness: tuple[Fraction, ...]
    scope: str = _DEFAULT_GLUE_SCOPE
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, GlueResidualReceipt):
            return False
        return (
            self.phi_glue,
            self.phi_hermitian,
            self.phi_marginal,
            self.duality_gap,
            self.is_certified,
            self.is_globally_compatible,
            self.pairwise_compatible,
            self.cech_h1_betti,
            self.optimal_global_weights,
            self.marginal_dual_witness,
            self.hermitian_dual_witness,
            self.scope,
            self.authority_effect,
        ) == (
            other.phi_glue,
            other.phi_hermitian,
            other.phi_marginal,
            other.duality_gap,
            other.is_certified,
            other.is_globally_compatible,
            other.pairwise_compatible,
            other.cech_h1_betti,
            other.optimal_global_weights,
            other.marginal_dual_witness,
            other.hermitian_dual_witness,
            other.scope,
            other.authority_effect,
        )

    def __hash__(self) -> int:
        return hash(
            (
                GlueResidualReceipt,
                self.phi_glue,
                self.phi_hermitian,
                self.phi_marginal,
                self.duality_gap,
                self.is_certified,
                self.is_globally_compatible,
                self.pairwise_compatible,
                self.cech_h1_betti,
                self.optimal_global_weights,
                self.marginal_dual_witness,
                self.hermitian_dual_witness,
                self.scope,
                self.authority_effect,
            )
        )


@dataclass(frozen=True, slots=True)
class HorizonCapacityReceipt:
    """Unified gluing residual, Schur rank/trace, Cech H^1, and supplies_terms capacity."""

    glue_receipt: GlueResidualReceipt
    gram_report: GramSchurReport
    schur_rank: int
    schur_trace: Fraction
    cech_h1_betti: int
    observable_descends: bool
    observable_bit_deficit: int
    fibre_collision_witness: tuple[str, str] | None
    min_additional_linear_terms: int
    min_additional_bits: int
    required_supplies_terms: tuple[str, ...]
    descent_possible_without_new_terms: bool
    scope: str = _DEFAULT_CAPACITY_SCOPE
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, HorizonCapacityReceipt):
            return False
        return (
            self.glue_receipt,
            self.gram_report,
            self.schur_rank,
            self.schur_trace,
            self.cech_h1_betti,
            self.observable_descends,
            self.observable_bit_deficit,
            self.fibre_collision_witness,
            self.min_additional_linear_terms,
            self.min_additional_bits,
            self.required_supplies_terms,
            self.descent_possible_without_new_terms,
            self.scope,
            self.authority_effect,
        ) == (
            other.glue_receipt,
            other.gram_report,
            other.schur_rank,
            other.schur_trace,
            other.cech_h1_betti,
            other.observable_descends,
            other.observable_bit_deficit,
            other.fibre_collision_witness,
            other.min_additional_linear_terms,
            other.min_additional_bits,
            other.required_supplies_terms,
            other.descent_possible_without_new_terms,
            other.scope,
            other.authority_effect,
        )

    def __hash__(self) -> int:
        return hash(
            (
                HorizonCapacityReceipt,
                self.glue_receipt,
                self.gram_report,
                self.schur_rank,
                self.schur_trace,
                self.cech_h1_betti,
                self.observable_descends,
                self.observable_bit_deficit,
                self.fibre_collision_witness,
                self.min_additional_linear_terms,
                self.min_additional_bits,
                self.required_supplies_terms,
                self.descent_possible_without_new_terms,
                self.scope,
                self.authority_effect,
            )
        )


@dataclass(frozen=True, slots=True)
class C12DescentDeficitWitness:
    """Bounded realization of C12/C12b as a finite-family Terms descent deficit."""

    incomplete_receipt: HorizonCapacityReceipt
    c2_incomplete_receipt: HorizonCapacityReceipt
    c2_completed_receipt: HorizonCapacityReceipt | None
    specker_pairwise_compatible_receipt: GlueResidualReceipt
    scope: str = _DEFAULT_CAPACITY_SCOPE
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, C12DescentDeficitWitness):
            return False
        return (
            self.incomplete_receipt,
            self.c2_incomplete_receipt,
            self.c2_completed_receipt,
            self.specker_pairwise_compatible_receipt,
            self.scope,
            self.authority_effect,
        ) == (
            other.incomplete_receipt,
            other.c2_incomplete_receipt,
            other.c2_completed_receipt,
            other.specker_pairwise_compatible_receipt,
            other.scope,
            other.authority_effect,
        )

    def __hash__(self) -> int:
        return hash(
            (
                C12DescentDeficitWitness,
                self.incomplete_receipt,
                self.c2_incomplete_receipt,
                self.c2_completed_receipt,
                self.specker_pairwise_compatible_receipt,
                self.scope,
                self.authority_effect,
            )
        )


class _SimplexMarginalTableau:
    """Exact Fraction tableau for min_{p >= 0, 1^T p = 1} ||M p - b||_1."""

    __slots__ = ("basis", "init_s_cols", "m", "n_cols", "rc", "rhs", "row_signs", "rows")

    def __init__(
        self,
        rows: list[list[Fraction]],
        rhs: list[Fraction],
        rc: list[Fraction],
        basis: list[int],
        row_signs: list[int],
        init_s_cols: list[int],
        n_cols: int,
        m: int,
    ) -> None:
        self.rows = rows
        self.rhs = rhs
        self.rc = rc
        self.basis = basis
        self.row_signs = row_signs
        self.init_s_cols = init_s_cols
        self.n_cols = n_cols
        self.m = m


def _build_simplex_marginal_tableau(
    matrix_m: list[list[Fraction]],
    rhs_b: list[Fraction],
) -> _SimplexMarginalTableau:
    m = len(rhs_b)
    n_cols = len(matrix_m[0])
    total_vars = n_cols + 2 * m
    rows: list[list[Fraction]] = []
    rhs: list[Fraction] = []

    row0 = [Fraction(1, 1)] * n_cols + [Fraction(0, 1)] * (2 * m)
    rows.append(row0)
    rhs.append(Fraction(1, 1))
    basis = [0]
    row_signs: list[int] = []
    init_s_cols: list[int] = []

    for i in range(m):
        d_i = rhs_b[i] - matrix_m[i][0]
        sig = 1 if d_i >= 0 else -1
        row_signs.append(sig)
        rhs.append(d_i * sig)
        r_vec = [Fraction(0, 1)] * total_vars
        for g in range(1, n_cols):
            r_vec[g] = (matrix_m[i][g] - matrix_m[i][0]) * sig
        s_plus = n_cols + i
        s_minus = n_cols + m + i
        r_vec[s_plus] = Fraction(sig, 1)
        r_vec[s_minus] = Fraction(-sig, 1)
        rows.append(r_vec)
        s_init = s_plus if sig == 1 else s_minus
        basis.append(s_init)
        init_s_cols.append(s_init)

    rc = [Fraction(0, 1)] * n_cols + [Fraction(1, 1)] * (2 * m)
    for row_vec in rows[1:]:
        for col in range(total_vars):
            rc[col] -= row_vec[col]
    return _SimplexMarginalTableau(
        rows=rows,
        rhs=rhs,
        rc=rc,
        basis=basis,
        row_signs=row_signs,
        init_s_cols=init_s_cols,
        n_cols=n_cols,
        m=m,
    )


def _marginal_leaving_bland(tab: _SimplexMarginalTableau, enter_col: int) -> int | None:
    best_row: int | None = None
    best_ratio: Fraction | None = None
    for i, r_vec in enumerate(tab.rows):
        a_ie = r_vec[enter_col]
        if a_ie <= 0:
            continue
        ratio = tab.rhs[i] / a_ie
        if (
            best_ratio is None
            or ratio < best_ratio
            or (ratio == best_ratio and best_row is not None and tab.basis[i] < tab.basis[best_row])
        ):
            best_ratio = ratio
            best_row = i
    return best_row


def _marginal_pivot(tab: _SimplexMarginalTableau, leave_row: int, enter_col: int) -> None:
    piv = tab.rows[leave_row][enter_col]
    tab.rows[leave_row] = [val / piv for val in tab.rows[leave_row]]
    tab.rhs[leave_row] /= piv

    p_row = tab.rows[leave_row]
    p_rhs = tab.rhs[leave_row]
    total_vars = len(p_row)
    for i, r_vec in enumerate(tab.rows):
        if i != leave_row and r_vec[enter_col] != 0:
            factor = r_vec[enter_col]
            tab.rows[i] = [r_vec[k] - factor * p_row[k] for k in range(total_vars)]
            tab.rhs[i] -= factor * p_rhs

    rc_factor = tab.rc[enter_col]
    if rc_factor != 0:
        tab.rc = [tab.rc[k] - rc_factor * p_row[k] for k in range(total_vars)]
    tab.basis[leave_row] = enter_col


def _verify_simplex_marginal_certificate(
    matrix_m: list[list[Fraction]],
    rhs_b: list[Fraction],
    p_star: list[Fraction],
    y_dual: list[Fraction],
) -> Result[tuple[Fraction, Fraction], DomainError]:
    if any(p_g < 0 for p_g in p_star) or sum(p_star, Fraction(0, 1)) != Fraction(1, 1):
        return Err(
            DomainError(
                "PRIMAL_INFEASIBLE",
                "Marginal simplex solution violates probability simplex",
            ),
            refusal=True,
        )
    if any(abs(y_i) > Fraction(1, 1) for y_i in y_dual):
        return Err(
            DomainError("DUAL_INFEASIBLE", "Marginal dual witness violates ||y||_inf <= 1"),
            refusal=True,
        )
    m = len(rhs_b)
    n_cols = len(matrix_m[0]) if m > 0 else len(p_star)
    primal_obj = Fraction(0, 1)
    for i in range(m):
        mp_i = sum((matrix_m[i][g] * p_star[g] for g in range(n_cols)), Fraction(0, 1))
        primal_obj += abs(mp_i - rhs_b[i])
    mt_y = [
        sum((matrix_m[i][g] * y_dual[i] for i in range(m)), Fraction(0, 1))
        for g in range(n_cols)
    ]
    y_dot_b = sum((y_dual[i] * rhs_b[i] for i in range(m)), Fraction(0, 1))
    dual_obj = y_dot_b - max(mt_y)
    if primal_obj != dual_obj:
        return Err(
            DomainError(
                "DUALITY_GAP_NONZERO",
                f"Exact marginal duality gap {abs(primal_obj - dual_obj)} != 0",
            ),
            refusal=True,
        )
    return Ok((primal_obj, dual_obj))


def _solve_single_column_marginal(
    matrix_m: list[list[Fraction]],
    rhs_b: list[Fraction],
) -> Result[tuple[Fraction, Fraction, tuple[Fraction, ...], tuple[Fraction, ...]], DomainError]:
    p_star = [Fraction(1, 1)]
    y_dual = [
        Fraction(1, 1)
        if rhs_b[i] > matrix_m[i][0]
        else (Fraction(-1, 1) if rhs_b[i] < matrix_m[i][0] else Fraction(0, 1))
        for i in range(len(rhs_b))
    ]
    cert = _verify_simplex_marginal_certificate(matrix_m, rhs_b, p_star, y_dual)
    if isinstance(cert, Err):
        return cert
    return Ok((cert.value[0], cert.value[1], tuple(p_star), tuple(y_dual)))


def _run_simplex_marginal_loop(
    tab: _SimplexMarginalTableau,
    max_iterations: int,
) -> Result[None, DomainError]:
    iterations = 0
    while True:
        enter_col = next((col for col, val in enumerate(tab.rc) if val < 0), None)
        if enter_col is None:
            return Ok(None)
        if iterations >= max_iterations:
            return Err(
                DomainError(
                    "MAX_ITERATIONS_EXCEEDED",
                    f"Marginal simplex exceeded max_iterations={max_iterations}",
                ),
                refusal=True,
            )
        leave_row = _marginal_leaving_bland(tab, enter_col)
        if leave_row is None:
            return Err(
                DomainError("UNBOUNDED_TABLEAU", "Unbounded marginal simplex tableau"),
                refusal=True,
            )
        _marginal_pivot(tab, leave_row, enter_col)
        iterations += 1


def _validate_marginal_problem(
    matrix_m: list[list[Fraction]],
    rhs_b: list[Fraction],
    max_iterations: int,
) -> Result[int, DomainError]:
    if (
        isinstance(max_iterations, bool)
        or not isinstance(max_iterations, int)
        or max_iterations < 0
    ):
        return Err(
            DomainError(
                "INVALID_BOUND", f"max_iterations must be >= 0 int, got {max_iterations!r}"
            ),
            refusal=True,
        )
    m = len(rhs_b)
    if len(matrix_m) != m:
        return Err(
            DomainError("SHAPE_MISMATCH", f"M rows {len(matrix_m)} != b len {m}"),
            refusal=True,
        )
    if m == 0:
        return Ok(0)
    n_cols = len(matrix_m[0])
    if n_cols == 0:
        return Err(
            DomainError("EMPTY_SIMPLEX", "Probability simplex dimension must be >= 1"),
            refusal=True,
        )
    if any(len(row) != n_cols for row in matrix_m):
        return Err(
            DomainError("RAGGED_MATRIX", "All rows of M must have equal length"),
            refusal=True,
        )
    return Ok(n_cols)


def _solve_simplex_marginal_l1(
    matrix_m: list[list[Fraction]],
    rhs_b: list[Fraction],
    max_iterations: int = 10_000,
) -> Result[tuple[Fraction, Fraction, tuple[Fraction, ...], tuple[Fraction, ...]], DomainError]:
    """Solve min_{p >= 0, sum p = 1} ||M p - b||_1 exactly over Fraction via Bland Simplex."""
    val_res = _validate_marginal_problem(matrix_m, rhs_b, max_iterations)
    if isinstance(val_res, Err):
        return val_res
    n_cols = val_res.value
    m = len(rhs_b)
    if m == 0:
        return Ok((Fraction(0, 1), Fraction(0, 1), (), ()))
    if n_cols == 1:
        return _solve_single_column_marginal(matrix_m, rhs_b)

    tab = _build_simplex_marginal_tableau(matrix_m, rhs_b)
    loop_res = _run_simplex_marginal_loop(tab, max_iterations)
    if isinstance(loop_res, Err):
        return loop_res

    x_sol = [Fraction(0, 1)] * (n_cols + 2 * m)
    for row_idx, var_idx in enumerate(tab.basis):
        x_sol[var_idx] = tab.rhs[row_idx]
    p_star = x_sol[:n_cols]
    y_dual = [
        tab.row_signs[i] * (Fraction(1, 1) - tab.rc[tab.init_s_cols[i]])
        for i in range(m)
    ]
    cert = _verify_simplex_marginal_certificate(matrix_m, rhs_b, p_star, y_dual)
    if isinstance(cert, Err):
        return cert
    return Ok((cert.value[0], cert.value[1], tuple(p_star), tuple(y_dual)))


def _pack_bitmask(index: int, shifts: tuple[int, ...]) -> int:
    n_bits = len(shifts)
    mask = 0
    for pos, shift in enumerate(shifts):
        if (index >> (n_bits - 1 - pos)) & 1:
            mask |= 1 << shift
    return mask


def _patch_masks(
    all_events: tuple[int, ...],
    patch_events: tuple[int, ...],
) -> tuple[tuple[int, ...], tuple[int, ...]]:
    global_pos = {ev: idx for idx, ev in enumerate(all_events)}
    n = len(all_events)
    keep_set = set(patch_events)
    traced_events = tuple(ev for ev in all_events if ev not in keep_set)
    keep_shifts = tuple(n - 1 - global_pos[ev] for ev in patch_events)
    traced_shifts = tuple(n - 1 - global_pos[ev] for ev in traced_events)
    keep_dim = 1 << len(patch_events)
    traced_dim = 1 << len(traced_events)
    keep_masks = tuple(_pack_bitmask(r, keep_shifts) for r in range(keep_dim))
    trace_masks = tuple(_pack_bitmask(t, traced_shifts) for t in range(traced_dim))
    return keep_masks, trace_masks


def _build_diagonal_marginal_system(
    network: PatchNetwork,
    all_events: tuple[int, ...],
) -> tuple[list[list[Fraction]], list[Fraction]]:
    n_global = 1 << len(all_events)
    matrix_m: list[list[Fraction]] = []
    rhs_b: list[Fraction] = []
    for patch in network.patches:
        keep_masks, trace_masks = _patch_masks(all_events, patch.event_labels)
        for r_idx, base_r in enumerate(keep_masks):
            row = [Fraction(0, 1)] * n_global
            for t_bits in trace_masks:
                row[base_r | t_bits] = Fraction(1, 1)
            matrix_m.append(row)
            rhs_b.append(patch.local_state.entry(r_idx, r_idx).re)
    return matrix_m, rhs_b


def _add_hermitian_param(
    row: list[Fraction],
    r_glob: int,
    c_glob: int,
    dim_global: int,
    diag_offset: int,
    off_idx: dict[tuple[int, int], int],
    is_imag: bool,
    rhs_shift: list[Fraction],
) -> None:
    if r_glob == c_glob:
        if is_imag:
            return
        if r_glob < dim_global - 1:
            row[diag_offset + r_glob] += Fraction(1, 1)
        else:
            for k in range(dim_global - 1):
                row[diag_offset + k] -= Fraction(1, 1)
            rhs_shift[0] -= Fraction(1, 1)
        return
    lo, hi = (r_glob, c_glob) if r_glob < c_glob else (c_glob, r_glob)
    base_col = off_idx[(lo, hi)]
    if not is_imag:
        row[base_col] += Fraction(1, 1)
    else:
        sign = Fraction(1, 1) if r_glob < c_glob else Fraction(-1, 1)
        row[base_col + 1] += sign


def _append_patch_hermitian_rows(
    patch: CausalDiamondPatch,
    all_events: tuple[int, ...],
    dim_global: int,
    total_cols: int,
    off_idx: dict[tuple[int, int], int],
    a_rows: list[list[Fraction]],
    b_vec: list[Fraction],
) -> None:
    keep_masks, trace_masks = _patch_masks(all_events, patch.event_labels)
    keep_dim = len(keep_masks)
    for r_loc in range(keep_dim):
        base_r = keep_masks[r_loc]
        for c_loc in range(r_loc, keep_dim):
            base_c = keep_masks[c_loc]
            row_re = [Fraction(0, 1)] * total_cols
            shift_re = [Fraction(0, 1)]
            for t_bits in trace_masks:
                _add_hermitian_param(
                    row_re,
                    base_r | t_bits,
                    base_c | t_bits,
                    dim_global,
                    0,
                    off_idx,
                    False,
                    shift_re,
                )
            a_rows.append(row_re)
            b_vec.append(patch.local_state.entry(r_loc, c_loc).re + shift_re[0])
            if r_loc != c_loc:
                row_im = [Fraction(0, 1)] * total_cols
                shift_im = [Fraction(0, 1)]
                for t_bits in trace_masks:
                    _add_hermitian_param(
                        row_im,
                        base_r | t_bits,
                        base_c | t_bits,
                        dim_global,
                        0,
                        off_idx,
                        True,
                        shift_im,
                    )
                a_rows.append(row_im)
                b_vec.append(patch.local_state.entry(r_loc, c_loc).im + shift_im[0])


def _build_hermitian_system(
    network: PatchNetwork,
    all_events: tuple[int, ...],
) -> tuple[list[list[Fraction]], list[Fraction]]:
    dim_global = 1 << len(all_events)
    off_idx: dict[tuple[int, int], int] = {}
    col_cursor = max(0, dim_global - 1)
    for r_g in range(dim_global):
        for c_g in range(r_g + 1, dim_global):
            off_idx[(r_g, c_g)] = col_cursor
            col_cursor += 2
    term_keys = sorted({k for p in network.patches for k, _ in p.boundary_terms})
    term_col = {k: col_cursor + idx for idx, k in enumerate(term_keys)}
    total_cols = col_cursor + len(term_keys)

    a_rows: list[list[Fraction]] = []
    b_vec: list[Fraction] = []
    for patch in network.patches:
        _append_patch_hermitian_rows(
            patch, all_events, dim_global, total_cols, off_idx, a_rows, b_vec
        )
        for k, val in patch.boundary_terms:
            row_t = [Fraction(0, 1)] * total_cols
            row_t[term_col[k]] = Fraction(1, 1)
            a_rows.append(row_t)
            b_vec.append(val)
    return a_rows, b_vec


def _append_candidate_patch_terms(
    patch: CausalDiamondPatch,
    red_states: list[DensityMatrix],
    shared_effects: Mapping[str, BasicMatrix[GaussianRational]],
    matrix_m: list[list[Fraction]],
    rhs_b: list[Fraction],
) -> Result[None, DomainError]:
    dim = patch.local_state.dim
    for r_loc in range(dim):
        for c_loc in range(r_loc, dim):
            matrix_m.append([rho.entry(r_loc, c_loc).re for rho in red_states])
            rhs_b.append(patch.local_state.entry(r_loc, c_loc).re)
            if r_loc != c_loc:
                matrix_m.append([rho.entry(r_loc, c_loc).im for rho in red_states])
                rhs_b.append(patch.local_state.entry(r_loc, c_loc).im)
    if not shared_effects:
        return Ok(None)
    for eff_name in sorted(shared_effects):
        eff_mat = shared_effects[eff_name]
        if eff_mat.shape() != (dim, dim):
            continue
        obs_res = try_observer_pairing(eff_mat, patch.local_state)
        if isinstance(obs_res, Err):
            return obs_res
        cand_vals_re: list[Fraction] = []
        cand_vals_im: list[Fraction] = []
        for rho in red_states:
            p_res = try_observer_pairing(eff_mat, rho)
            if isinstance(p_res, Err):
                return p_res
            cand_vals_re.append(p_res.value.expectation.re)
            cand_vals_im.append(p_res.value.expectation.im)
        matrix_m.append(cand_vals_re)
        rhs_b.append(obs_res.value.expectation.re)
        matrix_m.append(cand_vals_im)
        rhs_b.append(obs_res.value.expectation.im)
    return Ok(None)


def _validate_global_candidates(
    all_events: tuple[int, ...],
    global_candidates: object,
) -> Result[list[DensityMatrix], DomainError]:
    if isinstance(global_candidates, (str, bytes)) or not isinstance(global_candidates, Sequence):
        return Err(
            DomainError("INVALID_CANDIDATES", "global_candidates must be a sequence of states"),
            refusal=True,
        )
    if not global_candidates:
        return Err(
            DomainError("EMPTY_CANDIDATES", "global_candidates must be non-empty when supplied"),
            refusal=True,
        )
    dim_global = 1 << len(all_events)
    validated: list[DensityMatrix] = []
    for idx, cand in enumerate(global_candidates):
        res = _ensure_validated_state(cand, f"global_candidates[{idx}]")
        if isinstance(res, Err):
            return res
        if res.value.dim != dim_global:
            return Err(
                DomainError(
                    "INCOMPATIBLE_DIMENSION",
                    f"global_candidates[{idx}] dim {res.value.dim} != "
                    f"2^{len(all_events)}={dim_global}",
                ),
                refusal=True,
            )
        validated.append(res.value)
    return Ok(validated)


def _append_candidate_boundary_terms(
    network: PatchNetwork,
    matrix_m: list[list[Fraction]],
    rhs_b: list[Fraction],
    n_cand: int,
) -> tuple[list[list[Fraction]], list[Fraction]]:
    term_keys = sorted({k for p in network.patches for k, _ in p.boundary_terms})
    if not term_keys:
        return matrix_m, rhs_b
    n_terms = len(term_keys)
    term_col = {k: n_cand + idx for idx, k in enumerate(term_keys)}
    a_herm = [list(row) + [Fraction(0, 1)] * n_terms for row in matrix_m]
    b_herm = list(rhs_b)
    for patch in network.patches:
        for k, val in patch.boundary_terms:
            row_t = [Fraction(0, 1)] * (n_cand + n_terms)
            row_t[term_col[k]] = Fraction(1, 1)
            a_herm.append(row_t)
            b_herm.append(val)
    return a_herm, b_herm


def _solve_with_global_candidates(
    network: PatchNetwork,
    all_events: tuple[int, ...],
    global_candidates: Sequence[StateCarrier],
    shared_effects: Mapping[str, BasicMatrix[GaussianRational]],
    max_iterations: int,
) -> Result[
    tuple[
        Fraction,
        Fraction,
        Fraction,
        bool,
        tuple[Fraction, ...],
        tuple[Fraction, ...],
        tuple[Fraction, ...],
    ],
    DomainError,
]:
    val_res = _validate_global_candidates(all_events, global_candidates)
    if isinstance(val_res, Err):
        return val_res
    validated = val_res.value

    matrix_m: list[list[Fraction]] = []
    rhs_b: list[Fraction] = []
    for patch in network.patches:
        red_states: list[DensityMatrix] = []
        for cand_rho in validated:
            r_res = try_partial_trace_qubits(cand_rho, all_events, patch.event_labels)
            if isinstance(r_res, Err):
                return r_res
            red_states.append(r_res.value)
        app_res = _append_candidate_patch_terms(
            patch, red_states, shared_effects, matrix_m, rhs_b
        )
        if isinstance(app_res, Err):
            return app_res

    simplex_res = _solve_simplex_marginal_l1(matrix_m, rhs_b, max_iterations=max_iterations)
    if isinstance(simplex_res, Err):
        return simplex_res
    phi_m, dual_obj, p_star, y_dual = simplex_res.value
    a_herm, b_herm = _append_candidate_boundary_terms(network, matrix_m, rhs_b, len(validated))
    herm_res = solve_exact_l1_quotient_checked(b_herm, a_herm, max_iterations=max_iterations)
    if isinstance(herm_res, Err):
        return herm_res
    gap = max(herm_res.value.duality_gap, abs(phi_m - dual_obj))
    is_cert = herm_res.value.is_certified and gap == 0
    return Ok(
        (
            herm_res.value.primal_obj,
            phi_m,
            gap,
            is_cert,
            p_star,
            y_dual,
            herm_res.value.dual_witness,
        )
    )


def _validate_glue_inputs(
    network: object,
    shared_effects: object,
    max_events: object,
    max_iterations: object,
) -> Result[
    tuple[PatchNetwork, tuple[int, ...], dict[str, BasicMatrix[GaussianRational]]],
    DomainError,
]:
    if not isinstance(network, PatchNetwork):
        return Err(
            DomainError("INVALID_NETWORK", "network must be a PatchNetwork"),
            refusal=True,
        )
    if isinstance(max_events, bool) or not isinstance(max_events, int) or max_events < 1:
        return Err(
            DomainError("INVALID_BOUND", f"max_events must be >= 1 int, got {max_events!r}"),
            refusal=True,
        )
    if (
        isinstance(max_iterations, bool)
        or not isinstance(max_iterations, int)
        or max_iterations < 0
    ):
        return Err(
            DomainError(
                "INVALID_BOUND", f"max_iterations must be >= 0 int, got {max_iterations!r}"
            ),
            refusal=True,
        )
    eff_res = _validate_shared_effects(shared_effects)
    if isinstance(eff_res, Err):
        return eff_res
    all_events = network.all_event_labels()
    if len(all_events) > max_events:
        return Err(
            DomainError(
                "ALLOCATION_LIMIT_EXCEEDED",
                f"Network spans {len(all_events)} events > max_events={max_events}",
            ),
            refusal=True,
        )
    return Ok((network, all_events, eff_res.value))


def compute_glue_lp_residual(
    network: PatchNetwork,
    global_candidates: Sequence[StateCarrier] | None = None,
    shared_effects: Mapping[str, BasicMatrix[GaussianRational]] | None = None,
    max_events: int = 8,
    max_iterations: int = 10_000,
) -> Result[GlueResidualReceipt, DomainError]:
    """Compute exact Phi_glue = max(Phi_hermitian, Phi_marginal) + dual certificates."""
    val_res = _validate_glue_inputs(network, shared_effects, max_events, max_iterations)
    if isinstance(val_res, Err):
        return val_res
    net, all_events, validated_effects = val_res.value

    nerve_res = net.to_overlap_nerve_presheaf()
    if isinstance(nerve_res, Err):
        return nerve_res
    presheaf, _ = nerve_res.value
    h1_res = CechCohomology(presheaf).try_cech_h1_dimension()
    if isinstance(h1_res, Err):
        return h1_res
    cech_h1 = h1_res.value
    pairwise_compat = all(ov.is_compatible for ov in net.overlaps)

    if global_candidates is not None:
        cand_res = _solve_with_global_candidates(
            net, all_events, global_candidates, validated_effects, max_iterations
        )
        if isinstance(cand_res, Err):
            return cand_res
        phi_h, phi_m, gap, is_cert, p_star, y_dual, herm_dual = cand_res.value
        phi_glue = max(phi_h, phi_m)
        return Ok(
            GlueResidualReceipt(
                phi_glue=phi_glue,
                phi_hermitian=phi_h,
                phi_marginal=phi_m,
                duality_gap=gap,
                is_certified=is_cert,
                is_globally_compatible=phi_glue == 0,
                pairwise_compatible=pairwise_compat,
                cech_h1_betti=cech_h1,
                optimal_global_weights=p_star,
                marginal_dual_witness=y_dual,
                hermitian_dual_witness=herm_dual,
            )
        )

    a_herm, b_herm = _build_hermitian_system(net, all_events)
    herm_res = solve_exact_l1_quotient_checked(b_herm, a_herm, max_iterations=max_iterations)
    if isinstance(herm_res, Err):
        return herm_res
    m_diag, b_diag = _build_diagonal_marginal_system(net, all_events)
    marg_res = _solve_simplex_marginal_l1(m_diag, b_diag, max_iterations=max_iterations)
    if isinstance(marg_res, Err):
        return marg_res
    phi_h = herm_res.value.primal_obj
    phi_m, dual_m, p_star, y_dual = marg_res.value
    gap = max(herm_res.value.duality_gap, abs(phi_m - dual_m))
    phi_glue = max(phi_h, phi_m)
    is_cert = herm_res.value.is_certified and gap == 0
    return Ok(
        GlueResidualReceipt(
            phi_glue=phi_glue,
            phi_hermitian=phi_h,
            phi_marginal=phi_m,
            duality_gap=gap,
            is_certified=is_cert,
            is_globally_compatible=phi_glue == 0,
            pairwise_compatible=pairwise_compat,
            cech_h1_betti=cech_h1,
            optimal_global_weights=p_star,
            marginal_dual_witness=y_dual,
            hermitian_dual_witness=herm_res.value.dual_witness,
        )
    )


def _coerce_obs_value(val: object, label: str) -> Result[Fraction | str, DomainError]:
    if isinstance(val, str):
        return Ok(val)
    q_res = coerce_exact_fraction(val)
    if isinstance(q_res, Err):
        return Err(
            DomainError(q_res.error.code, f"{label}: {q_res.error.message}"),
            refusal=True,
        )
    return Ok(q_res.value)


def _ensure_hashable(value: object, label: str) -> Result[object, DomainError]:
    try:
        hash(value)
    except TypeError:
        return Err(
            DomainError(
                "UNHASHABLE_PROJECTION",
                f"{label} must be hashable, got {type(value).__name__}",
            ),
            refusal=True,
        )
    return Ok(value)


def _build_observable_fibres(
    projection_map: Mapping[K, object],
    observable_values: Mapping[K, int | Fraction | str],
) -> Result[dict[object, dict[Fraction | str, K]], DomainError]:
    fibres: dict[object, dict[Fraction | str, K]] = {}
    for key, proj_val in projection_map.items():
        hash_res = _ensure_hashable(proj_val, f"projection_map[{key!r}]")
        if isinstance(hash_res, Err):
            return hash_res
        obs_res = _coerce_obs_value(observable_values[key], f"observable[{key!r}]")
        if isinstance(obs_res, Err):
            return obs_res
        bucket = fibres.setdefault(proj_val, {})
        bucket.setdefault(obs_res.value, key)
    return Ok(fibres)


def check_observable_descent(
    projection_map: Mapping[K, object],
    observable_values: Mapping[K, int | Fraction | str],
) -> Result[tuple[bool, int, tuple[str, str] | None], DomainError]:
    """Check descend_exists_iff (fiber constancy) and compute bit deficit ceil(log2 k_max)."""
    if not isinstance(projection_map, Mapping) or not isinstance(observable_values, Mapping):
        return Err(
            DomainError(
                "INVALID_OBSERVABLE_DOMAIN",
                "projection_map and observable_values must be mappings",
            ),
            refusal=True,
        )
    if not projection_map or not observable_values:
        return Err(
            DomainError(
                "EMPTY_OBSERVABLE_DOMAIN",
                "projection_map and observable_values must be non-empty",
            ),
            refusal=True,
        )
    if set(projection_map.keys()) != set(observable_values.keys()):
        return Err(
            DomainError(
                "KEY_MISMATCH",
                "projection_map and observable_values must share identical keys",
            ),
            refusal=True,
        )
    fibres_res = _build_observable_fibres(projection_map, observable_values)
    if isinstance(fibres_res, Err):
        return fibres_res

    max_vals = 1
    collision: tuple[str, str] | None = None
    for bucket in fibres_res.value.values():
        if len(bucket) > max_vals:
            max_vals = len(bucket)
        if collision is None and len(bucket) >= 2:
            keys_list = list(bucket.values())
            collision = (str(keys_list[0]), str(keys_list[1]))
    descends = max_vals <= 1
    bit_deficit = (max_vals - 1).bit_length()
    return Ok((descends, bit_deficit, collision))


def _collect_required_terms(
    glue_receipt: GlueResidualReceipt,
    schur_rank: int,
    obs_bit_deficit: int,
    obs_descends: bool,
) -> tuple[str, ...]:
    terms: list[str] = []
    if glue_receipt.phi_glue > 0:
        terms.append("overlap_global_gluing_terms")
        if glue_receipt.cech_h1_betti > 0:
            terms.append(f"cech_h1_cycle_terms:betti={glue_receipt.cech_h1_betti}")
    if schur_rank > 0:
        terms.append(f"schur_residual_terms:rank={schur_rank}")
    if not obs_descends:
        terms.append(f"observable_fibre_terms:bits={obs_bit_deficit}")
    return tuple(terms)


def horizon_capacity_deficit(
    network: PatchNetwork,
    gram: Sequence[Sequence[object]],
    product_count: object,
    observable_values: Mapping[int | str, int | Fraction | str] | None = None,
    projection_map: Mapping[int | str, object] | None = None,
    global_candidates: Sequence[StateCarrier] | None = None,
) -> Result[HorizonCapacityReceipt, DomainError]:
    """Unify Phi_glue, Cech H^1, Schur rank/trace, and observable-fibre bit deficit."""
    glue_res = compute_glue_lp_residual(network, global_candidates=global_candidates)
    if isinstance(glue_res, Err):
        return glue_res
    gram_res = gram_schur_report(gram, product_count)
    if isinstance(gram_res, Err):
        return gram_res

    glue = glue_res.value
    g_rep = gram_res.value
    if (observable_values is None) != (projection_map is None):
        return Err(
            DomainError(
                "MISSING_PROJECTION_OR_OBSERVABLE",
                "observable_values and projection_map must both be provided or both omitted",
            ),
            refusal=True,
        )
    if observable_values is not None and projection_map is not None:
        obs_res = check_observable_descent(projection_map, observable_values)
        if isinstance(obs_res, Err):
            return obs_res
        obs_descends, obs_bits, collision = obs_res.value
    else:
        obs_descends = g_rep.schur_rank == 0
        obs_bits = 1 if g_rep.schur_rank > 0 else 0
        collision = None

    min_lin = g_rep.schur_rank
    min_bits = max(
        obs_bits,
        1 if g_rep.schur_rank > 0 else 0,
        1 if glue.phi_glue > 0 else 0,
    )
    can_descend = glue.phi_glue == 0 and g_rep.schur_rank == 0 and obs_descends
    req_terms = _collect_required_terms(glue, g_rep.schur_rank, obs_bits, obs_descends)
    return Ok(
        HorizonCapacityReceipt(
            glue_receipt=glue,
            gram_report=g_rep,
            schur_rank=g_rep.schur_rank,
            schur_trace=g_rep.schur_trace,
            cech_h1_betti=glue.cech_h1_betti,
            observable_descends=obs_descends,
            observable_bit_deficit=obs_bits,
            fibre_collision_witness=collision,
            min_additional_linear_terms=min_lin,
            min_additional_bits=min_bits,
            required_supplies_terms=req_terms,
            descent_possible_without_new_terms=can_descend,
        )
    )


def _dot_gram(vectors: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    return [
        [sum((x * y for x, y in zip(u, v, strict=True)), Fraction(0, 1)) for v in vectors]
        for u in vectors
    ]


def _make_two_patch_compatible_network() -> Result[PatchNetwork, DomainError]:
    half = Fraction(1, 2)
    bell_like = DensityMatrix.from_diagonal_probs([half, Fraction(0, 1), Fraction(0, 1), half])
    p_a_res = CausalDiamondPatch.try_create(
        "D_alpha", (0, 1), bell_like, holds_on=("overlap_01",)
    )
    if isinstance(p_a_res, Err):
        return p_a_res
    p_b_res = CausalDiamondPatch.try_create(
        "D_beta", (1, 2), bell_like, holds_on=("overlap_01",)
    )
    if isinstance(p_b_res, Err):
        return p_b_res
    return PatchNetwork.try_from_patches([p_a_res.value, p_b_res.value])


def _make_specker_triangle_network() -> Result[PatchNetwork, DomainError]:
    half = Fraction(1, 2)
    anti = DensityMatrix.from_diagonal_probs([Fraction(0, 1), half, half, Fraction(0, 1)])
    p01 = CausalDiamondPatch.try_create("P01", (0, 1), anti, holds_on=("pair_01",))
    if isinstance(p01, Err):
        return p01
    p12 = CausalDiamondPatch.try_create("P12", (1, 2), anti, holds_on=("pair_12",))
    if isinstance(p12, Err):
        return p12
    p02 = CausalDiamondPatch.try_create("P02", (0, 2), anti, holds_on=("pair_02",))
    if isinstance(p02, Err):
        return p02
    return PatchNetwork.try_from_patches([p01.value, p12.value, p02.value])


def c12_descent_deficit_witness(
    include_complete_control: bool = True,
) -> Result[C12DescentDeficitWitness, DomainError]:
    """Construct exact C12 / C12b finite-family descent-deficit and Specker witness."""
    net_res = _make_two_patch_compatible_network()
    if isinstance(net_res, Err):
        return net_res
    net = net_res.value

    products = [
        [Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(1, 1), Fraction(0, 1)],
        [Fraction(1, 1), Fraction(1, 1), Fraction(0, 1)],
    ]
    connected = [
        [Fraction(2, 1), Fraction(1, 1), Fraction(0, 1)],
        [Fraction(2, 1), Fraction(1, 1), Fraction(1, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(2, 1)],
    ]
    inc_res = horizon_capacity_deficit(
        network=net,
        gram=_dot_gram(products + connected),
        product_count=3,
        observable_values={"v_zero": Fraction(0, 1), "v_resid": Fraction(1, 1)},
        projection_map={"v_zero": (0, 0, 0), "v_resid": (0, 0, 0)},
    )
    if isinstance(inc_res, Err):
        return inc_res

    c2_inc_res = horizon_capacity_deficit(
        network=net,
        gram=[[1, 0], [0, 1]],
        product_count=1,
        observable_values={"ket00": Fraction(0, 1), "ket11": Fraction(1, 1)},
        projection_map={"ket00": (0,), "ket11": (0,)},
    )
    if isinstance(c2_inc_res, Err):
        return c2_inc_res

    c2_comp_receipt: HorizonCapacityReceipt | None = None
    if include_complete_control:
        basis_4 = [
            [Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)],
            [Fraction(0, 1), Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)],
            [Fraction(0, 1), Fraction(0, 1), Fraction(1, 1), Fraction(0, 1)],
            [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(1, 1)],
        ]
        c2_comp_gram = gram_schur_from_vectors(basis_4, [basis_4[3]])
        if isinstance(c2_comp_gram, Err):
            return c2_comp_gram
        c2_comp_res = horizon_capacity_deficit(
            network=net,
            gram=_dot_gram(basis_4 + [basis_4[3]]),
            product_count=4,
            observable_values={"ket00": Fraction(0, 1), "ket11": Fraction(1, 1)},
            projection_map={"ket00": (1, 0, 0, 0), "ket11": (0, 0, 0, 1)},
        )
        if isinstance(c2_comp_res, Err):
            return c2_comp_res
        c2_comp_receipt = c2_comp_res.value

    specker_net_res = _make_specker_triangle_network()
    if isinstance(specker_net_res, Err):
        return specker_net_res
    specker_glue_res = compute_glue_lp_residual(specker_net_res.value)
    if isinstance(specker_glue_res, Err):
        return specker_glue_res

    return Ok(
        C12DescentDeficitWitness(
            incomplete_receipt=inc_res.value,
            c2_incomplete_receipt=c2_inc_res.value,
            c2_completed_receipt=c2_comp_receipt,
            specker_pairwise_compatible_receipt=specker_glue_res.value,
        )
    )


__all__ = [
    "C12DescentDeficitWitness",
    "CausalDiamondPatch",
    "GlueResidualReceipt",
    "HorizonCapacityReceipt",
    "OverlapTerms",
    "PatchNetwork",
    "c12_descent_deficit_witness",
    "check_observable_descent",
    "compute_glue_lp_residual",
    "compute_overlap_terms",
    "horizon_capacity_deficit",
]
