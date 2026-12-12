"""Domain port protocols and pure receipt DTOs for gr_l1.

Pure Python standard library only (zero Any, subprocess, json, numpy, scipy,
or matplotlib). AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
from typing import Protocol

from gr_l1.domain.result import DomainError, Result
from gr_l1.domain.solvers.exact_lp import ExactL1Result


class TraceSink(Protocol):
    """Output port for emitting structured DDC trace records."""

    def emit(self, record: Mapping[str, object]) -> None: ...


class ExactQuotientPort(Protocol):
    """Port for pluggable exact-rational L1 quotient solvers (Python or Rust)."""

    def solve_exact_l1_quotient(
        self,
        omega: Sequence[Fraction],
        d0: Sequence[Sequence[Fraction]],
    ) -> Result[ExactL1Result, DomainError]: ...


@dataclass(frozen=True, slots=True)
class OrthogonalPentatopeCheck:
    """Verified orthogonal 4-simplex rational receipt values."""

    signed_volume: Fraction
    volume_squared: Fraction
    euler_characteristic: int
    closure: bool
    nondegenerate: bool
    simple: bool

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, OrthogonalPentatopeCheck):
            return False
        return (
            self.signed_volume,
            self.volume_squared,
            self.euler_characteristic,
            self.closure,
            self.nondegenerate,
            self.simple,
        ) == (
            other.signed_volume,
            other.volume_squared,
            other.euler_characteristic,
            other.closure,
            other.nondegenerate,
            other.simple,
        )


@dataclass(frozen=True, slots=True)
class Regge4DReceipt:
    """Typed receipt parsed from Rust omega_general_relativity regge_4d output."""

    authority_effect: str
    scalar: str
    float_arithmetic: bool
    flat_einstein_hilbert: Fraction
    orthogonal_pentatope: OrthogonalPentatopeCheck
    closed_s4_euler_characteristic: int
    closed_s4_pentatopes: int
    closed_s4_vertices: int
    closed_s4_closure: bool
    closed_s4_nondegenerate: bool
    closed_s4_simple: bool
    refinement_children: int
    refinement_volume_conserved: bool
    refinement_defect_bound_holds: bool
    refinement_flat_proxy: Fraction
    holonomy_identity: bool
    manufactured_bound_accepts: bool
    manufactured_bound_rejects: bool
    classical_regge_action: str
    verification_scope: str = (
        "exact_schema_types_recorded_invariants_and_orthogonal_pentatope_parity"
    )
    source_mode: str = "fixture"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, Regge4DReceipt):
            return False
        return (
            self.authority_effect,
            self.scalar,
            self.float_arithmetic,
            self.flat_einstein_hilbert,
            self.orthogonal_pentatope,
            self.closed_s4_euler_characteristic,
            self.closed_s4_pentatopes,
            self.closed_s4_vertices,
            self.closed_s4_closure,
            self.closed_s4_nondegenerate,
            self.closed_s4_simple,
            self.refinement_children,
            self.refinement_volume_conserved,
            self.refinement_defect_bound_holds,
            self.refinement_flat_proxy,
            self.holonomy_identity,
            self.manufactured_bound_accepts,
            self.manufactured_bound_rejects,
            self.classical_regge_action,
            self.verification_scope,
            self.source_mode,
        ) == (
            other.authority_effect,
            other.scalar,
            other.float_arithmetic,
            other.flat_einstein_hilbert,
            other.orthogonal_pentatope,
            other.closed_s4_euler_characteristic,
            other.closed_s4_pentatopes,
            other.closed_s4_vertices,
            other.closed_s4_closure,
            other.closed_s4_nondegenerate,
            other.closed_s4_simple,
            other.refinement_children,
            other.refinement_volume_conserved,
            other.refinement_defect_bound_holds,
            other.refinement_flat_proxy,
            other.holonomy_identity,
            other.manufactured_bound_accepts,
            other.manufactured_bound_rejects,
            other.classical_regge_action,
            other.verification_scope,
            other.source_mode,
        )


@dataclass(frozen=True, slots=True)
class RaveraDfmPillar9Receipt:
    """Typed receipt for tfqm_ravera_dfm Pillar 9 Cartan-Regge tetrad dressing.

    Keeps TFQ-1137 explicitly OPEN under scoped terms. AuthorityEffect: None.
    """

    all_nine_pillars_pass: bool
    boost_preserves_minkowski_metric: bool
    boost_velocity_addition_group_law_holds: bool
    induced_spacetime_metric_lorentz_invariant: bool
    dressed_levi_civita_connection_lorentz_invariant: bool
    dressed_connection_metric_compatible: bool
    artificial_hinge_holonomy_is_identity: bool
    substantial_hinge_boost_plane_trace: Fraction
    substantial_hinge_holonomy_trace: Fraction
    substantial_hinge_dressed_trace_matches_spin_trace: bool
    discrete_bianchi_identity_holds_around_3cell: bool
    tfq_1137_status: str = "OPEN"
    tfq_1137_open: bool = True
    source_mode: str = "fixture"
    scope: str = "pillar9_2x2_boost_plane_and_fixed_4d_tetrad_witness"
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, RaveraDfmPillar9Receipt):
            return False
        return (
            self.all_nine_pillars_pass,
            self.boost_preserves_minkowski_metric,
            self.boost_velocity_addition_group_law_holds,
            self.induced_spacetime_metric_lorentz_invariant,
            self.dressed_levi_civita_connection_lorentz_invariant,
            self.dressed_connection_metric_compatible,
            self.artificial_hinge_holonomy_is_identity,
            self.substantial_hinge_boost_plane_trace,
            self.substantial_hinge_holonomy_trace,
            self.substantial_hinge_dressed_trace_matches_spin_trace,
            self.discrete_bianchi_identity_holds_around_3cell,
            self.tfq_1137_status,
            self.tfq_1137_open,
            self.source_mode,
            self.scope,
            self.authority_effect,
        ) == (
            other.all_nine_pillars_pass,
            other.boost_preserves_minkowski_metric,
            other.boost_velocity_addition_group_law_holds,
            other.induced_spacetime_metric_lorentz_invariant,
            other.dressed_levi_civita_connection_lorentz_invariant,
            other.dressed_connection_metric_compatible,
            other.artificial_hinge_holonomy_is_identity,
            other.substantial_hinge_boost_plane_trace,
            other.substantial_hinge_holonomy_trace,
            other.substantial_hinge_dressed_trace_matches_spin_trace,
            other.discrete_bianchi_identity_holds_around_3cell,
            other.tfq_1137_status,
            other.tfq_1137_open,
            other.source_mode,
            other.scope,
            other.authority_effect,
        )


@dataclass(frozen=True, slots=True)
class LorentzBoostParityReceipt:
    """Typed rational receipt for Class III(b) boost Gram excess and Thomas-Wigner checks."""

    rapidity_ratio: Fraction
    boost_trace: Fraction
    finite_order: int | None
    power_count: int
    checked_betas: tuple[Fraction, ...]
    gram_excess_values: tuple[Fraction, ...]
    thomas_wigner_cosine: Fraction
    thomas_wigner_sine: Fraction
    killing_boost_sq_trace: Fraction
    killing_rot_sq_trace: Fraction
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, LorentzBoostParityReceipt):
            return False
        return (
            self.rapidity_ratio,
            self.boost_trace,
            self.finite_order,
            self.power_count,
            self.checked_betas,
            self.gram_excess_values,
            self.thomas_wigner_cosine,
            self.thomas_wigner_sine,
            self.killing_boost_sq_trace,
            self.killing_rot_sq_trace,
            self.authority_effect,
        ) == (
            other.rapidity_ratio,
            other.boost_trace,
            other.finite_order,
            other.power_count,
            other.checked_betas,
            other.gram_excess_values,
            other.thomas_wigner_cosine,
            other.thomas_wigner_sine,
            other.killing_boost_sq_trace,
            other.killing_rot_sq_trace,
            other.authority_effect,
        )


@dataclass(frozen=True, slots=True)
class SpinStructureReceipt:
    """Typed receipt for finite 2-complex F_2 cellular Stiefel-Whitney w_2 spin lifts."""

    vertex_count: int
    edge_count: int
    face_count: int
    obstruction_bits: tuple[bool, ...]
    flat_lift_count: int
    gauge_class_count: int
    has_spin_structure: bool
    scope: str = "finite_2complex_f2_w2_lift"
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, SpinStructureReceipt):
            return False
        return (
            self.vertex_count,
            self.edge_count,
            self.face_count,
            self.obstruction_bits,
            self.flat_lift_count,
            self.gauge_class_count,
            self.has_spin_structure,
            self.scope,
            self.authority_effect,
        ) == (
            other.vertex_count,
            other.edge_count,
            other.face_count,
            other.obstruction_bits,
            other.flat_lift_count,
            other.gauge_class_count,
            other.has_spin_structure,
            other.scope,
            other.authority_effect,
        )


@dataclass(frozen=True, slots=True)
class ReggeDeficitHolonomyReceipt:
    """Typed receipt for declared Q/Z hinge turns and ordered SO(4, Q) boundary word."""

    hinge_count: int
    dihedral_turns: tuple[Fraction, ...]
    deficit_turn: Fraction
    d2_d1_nilpotent: bool
    boundary_turn_trivial: bool
    so4_word_is_identity: bool
    scope: str = "declared_rational_hinge_turns_q_mod_z"
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, ReggeDeficitHolonomyReceipt):
            return False
        return (
            self.hinge_count,
            self.dihedral_turns,
            self.deficit_turn,
            self.d2_d1_nilpotent,
            self.boundary_turn_trivial,
            self.so4_word_is_identity,
            self.scope,
            self.authority_effect,
        ) == (
            other.hinge_count,
            other.dihedral_turns,
            other.deficit_turn,
            other.d2_d1_nilpotent,
            other.boundary_turn_trivial,
            other.so4_word_is_identity,
            other.scope,
            other.authority_effect,
        )


@dataclass(frozen=True, slots=True)
class SimplicialDynamicsReceipt:
    """Typed receipt for finite_cli --qm122 simplicial_grav and Bianchi/Cayley checks."""

    source_commit: str
    claim_count: int
    global_force_zero: bool
    global_torque_zero: bool
    four_dimensional_conservation: bool
    angular_momentum_conservation: bool
    regge_boundary_nilpotency: bool
    four_dimensional_tetrad: bool
    connections_isometric: bool
    boundary_area_preserved: bool
    master_nonnegative: bool
    scalar_anomaly_definition: bool
    evolution_isometric: bool
    source_mode: str = "prebuilt_bin"
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, SimplicialDynamicsReceipt):
            return False
        return (
            self.source_commit,
            self.claim_count,
            self.global_force_zero,
            self.global_torque_zero,
            self.four_dimensional_conservation,
            self.angular_momentum_conservation,
            self.regge_boundary_nilpotency,
            self.four_dimensional_tetrad,
            self.connections_isometric,
            self.boundary_area_preserved,
            self.master_nonnegative,
            self.scalar_anomaly_definition,
            self.evolution_isometric,
            self.source_mode,
            self.authority_effect,
        ) == (
            other.source_commit,
            other.claim_count,
            other.global_force_zero,
            other.global_torque_zero,
            other.four_dimensional_conservation,
            other.angular_momentum_conservation,
            other.regge_boundary_nilpotency,
            other.four_dimensional_tetrad,
            other.connections_isometric,
            other.boundary_area_preserved,
            other.master_nonnegative,
            other.scalar_anomaly_definition,
            other.evolution_isometric,
            other.source_mode,
            other.authority_effect,
        )


@dataclass(frozen=True, slots=True)
class RustCommandReceipt:
    """Typed execution receipt for offline cargo test/run invocations."""

    package: str
    command: tuple[str, ...]
    exit_code: int
    passed_count: int
    failed_count: int
    binary_path: str | None = None
    stdout_excerpt: str = ""
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, RustCommandReceipt):
            return False
        return (
            self.package,
            self.command,
            self.exit_code,
            self.passed_count,
            self.failed_count,
            self.binary_path,
            self.stdout_excerpt,
            self.authority_effect,
        ) == (
            other.package,
            other.command,
            other.exit_code,
            other.passed_count,
            other.failed_count,
            other.binary_path,
            other.stdout_excerpt,
            other.authority_effect,
        )


CargoTestReceipt = RustCommandReceipt


class Regge4DExecutionPort(Protocol):
    """Port for executing or loading Rust omega_general_relativity::regge_4d receipts."""

    def execute_regge_4d(
        self,
        *,
        prefer_prebuilt: bool = False,
        allow_cargo_run: bool = True,
    ) -> Result[Regge4DReceipt, DomainError]: ...


class RaveraDfmExecutionPort(Protocol):
    """Port for executing or loading Rust tfqm_ravera_dfm Pillar 9 receipts."""

    def execute_ravera_dfm(
        self,
        *,
        prefer_prebuilt: bool = False,
        allow_cargo_run: bool = True,
    ) -> Result[RaveraDfmPillar9Receipt, DomainError]: ...


class RustSuiteExecutionPort(Protocol):
    """Port for running scoped offline Cargo test suites and prebuilt finite_cli."""

    def run_omega_gr_tests(self) -> Result[RustCommandReceipt, DomainError]: ...

    def run_ravera_dfm_lib_tests(self) -> Result[RustCommandReceipt, DomainError]: ...

    def run_finite_cli_qm122(
        self,
        *,
        prefer_prebuilt: bool = False,
        allow_cargo_build: bool = False,
    ) -> Result[SimplicialDynamicsReceipt, DomainError]: ...


class PhysicsCratesBridgePort(
    Regge4DExecutionPort,
    RaveraDfmExecutionPort,
    RustSuiteExecutionPort,
    Protocol,
):
    """Composite port for live Rust physics crate replay and verification."""


__all__ = [
    "CargoTestReceipt",
    "ExactQuotientPort",
    "LorentzBoostParityReceipt",
    "OrthogonalPentatopeCheck",
    "PhysicsCratesBridgePort",
    "RaveraDfmExecutionPort",
    "RaveraDfmPillar9Receipt",
    "Regge4DExecutionPort",
    "Regge4DReceipt",
    "ReggeDeficitHolonomyReceipt",
    "RustCommandReceipt",
    "RustSuiteExecutionPort",
    "SimplicialDynamicsReceipt",
    "SpinStructureReceipt",
    "TraceSink",
]
