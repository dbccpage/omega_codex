"""The swarm specialisation contract: Python structure, Rust authority, parity.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import replace
from typing import ClassVar

import pytest

from omega_engine_woland.domain.estate_ports import ROUTING_TERMINAL_BY_BOUT_STATUS
from omega_engine_woland.domain.models import BOUT_STATUSES
from omega_engine_woland.domain.specialization import (
    ROUTING_TERMINALS,
    WOLAND_BASE_SPECIALIZATION_V1,
    BudgetDefaultsV1,
    PortName,
    SpecializationError,
    SwarmSpecializationV1,
    specialize,
)
from omega_engine_woland.infrastructure.specialization_check import (
    check_specialization,
    native_base,
)
from omega_engine_woland.runtime import build_woland_swarm
from omega_engine_woland.use_cases.base_swarm.specializations import (
    SPECIALIZED_SWARMS,
    WORKLOAD_PROFILES_V01,
)
from omega_engine_woland.use_cases.base_swarm.woland_swarm import OmegaEngineWolandSwarm

BASE = WOLAND_BASE_SPECIALIZATION_V1


@pytest.mark.parametrize("profile", sorted(WORKLOAD_PROFILES_V01))
def test_workload_profiles_keep_old_port_ceilings(profile: str) -> None:
    spec = WORKLOAD_PROFILES_V01[profile]
    assert spec.licensed_ports <= BASE.licensed_ports
    assert spec.budget.within(BASE.budget)
    assert check_specialization(spec).is_ok


def test_base_factory_refuses_profile_budget_widening_before_spine() -> None:
    widened = replace(WORKLOAD_PROFILES_V01["researcher"],
                      budget=replace(BASE.budget, max_cost_microusd=BASE.budget.max_cost_microusd + 1))
    with pytest.raises(SpecializationError) as raised:
        build_woland_swarm(OmegaEngineWolandSwarm, specialization=widened, spine=object())
    assert raised.value.code == "BUDGET_WIDENING"


def test_researcher_profile_runs_on_one_woland_base(tmp_path) -> None:
    spec = WORKLOAD_PROFILES_V01["researcher"]
    woland = build_woland_swarm(
        OmegaEngineWolandSwarm, specialization=spec, repo_root=tmp_path
    )
    assert type(woland) is OmegaEngineWolandSwarm
    assert woland.SPECIALIZATION == spec
    assert woland.get_composition().required_skills == spec.required_skills
    assert PortName.CODA_EVALUATION not in spec.licensed_ports
    assert PortName.LGGR_GLUING not in spec.licensed_ports


def test_base_factory_refuses_undeclared_workload_profile() -> None:
    unlisted = specialize(BASE, specialization_id="woland.unlisted")
    with pytest.raises(SpecializationError) as raised:
        build_woland_swarm(OmegaEngineWolandSwarm, specialization=unlisted, spine=object())
    assert raised.value.code == "WORKLOAD_PROFILE_UNDECLARED"


def _normal(wire: dict) -> dict:
    """Wire form with set-valued fields as sets (Rust and Python order them differently)."""
    return {
        **wire,
        "licensed_ports": set(wire["licensed_ports"]),
        "routing_terminals": set(wire["routing_terminals"]),
    }


@pytest.mark.parametrize("swarm", SPECIALIZED_SWARMS, ids=lambda cls: cls.__name__)
def test_every_declared_swarm_narrows_the_base(swarm: type[OmegaEngineWolandSwarm]) -> None:
    spec = swarm.SPECIALIZATION
    assert spec.ancestry[0] == "omega.woland.swarm.v1"
    assert spec.ancestry[-1] == spec.specialization_id
    assert "/woland" in spec.required_skills
    assert spec.licensed_ports <= BASE.licensed_ports
    assert spec.routing_terminals <= BASE.routing_terminals
    assert spec.budget.within(BASE.budget)
    terminal_gate = {stage.stage_id: stage for stage in spec.stage_plan}["terminal_gate"]
    assert PortName.NATIVE_BOUT in terminal_gate.ports
    assert check_specialization(spec).is_ok


def test_specialize_refuses_every_kind_of_widening() -> None:
    narrow = specialize(
        BASE,
        specialization_id="woland.narrow",
        licensed_ports=frozenset({PortName.NATIVE_BOUT}),
        routing_terminals=frozenset({"Refused"}),
        budget=BudgetDefaultsV1(max_rounds=1, compute_budget=1, max_cost_microusd=0),
    )
    with pytest.raises(SpecializationError) as ports:
        specialize(narrow, specialization_id="woland.wide", licensed_ports=BASE.licensed_ports)
    assert ports.value.code == "PORT_WIDENING"
    with pytest.raises(SpecializationError) as terminals:
        specialize(narrow, specialization_id="woland.wide", routing_terminals=ROUTING_TERMINALS)
    assert terminals.value.code == "TERMINAL_WIDENING"
    with pytest.raises(SpecializationError) as budget:
        specialize(narrow, specialization_id="woland.wide", budget=BASE.budget)
    assert budget.value.code == "BUDGET_WIDENING"


def test_narrowing_strips_ports_per_stage_and_keeps_act_order() -> None:
    child = specialize(
        BASE,
        specialization_id="woland.no_math",
        licensed_ports=BASE.licensed_ports - {PortName.CODA_EVALUATION, PortName.LGGR_GLUING},
    )
    stages = {stage.stage_id: stage.ports for stage in child.stage_plan}
    assert "gluing_audit" not in stages
    assert stages["carrier_measurement"] == (PortName.SGT_EMISSION,)
    assert child.ancestry == ("omega.woland.swarm.v1", "woland.no_math")


def test_the_rust_base_and_status_map_equal_the_python_ones() -> None:
    native = native_base().unwrap()
    assert _normal(native["base"]) == _normal(BASE.to_wire())
    assert native["terminal_by_bout_status"] == ROUTING_TERMINAL_BY_BOUT_STATUS
    assert set(ROUTING_TERMINAL_BY_BOUT_STATUS) == set(BOUT_STATUSES)


def test_rust_refuses_a_widening_the_python_value_object_accepts() -> None:
    # Built directly, not through ``specialize``: the structure is valid, the budget is not.
    paid = SwarmSpecializationV1(
        specialization_id="woland.paid",
        ancestry=("omega.woland.swarm.v1", "woland.paid"),
        required_skills=("/woland",),
        licensed_ports=BASE.licensed_ports,
        stage_plan=BASE.stage_plan,
        routing_terminals=BASE.routing_terminals,
        budget=replace(BASE.budget, max_cost_microusd=BASE.budget.max_cost_microusd + 1),
    )
    refused = check_specialization(paid)
    assert refused.is_err and refused.unwrap_err().code == "BUDGET_WIDENING"

    class PaidSwarm(OmegaEngineWolandSwarm):
        SPECIALIZATION: ClassVar[SwarmSpecializationV1] = paid

    with pytest.raises(SpecializationError) as raised:
        build_woland_swarm(PaidSwarm, spine=object())  # refused before the spine is used
    assert raised.value.code == "BUDGET_WIDENING"


def test_python_structure_rejects_a_foreign_ancestor() -> None:
    with pytest.raises(SpecializationError) as raised:
        replace(BASE, ancestry=("omega.other.swarm.v1",))
    assert raised.value.code == "WOLAND_INHERITANCE_REQUIRED"
