"""Golden parity for the Rust allosteric gate and detector idle counters.

The Python copies of `AllostericConsensusGate`, `minimal_quorum` and
`ClonalSelectionEngine` were deleted once the native adapters matched them on
28,803 allostery cases and 3,240 lifecycle cases, refusals included. The
digests below were computed from the retired Python copies over a fixed grid
(`origin/main` at 74b837c4f); the native adapters must keep reproducing them.
AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import itertools
import json
from fractions import Fraction as F

import pytest

from omega_engine_epistemic_immune_system.domain import allostery, clonal_selection
from omega_engine_epistemic_immune_system.domain.value_objects import (
    AllosteryRefusal,
    DetectorRule,
    HillParameters,
)
from omega_engine_epistemic_immune_system.infrastructure.native_domain import (
    NativeAllostericConsensusGate,
    NativeClonalSelectionEngine,
)

ALLOSTERY_GOLDEN = "c6020079da800f6168ee73d4f1b2f688daae009dbe6c97f8077861f41b731fee"
CLONAL_GOLDEN = "5f65bd080c592e319070396afe02b636bd8102d8c281809774c62eb56f918ef9"

PARAMETERS = [
    HillParameters(hill_coefficient=n, half_maximal_constant=k)
    for n in (1, 2, 4)
    for k in (F(1), F(2), F(5, 3))
]
THRESHOLDS = [F(1, 2), F(1, 1000), F(9, 10), F(0), 0.5]
CAPS = [F(1), F(1, 2), None, F(0), 1.0]
SIGNALS = [
    {},
    {"a": F(1)},
    {"a": F(1), "b": F(1)},
    {"a": F(1, 2), "B": F(3, 4), "c": 0},
    {"a": F(1), "A": F(1)},
    {"z": -1, "a": 9},
    {"a": 1.5},
    {"": F(1)},
    {"b": 1, 7: 1},
    {"it's": F(5)},
    {"a": F(1, 2**257)},
]


def _outcome(call):
    try:
        return ["ok", *call()]
    except Exception as exc:  # the refusal is part of the golden
        return ["err", type(exc).__name__, getattr(exc, "code", None), str(exc)]


def _allostery_rows(gate_class):
    rows = []
    for parameters, threshold, cap, signals in itertools.product(PARAMETERS, THRESHOLDS, CAPS, SIGNALS):
        def call(parameters=parameters, threshold=threshold, cap=cap, signals=signals):
            gate = gate_class(parameters, threshold, cap)
            decision = gate.evaluate_quorum(signals)
            return [
                gate.quorum_size,
                decision.is_activated,
                str(decision.hill_value),
                str(decision.aggregate_signal),
                str(decision.threshold),
                decision.rationale,
                decision.positive_sensors,
                decision.quorum_size,
                None if decision.per_sensor_cap is None else str(decision.per_sensor_cap),
            ]

        rows.append(_outcome(call))
    return rows


def _rule_view(rule):
    return [rule.rule_id, rule.match_pattern, rule.generation, str(rule.affinity_score),
            rule.half_life_runs, rule.runs_idle, rule.is_active, rule.matcher_id]


def _clonal_rows(engine):
    rules = [
        DetectorRule(f"R{index}", "ep", "x+", generation=generation, affinity_score=affinity,
                     half_life_runs=limit, runs_idle=idle, is_active=active)
        for index, (generation, affinity, limit, idle, active) in enumerate(
            itertools.product((1, 7), (F(0), F(7, 3)), (1, 10), (0, 9), (True, False))
        )
    ]
    rows = []
    for rule in rules:
        calls = [
            lambda rule=rule: _rule_view(engine.apply_decay(rule)),
            lambda rule=rule: _rule_view(engine.mutate_rule(rule, "y+", "CHILD")),
            lambda rule=rule: _rule_view(engine.mutate_rule(rule, "", "CHILD")),
            lambda rule=rule: _rule_view(engine.stimulate(rule)),
        ] + [
            (lambda rule=rule, boost=boost: _rule_view(engine.stimulate(rule, boost)))
            for boost in (F(1, 2), 3, F(-1), 1.5, True, "1")
        ]
        rows.extend(_outcome(call) for call in calls)
    return rows


def _digest(rows) -> str:
    return hashlib.sha256(json.dumps(rows, sort_keys=True).encode()).hexdigest()


def test_native_allosteric_gate_reproduces_the_retired_python_gate() -> None:
    assert _digest(_allostery_rows(NativeAllostericConsensusGate)) == ALLOSTERY_GOLDEN


def test_native_lifecycle_reproduces_the_retired_python_counters() -> None:
    assert _digest(_clonal_rows(NativeClonalSelectionEngine)) == CLONAL_GOLDEN


def test_refusals_keep_the_callers_sensor_order_and_name_the_sensor() -> None:
    gate = NativeAllostericConsensusGate()
    with pytest.raises(AllosteryRefusal, match="sensor 'z' is negative"):
        gate.evaluate_quorum({"z": -1, "a": 9})
    with pytest.raises(AllosteryRefusal, match="sensor 'A' appears more than once"):
        gate.evaluate_quorum({"a": 1, "A": 1})
    with pytest.raises(AllosteryRefusal, match="sensor id 7 is not a non-empty str"):
        gate.evaluate_quorum({"b": 1, 7: 1})
    with pytest.raises(AllosteryRefusal, match="must be int or Fraction, got float"):
        gate.evaluate_quorum({"a": 0.5})
    with pytest.raises(AllosteryRefusal, match="SIGNALS_NOT_KEYED"):
        gate.evaluate_quorum(["a"])  # type: ignore[arg-type]


def test_no_python_consensus_or_counter_computation_remains() -> None:
    assert not hasattr(allostery, "AllostericConsensusGate")
    assert not hasattr(allostery, "minimal_quorum")
    assert not hasattr(clonal_selection, "ClonalSelectionEngine")
