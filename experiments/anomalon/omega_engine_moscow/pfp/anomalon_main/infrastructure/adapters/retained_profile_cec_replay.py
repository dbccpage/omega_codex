"""Replay predicates for the retained-profile CEC bridge.

validate_same_level_repair and _oracle_validate_same_level_repair stay
separate so admission replay can disagree with the producer.
"""

from __future__ import annotations

from itertools import combinations

from .retained_profile_cec_types import (
    BridgeProblemV1,
    CECChildPacketV1,
    ConservativeExtensionProposalV1,
    DemandOrbitV1,
    ObserverPresentationV1,
    PrimitiveCarrierV1,
    ProfileRowV1,
    RetainedDiffV1,
    RetractionRowV1,
    SameLevelRepairCandidateV1,
    SearchExhaustionV1,
    SignatureMapRowV1,
    StateMapRowV1,
    StateRenamingV1,
    TransitionRowV1,
    _authority_is_none,
    _closed_dataclass,
    _map_pair,
    demand_orbits,
)


def orbit_transition_congruent(
    source: BridgeProblemV1,
    target: BridgeProblemV1,
    renaming: StateRenamingV1,
) -> bool:
    """Verify exact transport of orbit-valued demands under a renaming."""

    if (
        not _problem_replays(source)
        or not _problem_replays(target)
        or not _renaming_replays(renaming)
        or renaming.source_problem_id != source.problem_id
        or renaming.target_problem_id != target.problem_id
        or renaming.source_states != source.primitive.states
        or renaming.target_states != target.primitive.states
        or tuple(sorted(renaming.image)) != tuple(sorted(target.primitive.states))
        or source.observer.closure_policy is not target.observer.closure_policy
    ):
        return False
    mapping = renaming.mapping()
    source_profiles = {row.state: row.features for row in source.observer.profiles}
    target_profiles = {row.state: row.features for row in target.observer.profiles}
    mapped_retained = {
        _map_pair(item.pair, mapping) for item in source.primitive.retained_differences
    }
    if mapped_retained != {item.pair for item in target.primitive.retained_differences}:
        return False
    if {_map_pair(pair, mapping) for pair in source.observer.protected_pairs} != set(
        target.observer.protected_pairs
    ):
        return False
    if any(
        source_profiles[state] != target_profiles[mapping[state]]
        for state in source.primitive.states
    ):
        return False
    if source.observer.signature != target.observer.signature:
        return False
    if any(
        mapping[source.observer.transition(operation, state)]
        != target.observer.transition(operation, mapping[state])
        for operation in source.observer.signature
        for state in source.primitive.states
    ):
        return False
    mapped_orbits = {
        frozenset(_map_pair(pair, mapping) for pair in orbit.members)
        for orbit in demand_orbits(source)
    }
    target_orbits = {frozenset(orbit.members) for orbit in demand_orbits(target)}
    return mapped_orbits == target_orbits

def _reconstructs_exactly(
    value: object,
    expected_type: type[object],
    *args: object,
    _closed: object = _closed_dataclass,
) -> bool:
    if type(value) is not expected_type or not _closed(value, expected_type):  # type: ignore[operator]
        return False
    try:
        rebuilt = expected_type(*args)
    except Exception:
        return False
    return rebuilt == value


def _primitive_replays(
    value: object,
    _primitive_type: type[PrimitiveCarrierV1] = PrimitiveCarrierV1,
    _retained_type: type[RetainedDiffV1] = RetainedDiffV1,
    _reconstruct: object = _reconstructs_exactly,
) -> bool:
    if type(value) is not _primitive_type:
        return False
    retained = value.retained_differences
    if type(retained) is not tuple or any(
        not _reconstruct(
            item,
            _retained_type,
            item.left,
            item.right,
            item.witness_id,
        )  # type: ignore[operator]
        for item in retained
    ):
        return False
    return _reconstruct(
        value,
        _primitive_type,
        value.carrier_id,
        value.states,
        retained,
        value.authority_effect,
    )  # type: ignore[operator]


def _observer_replays(
    value: object,
    _observer_type: type[ObserverPresentationV1] = ObserverPresentationV1,
    _profile_type: type[ProfileRowV1] = ProfileRowV1,
    _transition_type: type[TransitionRowV1] = TransitionRowV1,
    _reconstruct: object = _reconstructs_exactly,
) -> bool:
    if type(value) is not _observer_type:
        return False
    profiles = value.profiles
    transitions = value.transitions
    if type(profiles) is not tuple or any(
        not _reconstruct(row, _profile_type, row.state, row.features)  # type: ignore[operator]
        for row in profiles
    ):
        return False
    if type(transitions) is not tuple or any(
        not _reconstruct(  # type: ignore[operator]
            row, _transition_type, row.operation, row.state, row.result
        )
        for row in transitions
    ):
        return False
    return _reconstruct(
        value,
        _observer_type,
        value.primitive_id,
        value.signature_id,
        value.signature,
        profiles,
        transitions,
        value.protected_pairs,
        value.closure_policy,
        value.authority_effect,
    )  # type: ignore[operator]


def _problem_replays(
    value: object,
    _problem_type: type[BridgeProblemV1] = BridgeProblemV1,
    _primitive_replay: object = _primitive_replays,
    _observer_replay: object = _observer_replays,
    _reconstruct: object = _reconstructs_exactly,
) -> bool:
    if type(value) is not _problem_type:
        return False
    if not _primitive_replay(value.primitive) or not _observer_replay(value.observer):  # type: ignore[operator]
        return False
    return _reconstruct(  # type: ignore[operator]
        value, _problem_type, value.primitive, value.observer
    )


def _orbit_replays(
    value: object,
    _orbit_type: type[DemandOrbitV1] = DemandOrbitV1,
    _reconstruct: object = _reconstructs_exactly,
) -> bool:
    if type(value) is not _orbit_type:
        return False
    return _reconstruct(
        value,
        _orbit_type,
        value.problem_id,
        value.members,
        value.transports,
    )  # type: ignore[operator]


def _renaming_replays(
    value: object,
    _renaming_type: type[StateRenamingV1] = StateRenamingV1,
    _reconstruct: object = _reconstructs_exactly,
) -> bool:
    if type(value) is not _renaming_type:
        return False
    return _reconstruct(
        value,
        _renaming_type,
        value.source_problem_id,
        value.target_problem_id,
        value.source_states,
        value.target_states,
        value.image,
    )  # type: ignore[operator]


def _proposal_replays(
    value: object,
    _proposal_type: type[
        ConservativeExtensionProposalV1
    ] = ConservativeExtensionProposalV1,
    _primitive_replay: object = _primitive_replays,
    _observer_replay: object = _observer_replays,
    _state_row_type: type[StateMapRowV1] = StateMapRowV1,
    _retraction_row_type: type[RetractionRowV1] = RetractionRowV1,
    _signature_row_type: type[SignatureMapRowV1] = SignatureMapRowV1,
    _reconstruct: object = _reconstructs_exactly,
) -> bool:
    if type(value) is not _proposal_type:
        return False
    if not _primitive_replay(value.child_primitive) or not _observer_replay(  # type: ignore[operator]
        value.child_observer
    ):
        return False
    row_specs = (
        (value.state_embedding, _state_row_type, lambda row: (row.old, row.new)),
        (value.state_retraction, _retraction_row_type, lambda row: (row.new, row.old)),
        (
            value.signature_embedding,
            _signature_row_type,
            lambda row: (row.old, row.new),
        ),
        (
            value.signature_retraction,
            _retraction_row_type,
            lambda row: (row.new, row.old),
        ),
    )
    for rows, row_type, arguments in row_specs:
        if type(rows) is not tuple or any(
            not _reconstruct(row, row_type, *arguments(row))  # type: ignore[operator]
            for row in rows
        ):
            return False
    return _reconstruct(
        value,
        _proposal_type,
        value.parent_problem_id,
        value.child_primitive,
        value.child_observer,
        value.state_embedding,
        value.state_retraction,
        value.signature_embedding,
        value.signature_retraction,
        value.resolved_orbit_ids,
        value.producer_id,
        value.authority_effect,
    )  # type: ignore[operator]


def _packet_replays(
    value: object,
    _packet_type: type[CECChildPacketV1] = CECChildPacketV1,
    _problem_replay: object = _problem_replays,
    _proposal_replay: object = _proposal_replays,
    _orbit_replay: object = _orbit_replays,
    _reconstruct: object = _reconstructs_exactly,
) -> bool:
    if type(value) is not _packet_type:
        return False
    if (
        not _problem_replay(value.parent)  # type: ignore[operator]
        or not _proposal_replay(value.proposal)  # type: ignore[operator]
        or type(value.demand_orbits) is not tuple
        or any(not _orbit_replay(orbit) for orbit in value.demand_orbits)  # type: ignore[operator]
    ):
        return False
    return _reconstruct(
        value,
        _packet_type,
        value.parent,
        value.demand_orbits,
        value.proposal,
        value.parent_event_id,
        value.schema_version,
        value.authority_effect,
    )  # type: ignore[operator]


def _same_level_candidate_replays(
    value: object,
    _candidate_type: type[SameLevelRepairCandidateV1] = SameLevelRepairCandidateV1,
    _profile_type: type[ProfileRowV1] = ProfileRowV1,
    _reconstruct: object = _reconstructs_exactly,
) -> bool:
    if type(value) is not _candidate_type or type(value.profiles) is not tuple:
        return False
    if any(
        type(row) is not _profile_type
        or not _reconstruct(row, _profile_type, row.state, row.features)  # type: ignore[operator]
        for row in value.profiles
    ):
        return False
    return _reconstruct(  # type: ignore[operator]
        value,
        _candidate_type,
        value.problem_id,
        value.carrier_id,
        value.signature_id,
        value.profiles,
        value.resolved_orbit_ids,
        value.producer_id,
        value.authority_effect,
    )


def _exhaustion_replays(
    value: object,
    _exhaustion_type: type[SearchExhaustionV1] = SearchExhaustionV1,
    _reconstruct: object = _reconstructs_exactly,
) -> bool:
    if type(value) is not _exhaustion_type:
        return False
    return _reconstruct(  # type: ignore[operator]
        value,
        _exhaustion_type,
        value.same_level_declared_complete,
        value.cec_declared_complete,
        value.same_level_candidate_ids,
        value.cec_packet_ids,
        value.authority_effect,
    )


def _profiles_by_state(rows: tuple[ProfileRowV1, ...]) -> dict[str, tuple[str, ...]]:
    return {row.state: row.features for row in rows}


def validate_same_level_repair(
    problem: BridgeProblemV1,
    candidate: SameLevelRepairCandidateV1,
    orbits: tuple[DemandOrbitV1, ...],
) -> bool:
    if (
        not _problem_replays(problem)
        or not _same_level_candidate_replays(candidate)
        or type(orbits) is not tuple
        or any(not _orbit_replays(orbit) for orbit in orbits)
    ):
        return False
    if (
        candidate.problem_id != problem.problem_id
        or candidate.carrier_id != problem.primitive.carrier_id
        or candidate.signature_id != problem.observer.signature_id
        or not _authority_is_none(candidate.authority_effect)
        or type(candidate.profiles) is not tuple
        or tuple(row.state for row in candidate.profiles)
        != tuple(sorted(problem.primitive.states))
    ):
        return False
    if any(type(row) is not ProfileRowV1 for row in candidate.profiles):
        return False
    if any(
        feature not in problem.observer.signature
        for row in candidate.profiles
        for feature in row.features
    ):
        return False
    before = _profiles_by_state(problem.observer.profiles)
    after = _profiles_by_state(candidate.profiles)
    # Every old visible distinction remains visible.
    for left, right in combinations(problem.primitive.states, 2):
        if before[left] != before[right] and after[left] == after[right]:
            return False
    expected_orbits = {orbit.orbit_id for orbit in orbits}
    if set(candidate.resolved_orbit_ids) != expected_orbits:
        return False
    for orbit in orbits:
        if any(after[left] == after[right] for left, right in orbit.members):
            return False
    return True


def _oracle_validate_same_level_repair(
    problem: BridgeProblemV1,
    candidate: SameLevelRepairCandidateV1,
    orbits: tuple[DemandOrbitV1, ...],
    _problem_replay: object = _problem_replays,
    _candidate_replay: object = _same_level_candidate_replays,
    _orbit_replay: object = _orbit_replays,
    _profile_map: object = _profiles_by_state,
) -> bool:
    """Admission-local same-level replay independent of the public validator."""

    if (
        not _problem_replay(problem)  # type: ignore[operator]
        or not _candidate_replay(candidate)  # type: ignore[operator]
        or type(orbits) is not tuple
        or any(not _orbit_replay(orbit) for orbit in orbits)  # type: ignore[operator]
        or candidate.problem_id != problem.problem_id
        or candidate.carrier_id != problem.primitive.carrier_id
        or candidate.signature_id != problem.observer.signature_id
        or type(problem.primitive.authority_effect) is not str
        or problem.primitive.authority_effect != "None"
        or type(problem.observer.authority_effect) is not str
        or problem.observer.authority_effect != "None"
        or type(candidate.authority_effect) is not str
        or candidate.authority_effect != "None"
        or tuple(row.state for row in candidate.profiles)
        != tuple(sorted(problem.primitive.states))
        or any(
            feature not in problem.observer.signature
            for row in candidate.profiles
            for feature in row.features
        )
    ):
        return False
    before = _profile_map(problem.observer.profiles)  # type: ignore[operator]
    after = _profile_map(candidate.profiles)  # type: ignore[operator]
    if any(
        before[left] != before[right] and after[left] == after[right]
        for left, right in combinations(problem.primitive.states, 2)
    ):
        return False
    expected = {orbit.orbit_id for orbit in orbits}
    return (
        type(candidate.resolved_orbit_ids) is tuple
        and set(candidate.resolved_orbit_ids) == expected
        and len(candidate.resolved_orbit_ids) == len(expected)
        and all(
            after[left] != after[right]
            for orbit in orbits
            for left, right in orbit.members
        )
    )
