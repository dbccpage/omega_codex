"""A1 -- the 7 packet-fidelity clauses (spine §1.4).

Each clause must fail CLOSED on a violating packet (returning the first failing
clause) and pass on a faithful one. Absence of a seed is NOT a pass.
"""

from omega_types.refusal import Refusal

from omega_mvp import (
    EvidenceCeiling,
    Packet,
    Seed,
    fidelity,
    FIDELITY_NOT_CLAIMED,
)


def _faithful_seed() -> Seed:
    return Seed(
        family="lp",
        instance="i1",
        carrier="R3",
        constraints=frozenset({"nonneg", "sum_le_1"}),
        protected_boundary=("public_sig",),
        terminal_target=frozenset({"Certificate", "Repair"}),
        evidence_ceiling=EvidenceCeiling.BOUNDARY_CHECKED,
        oracle_policy="none",
        allowed_transforms=frozenset({"normalize", "relabel"}),
    )


def _faithful_packet(seed: Seed, **overrides) -> Packet:
    base = dict(
        family=seed.family,
        instance=seed.instance,
        carrier=seed.carrier,
        constraints=seed.constraints,
        protected_boundary=seed.protected_boundary,
        terminal_target=seed.terminal_target,
        evidence_ceiling=seed.evidence_ceiling,
        oracle_policy=seed.oracle_policy,
        allowed_transforms=seed.allowed_transforms,
    )
    base.update(overrides)
    return Packet(**base)


# Faithful packet passes -> the predicate returns the packet itself.
def test_faithful_packet_passes():
    s = _faithful_seed()
    out = fidelity(s, _faithful_packet(s))
    assert isinstance(out, Packet)
    assert not isinstance(out, Refusal)


# No seed => no fidelity claim (distinct third state), NOT a pass.
def test_absent_seed_is_not_a_pass():
    s = _faithful_seed()
    out = fidelity(None, _faithful_packet(s))
    assert out is FIDELITY_NOT_CLAIMED
    assert not isinstance(out, Packet)


def _assert_clause(seed: Seed, packet: Packet, clause: int):
    out = fidelity(seed, packet)
    assert isinstance(out, Refusal), f"expected refusal for clause {clause}"
    assert out.reason.startswith(f"fidelity_clause_{clause}_"), out.reason


# Clause 1: task identity (family) -- fails closed.
def test_clause1_task_identity_family():
    s = _faithful_seed()
    _assert_clause(s, _faithful_packet(s, family="graph"), 1)


def test_clause1_task_identity_carrier():
    s = _faithful_seed()
    _assert_clause(s, _faithful_packet(s, carrier="R2"), 1)


# Clause 2: constraint preservation -- a DROPPED constraint fails closed.
def test_clause2_constraint_dropped():
    s = _faithful_seed()
    _assert_clause(s, _faithful_packet(s, constraints=frozenset({"nonneg"})), 2)


# Clause 3: protected boundary preservation.
def test_clause3_protected_boundary():
    s = _faithful_seed()
    _assert_clause(s, _faithful_packet(s, protected_boundary=("mutated_sig",)), 3)


# Clause 4: terminal target must be subset of seed's T_s.
def test_clause4_terminal_target_superset():
    s = _faithful_seed()
    bad = frozenset({"Certificate", "Repair", "OracleNeeded"})  # extra element
    _assert_clause(s, _faithful_packet(s, terminal_target=bad), 4)


# Clause 5: evidence ceiling may not exceed the seed's.
def test_clause5_evidence_ceiling_overclaim():
    s = _faithful_seed()  # seed ceiling BoundaryChecked (rank 3)
    over = _faithful_packet(
        s, evidence_ceiling=EvidenceCeiling.EXTERNAL_ORACLE
    )  # rank 4
    _assert_clause(s, over, 5)


# Clause 6: oracle policy equality.
def test_clause6_oracle_policy():
    s = _faithful_seed()
    _assert_clause(s, _faithful_packet(s, oracle_policy="required"), 6)


# Clause 7: allowed_transforms must be subset of the seed's.
def test_clause7_allowed_transforms_superset():
    s = _faithful_seed()
    bad = frozenset({"normalize", "relabel", "rewrite_skeleton"})  # unlicensed
    _assert_clause(s, _faithful_packet(s, allowed_transforms=bad), 7)


# First-failing-clause: an early-clause violation masks a later one.
def test_first_failing_clause_is_returned_in_spine_order():
    s = _faithful_seed()
    # Violate both clause 1 (family) and clause 7 (transforms); clause 1 wins.
    pkt = _faithful_packet(
        s,
        family="graph",
        allowed_transforms=frozenset({"normalize", "relabel", "rewrite_skeleton"}),
    )
    out = fidelity(s, pkt)
    assert isinstance(out, Refusal)
    assert out.reason.startswith("fidelity_clause_1_")
