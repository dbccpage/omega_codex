"""A8 -- evidence-ceiling preservation + ordered enum (spine §1.6/1.7)."""

from omega_mvp import EvidenceCeiling, allowed_evidence, evidence_rank

EC = EvidenceCeiling


# The route order is the spine total order GrammarOnly < ... < ExternalOracle.
def test_spine_route_is_strictly_increasing():
    route = [
        EC.GRAMMAR_ONLY,
        EC.SCHEMA_CHECKED,
        EC.LOCAL_REPLAY,
        EC.BOUNDARY_CHECKED,
        EC.EXTERNAL_ORACLE,
    ]
    ranks = [evidence_rank(e) for e in route]
    assert ranks == sorted(ranks)
    assert ranks == [0, 1, 2, 3, 4]


# Legacy MVP members alias their spine equivalents in RANK space (values intact).
def test_legacy_members_alias_by_rank():
    assert evidence_rank(EC.SHAPE_ONLY) == evidence_rank(EC.GRAMMAR_ONLY)
    assert evidence_rank(EC.EXTERNAL_ORACLE_REQUIRED) == evidence_rank(
        EC.EXTERNAL_ORACLE
    )
    # String values are unchanged (no serialization break).
    assert EC.SHAPE_ONLY.value == "ShapeOnly"
    assert EC.EXTERNAL_ORACLE_REQUIRED.value == "ExternalOracleRequired"


# Allowed(e, c): equal or below the ceiling is allowed.
def test_allowed_at_or_below_ceiling():
    assert allowed_evidence(EC.LOCAL_REPLAY, EC.BOUNDARY_CHECKED)
    assert allowed_evidence(EC.BOUNDARY_CHECKED, EC.BOUNDARY_CHECKED)
    assert allowed_evidence(EC.GRAMMAR_ONLY, EC.EXTERNAL_ORACLE)


# A packet that claims a ceiling ABOVE the seed's is refused (the over-claim).
def test_overclaim_above_ceiling_refused():
    assert not allowed_evidence(EC.EXTERNAL_ORACLE, EC.BOUNDARY_CHECKED)
    assert not allowed_evidence(EC.BOUNDARY_CHECKED, EC.LOCAL_REPLAY)


# The comparison is actually computed (not just stored): legacy alias respected.
def test_legacy_alias_comparison():
    # ShapeOnly (rank 0) is allowed under any ceiling.
    assert allowed_evidence(EC.SHAPE_ONLY, EC.SCHEMA_CHECKED)
    # ExternalOracleRequired (rank 4) is NOT allowed under LocalReplay (rank 2).
    assert not allowed_evidence(EC.EXTERNAL_ORACLE_REQUIRED, EC.LOCAL_REPLAY)
