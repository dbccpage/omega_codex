"""OMEGA-RESEARCH-INTEGRITY-1 — RHYPO as hostile acceptance suite.

AuthorityEffect: None.

Permanent regression fixtures for accepted RHYPO defect classes + PR #1990 review repairs.
"""

from __future__ import annotations

import hashlib
import json
import subprocess
import sys
from pathlib import Path

import pytest

PLAYPEN = Path(__file__).resolve().parents[1]
INTEGRITY = PLAYPEN / "omega_integrity"
if str(PLAYPEN) not in sys.path:
    sys.path.insert(0, str(PLAYPEN))

from omega_integrity.authority_gate import (  # noqa: E402
    AuthorityGate,
    AuthorityLoadError,
    OperatorAuthoritySnapshot,
    Terminal,
    check_integrity_allowed,
    check_rh_derivation_allowed,
    classify_search_outcome,
    gate_from_playpen,
    load_operator_authority,
    parse_active_from_night_state,
    run_if_authorized,
)
from omega_integrity.claim_state_compiler import (  # noqa: E402
    ClaimStateCompileError,
    compile_current_state,
    write_overlay_json,
    _load_yaml_strict,
)
from omega_integrity.receipt_dag import (  # noqa: E402
    Assessment,
    RawReceipt,
    ReceiptMismatch,
    bind_assessment,
    content_hash,
    refuse_raw_mutation,
    validate_all_experiment_receipts,
    verify_assessment_chain,
)
from omega_integrity.semantic_contract import (  # noqa: E402
    OperatorType,
    SemanticContract,
    SemanticInvariantFailed,
    SupportDomain,
    TopologyClass,
    TopologyEmbeddingWitness,
    support_of_autocorrelation_reflected,
    support_of_convolution_self,
    validate_contract,
    validate_gram_result_conditionality,
    validate_no_certificate_under_sampled_m4,
    validate_no_sl02a_resurrection,
    validate_support_transport,
)


# ---------------------------------------------------------------------------
# Ω0
# ---------------------------------------------------------------------------


def test_defect_ledger_covers_rhypo_core_classes() -> None:
    import yaml

    ledger = yaml.safe_load((INTEGRITY / "defect_ledger.yaml").read_text(encoding="utf-8"))
    ids = {d["id"] for d in ledger["defects"]}
    required = {
        "DEF-C001-SUPPORT-TRUNC",
        "DEF-C006-SOURCE-RESULT-FORK",
        "DEF-C007-ALGORITHM-FORK",
        "DEF-C021-BOUNDED-SEARCH-SENTINEL",
        "DEF-C025-C026-C030-M4-BELOW-TRUE",
        "DEF-C029-WRONG-TOPOLOGY",
        "DEF-C030-C035-ORIGIN-JET",
        "DEF-C037-CARRIER-MISMATCH",
        "DEF-WEIL-LINEAR-AS-QUADRATIC",
        "DEF-SL01-C009-C020-DIGAMMA-BOUNDS",
        "DEF-SQUARE-VS-SLICE",
        "DEF-EIG-WITHOUT-NORMALIZATION",
        "DEF-HISTORICAL-OVERLAY",
        "DEF-RH-STOP-SOCIAL",
    }
    assert not (required - ids)
    assert ledger["packet_id"] == "OMEGA-RESEARCH-INTEGRITY-1"


def test_claim_graph_has_current_overlay() -> None:
    import yaml

    graph = yaml.safe_load(
        (INTEGRITY / "claim_graph_current.yaml").read_text(encoding="utf-8")
    )
    actual_scripts = len(list((INTEGRITY.parent / "experiments").glob("exp_*.py")))
    assert graph["experiment_inventory"]["scripts"] == actual_scripts
    integrity = next(c for c in graph["claims"] if c["id"] == "OMEGA_RESEARCH_INTEGRITY_1")
    assert integrity.get("spawn_next_packet") is False


def test_experiment_inventory_matches_tree() -> None:
    import yaml

    graph = yaml.safe_load(
        (INTEGRITY / "claim_graph_current.yaml").read_text(encoding="utf-8")
    )
    actual_scripts = len(list((INTEGRITY.parent / "experiments").glob("exp_*.py")))
    actual_results = len(list((INTEGRITY.parent / "experiments").glob("*_result.json")))
    assert graph["experiment_inventory"]["scripts"] == actual_scripts
    assert graph["experiment_inventory"]["result_json"] == actual_results


# ---------------------------------------------------------------------------
# Ω1 semantic contract
# ---------------------------------------------------------------------------


def _base_contract(**overrides) -> SemanticContract:
    fields = dict(
        carrier_id="carrier_g_star",
        carrier_definition_hash="abc123",
        operator_type=OperatorType.QUADRATIC,
        support_domain=SupportDomain(-1.0, 1.0),
        support_transport_law="convolution_self",
        topology=TopologyClass.C2,
        norm_or_mass_form="L2_mass",
        normalization="unit_mass",
        representation_paths=("grid_F", "fourier_g"),
        required_commuting_identities=("F_eq_abs_ghat_sq",),
        authority_effect="None",
    )
    fields.update(overrides)
    return SemanticContract(**fields)


def test_support_transport_and_product_identity() -> None:
    gen = SupportDomain(-2.0, 2.0)
    required = support_of_convolution_self(gen)
    assert required.lo == pytest.approx(-4.0)
    assert required.hi == pytest.approx(4.0)
    validate_support_transport(gen, SupportDomain(-4.0, 4.0), law="convolution_self")
    with pytest.raises(SemanticInvariantFailed) as ei:
        validate_support_transport(gen, SupportDomain(-2.0, 2.0), law="convolution_self")
    assert ei.value.code in {"SUPPORT_TRANSPORT_VIOLATION", "SUPPORT_TRUNCATION"}


def test_asymmetric_autocorrelation_reflected_support() -> None:
    """[a,b] reflected autocorrelation is [a-b,b-a], not [2a,2b]."""
    gen = SupportDomain(0.0, 2.0)
    conv = support_of_convolution_self(gen)
    auto = support_of_autocorrelation_reflected(gen)
    assert conv == SupportDomain(0.0, 4.0)
    assert auto == SupportDomain(-2.0, 2.0)
    # Assembling only convolution support fails under reflected law
    with pytest.raises(SemanticInvariantFailed):
        validate_support_transport(gen, conv, law="autocorrelation_reflected")
    validate_support_transport(gen, auto, law="autocorrelation_reflected")


def test_linear_object_not_quadratic_form() -> None:
    c = _base_contract(operator_type=OperatorType.LINEAR)
    with pytest.raises(SemanticInvariantFailed) as ei:
        validate_contract(c, claiming_gram=True)
    assert ei.value.code == "LINEAR_AS_QUADRATIC"


def test_topology_obligation_mismatch_refused() -> None:
    """L2 cannot discharge C2 without explicit embedding witness."""
    c = _base_contract(
        topology=TopologyClass.L2,
        obligation_topology=TopologyClass.C2,
    )
    with pytest.raises(SemanticInvariantFailed) as ei:
        validate_contract(c)
    assert ei.value.code == "TOPOLOGY_OBLIGATION_MISMATCH"


def test_topology_no_false_rank_ladder() -> None:
    """H1 must not silently equal C1; unknown comparisons refuse."""
    c = _base_contract(
        topology=TopologyClass.H1,
        obligation_topology=TopologyClass.C1,
    )
    with pytest.raises(SemanticInvariantFailed) as ei:
        validate_contract(c)
    assert ei.value.code == "TOPOLOGY_OBLIGATION_MISMATCH"


def test_topology_embedding_witness_allows_declared_discharge() -> None:
    w = TopologyEmbeddingWitness(
        from_topology=TopologyClass.H1,
        to_topology=TopologyClass.C0,
        domain="R^n_open_bounded",
        dimension="n=1",
        assumptions=("Sobolev embedding on bounded interval", "n=1"),
        citation_or_proof_id="toy-witness-not-a-theorem",
    )
    c = _base_contract(
        topology=TopologyClass.H1,
        obligation_topology=TopologyClass.C0,
        topology_embeddings=(w,),
    )
    validate_contract(c)


def test_carrier_id_must_match_test_and_eval() -> None:
    c = _base_contract(
        carrier_id="basis_nested",
        evaluation_carrier_id="basis_gram_other",
    )
    with pytest.raises(SemanticInvariantFailed) as ei:
        validate_contract(c)
    assert ei.value.code == "CARRIER_MISMATCH"


def test_eigenvalue_requires_normalization() -> None:
    c = _base_contract(normalization=None, norm_or_mass_form=None)
    with pytest.raises(SemanticInvariantFailed) as ei:
        validate_contract(c, claiming_eigenvalue=True)
    assert ei.value.code == "EIGEN_WITHOUT_NORMALIZATION"


def test_square_not_silently_slice() -> None:
    with pytest.raises(SemanticInvariantFailed) as ei:
        validate_contract(
            _base_contract(),
            claimed_class="A_N_slice",
            actual_class="A_N_square",
        )
    assert ei.value.code == "SQUARE_AS_SLICE"


def test_commuting_representation_required() -> None:
    c = _base_contract(
        representation_paths=(),
        required_commuting_identities=("F_eq_abs_ghat_sq",),
    )
    with pytest.raises(SemanticInvariantFailed) as ei:
        validate_contract(c)
    assert ei.value.code == "COMMUTING_IDS_WITHOUT_PATHS"


def test_origin_jet_blocks_c2_density_claim() -> None:
    c = _base_contract(
        topology=TopologyClass.L2,
        obligation_topology=TopologyClass.C2,
        metadata={"jet_lock": "s''(0)=-(3/h^2)s(0)", "claim": "C2_density"},
    )
    with pytest.raises(SemanticInvariantFailed) as ei:
        validate_contract(c)
    assert ei.value.code == "TOPOLOGY_OBLIGATION_MISMATCH"


# ---------------------------------------------------------------------------
# Ω2 receipts
# ---------------------------------------------------------------------------


def test_raw_receipt_immutable_and_bound() -> None:
    receipt = RawReceipt(
        producer_hash="producer_sha_aaa",
        dependency_hashes=("dep1",),
        parameters={"ng": 64, "T": 1.0},
        environment={"python": "3.14"},
        raw_output={"lambda_min": 0.1},
    )
    h = receipt.receipt_hash()
    assert len(h) == 64
    with pytest.raises(Exception):
        receipt.parameters = {"ng": 128}  # type: ignore[misc]
    assessment = Assessment(
        depends_on_raw_receipt=h,
        mathematical_object="lambda_min_estimate",
        current_status="CREDIBLE_EXPERIMENTAL",
        reasons=("matches producer",),
    )
    bind_assessment(receipt, assessment)
    bad = Assessment(
        depends_on_raw_receipt="0" * 64,
        mathematical_object="lambda_min_estimate",
        current_status="CREDIBLE_EXPERIMENTAL",
        reasons=("wrong hash",),
    )
    with pytest.raises(ReceiptMismatch) as ei:
        bind_assessment(receipt, bad)
    assert ei.value.code == "RECEIPT_MISMATCH"


def test_raw_receipt_deep_freeze_survives_caller_mutation() -> None:
    """P1: nested dict mutation after construction must not change hash."""
    params = {"ng": 64, "nested": {"a": 1}}
    raw = {"vals": [1, 2, 3]}
    receipt = RawReceipt(
        producer_hash="p",
        dependency_hashes=(),
        parameters=params,
        environment={},
        raw_output=raw,
    )
    h0 = receipt.receipt_hash()
    params["ng"] = 999
    params["nested"]["a"] = 999
    raw["vals"].append(4)
    assert receipt.receipt_hash() == h0
    assert receipt.parameters["ng"] == 64
    # MappingProxyType is not assignable
    with pytest.raises(TypeError):
        receipt.parameters["ng"] = 1  # type: ignore[index]


def test_downstream_requires_matching_producer_hash() -> None:
    receipt = RawReceipt(
        producer_hash="source_v1",
        dependency_hashes=(),
        parameters={"algo": "A"},
        environment={},
        raw_output={"x": 1},
    )
    assessment = Assessment(
        depends_on_raw_receipt=receipt.receipt_hash(),
        mathematical_object="x",
        current_status="RETRACTED",
        reasons=("algorithm fork",),
        invalidates=("downstream_c008",),
    )
    with pytest.raises(ReceiptMismatch) as ei:
        verify_assessment_chain(
            receipt, assessment, expected_producer_hash="source_v2_different"
        )
    assert ei.value.code == "PRODUCER_HASH_MISMATCH"


def test_validate_all_receipts_reports_byte_association_without_claiming_replay(tmp_path: Path) -> None:
    from omega_integrity.receipt_dag import validate_all_experiment_receipts
    exp_dir = tmp_path / "experiments"
    exp_dir.mkdir()
    script = exp_dir / "exp_c999_fake.py"
    script.write_text("print('v1')\n", encoding="utf-8")
    h1 = hashlib.sha256(script.read_bytes()).hexdigest()
    res = exp_dir / "exp_c999_fake_result.json"
    res.write_text(json.dumps({"id": "EXP-C999", "cycle": 999, "producer_sha256": h1}), encoding="utf-8")
    
    # Matching bytes establish only association, never execution.
    bound = validate_all_experiment_receipts(tmp_path)
    record = bound["exp_c999_fake"]
    assert record["recorded_producer_hash"] == h1
    assert record["current_source_sha256"] == h1
    assert record["producer_hash_matches_current_bytes"] is True
    assert record["execution_verified"] is False
    assert record["status"] == "REPLAY_NOT_VERIFIED"

    # A historical mismatch is exposed, not overwritten or called a replay.
    script.write_text("print('v2_changed')\n", encoding="utf-8")
    record = validate_all_experiment_receipts(tmp_path)["exp_c999_fake"]
    assert record["recorded_producer_hash"] == h1
    assert record["current_source_sha256"] == hashlib.sha256(script.read_bytes()).hexdigest()
    assert record["producer_hash_matches_current_bytes"] is False
    assert record["execution_verified"] is False
    assert record["status"] == "REPLAY_NOT_VERIFIED"


def test_assessment_may_retract_not_mutate_raw() -> None:
    receipt = RawReceipt(
        producer_hash="p",
        dependency_hashes=(),
        parameters={},
        environment={},
        raw_output={"status": "green"},
    )
    h0 = receipt.receipt_hash()
    a1 = Assessment(
        depends_on_raw_receipt=h0,
        mathematical_object="obj",
        current_status="PROMOTED_BY_MISTAKE",
        reasons=("initial",),
    )
    a2 = Assessment(
        depends_on_raw_receipt=h0,
        mathematical_object="obj",
        current_status="RETRACTED",
        reasons=("support was truncated",),
        supersedes=(a1.assessment_hash(),),
    )
    bind_assessment(receipt, a1)
    bind_assessment(receipt, a2)
    assert receipt.receipt_hash() == h0


def test_refuse_raw_mutation_with_stale_hash_claim() -> None:
    receipt = RawReceipt(
        producer_hash="p",
        dependency_hashes=(),
        parameters={"a": 1},
        environment={},
        raw_output={"y": 2},
    )
    payload = receipt.payload()
    payload["raw_output"] = {"y": 999}
    payload["claimed_receipt_hash"] = receipt.receipt_hash()
    with pytest.raises(ReceiptMismatch) as ei:
        refuse_raw_mutation(receipt, payload)
    assert ei.value.code == "RAW_MUTATION_WITH_STALE_HASH"


def test_all_experiment_receipts_are_bound_in_receipt_dag() -> None:
    """All 38+ experiment receipts must be bound against producer scripts and defect ledger."""
    bound = validate_all_experiment_receipts(PLAYPEN)
    assert len(bound) >= 38, f"expected >= 38 bound receipts, got {len(bound)}"



# ---------------------------------------------------------------------------
# Ω3 authority — disk-bound, not caller-minted
# ---------------------------------------------------------------------------


def test_authority_gate_blocks_derivation_under_stop(stop_only_root) -> None:
    """A stop file alone blocks derivation, even with Active yes and the packet listed.

    Uses a constructed root, not the live estate: the mechanism must stay tested
    whatever the estate's current halt state happens to be.
    """
    result = check_rh_derivation_allowed(stop_only_root, packet_id="A3-L2-N5")
    assert result.terminal == Terminal.BLOCKED
    assert "stop" in result.reason.lower()


def test_authority_gate_blocks_derivation_when_active_no(active_no_root) -> None:
    """With no stop file, Active no is on its own sufficient to block."""
    result = check_rh_derivation_allowed(active_no_root, packet_id="A3-L2-N5")
    assert result.terminal == Terminal.BLOCKED
    assert "active" in result.reason.lower()


def test_authority_gate_blocks_derivation_when_packet_unlisted(unlisted_packet_root) -> None:
    """No stop file and Active yes still blocks a packet that is not allowlisted."""
    result = check_rh_derivation_allowed(unlisted_packet_root, packet_id="A3-L2-N5")
    assert result.terminal != Terminal.AUTHORIZED


def test_authority_gate_authorizes_only_when_all_conditions_hold(resumed_root) -> None:
    """The positive case. Without this the suite could pass by always blocking."""
    result = check_rh_derivation_allowed(resumed_root, packet_id="A3-L2-N5")
    assert result.terminal == Terminal.AUTHORIZED


def test_live_estate_halt_state_is_internally_consistent() -> None:
    """Each independent brake must block, without requiring an operator rewrite."""
    snap = load_operator_authority(PLAYPEN)
    packet = sorted(snap.derivation_packets)[0] if snap.derivation_packets else None
    result = check_rh_derivation_allowed(PLAYPEN, packet_id=packet)
    if snap.stop_present:
        assert result.terminal is Terminal.BLOCKED
        assert "stop file present" in result.reason
    elif not snap.active_yes:
        assert result.terminal is Terminal.BLOCKED
        assert "Active is not yes" in result.reason
    elif not snap.derivation_packets:
        assert result.terminal is Terminal.REFUSED
    else:
        assert result.terminal is Terminal.AUTHORIZED


def test_live_consistency_accepts_stop_as_an_independent_emergency_brake(stop_only_root, monkeypatch) -> None:
    monkeypatch.setitem(globals(), "PLAYPEN", stop_only_root)
    test_live_estate_halt_state_is_internally_consistent()


def test_live_consistency_accepts_active_no_as_an_independent_brake(active_no_root, monkeypatch) -> None:
    monkeypatch.setitem(globals(), "PLAYPEN", active_no_root)
    test_live_estate_halt_state_is_internally_consistent()


def test_caller_cannot_mint_integrity_allowlist() -> None:
    """P0: fabricating frozenset({id}) in-process is impossible — no such API."""
    import inspect

    sig = inspect.signature(gate_from_playpen)
    assert "authorized_packets" not in sig.parameters
    assert "active" not in sig.parameters
    sig_gate = inspect.signature(AuthorityGate.__init__)
    assert "authority" not in sig_gate.parameters
    assert "authorized_packets" not in sig_gate.parameters
    r = check_integrity_allowed(PLAYPEN, packet_id="I_MADE_THIS_UP")
    assert r.terminal == Terminal.REFUSED


def test_fabricated_snapshot_cannot_authorize_via_gate(halted_root) -> None:
    """P0 hostile: public snapshot + AuthorityGate must not mint authorization.

    Attack: build a permissive OperatorAuthoritySnapshot in-process
    (stop_present=False, active_yes=True, derivation packet allowlisted)
    and feed it to AuthorityGate. The gate must refuse that path entirely
    and only authorize from disk load of the package root.
    """
    # 1) Snapshot is not caller-constructible
    with pytest.raises(AuthorityLoadError, match="not caller-constructible"):
        OperatorAuthoritySnapshot(
            playpen_root=PLAYPEN,
            stop_file=None,
            stop_present=False,
            active_yes=True,
            integrity_packets=frozenset({"OMEGA-RESEARCH-INTEGRITY-1"}),
            derivation_packets=frozenset({"A3-L2-N5", "FORGED"}),
            enforcement_ceiling="GATE_LIBRARY_IMPLEMENTED_PARTIAL",
            source_path=PLAYPEN / "forged.yaml",
        )

    # 2) AuthorityGate does not accept a snapshot object as first arg.
    #    True regardless of halt state, so the live root is fine here.
    real = load_operator_authority(PLAYPEN)
    with pytest.raises(TypeError, match="does not accept OperatorAuthoritySnapshot"):
        AuthorityGate(real, packet_id="A3-L2-N5", action_kind="derivation")  # type: ignore[arg-type]

    # 3) Disk path blocks derivation under STOP, on a root we constructed
    halted = load_operator_authority(halted_root)
    assert halted.stop_present is True
    gate = AuthorityGate(halted_root, packet_id="A3-L2-N5", action_kind="derivation")
    out = gate.check()
    assert out.terminal == Terminal.BLOCKED
    assert "stop" in out.reason.lower()


def test_parse_active_from_night_state_matrix() -> None:
    """Positive / negative / ambiguous Active parser (fail closed)."""
    # Positive: table yes
    assert parse_active_from_night_state(
        "| Field | Value |\n| Active | **yes** |\n"
    ) is True
    assert parse_active_from_night_state("| Active | yes |\n") is True
    # Positive: key-value
    assert parse_active_from_night_state("Active: yes\n") is True
    assert parse_active_from_night_state("Active=yes\n") is True

    # Negative: table no
    assert parse_active_from_night_state("| Active | **no** |\n") is False
    assert parse_active_from_night_state("| Active | no |\n") is False
    assert parse_active_from_night_state("Active: no\n") is False
    assert parse_active_from_night_state("Active=no\n") is False

    # Negative: hygiene / derivation no on Active line
    assert parse_active_from_night_state(
        "| Active | **yes** | hygiene only |\n"
    ) is False
    assert parse_active_from_night_state(
        "Active: yes (derivation no)\n"
    ) is False
    assert parse_active_from_night_state(
        "Active: yes — mathematical derivation forbidden\n"
    ) is False

    # Ambiguous / missing → False
    assert parse_active_from_night_state("") is False
    assert parse_active_from_night_state("no Active field here\n") is False
    assert parse_active_from_night_state("the Active flag is important\n") is False
    # Conflicting yes and no → fail closed
    assert parse_active_from_night_state(
        "| Active | **yes** |\n| Active | **no** |\n"
    ) is False

    # A realistic night-state document, not the live one. Reading the estate here
    # made the parser's unit test depend on whether the operator had resumed.
    from conftest import NIGHT_STATE_ACTIVE_NO, NIGHT_STATE_ACTIVE_YES

    assert parse_active_from_night_state(NIGHT_STATE_ACTIVE_NO) is False
    assert parse_active_from_night_state(NIGHT_STATE_ACTIVE_YES) is True

    # Prose that spells out the negative form poisons an otherwise positive
    # document. This is the trap that blocked the 2026-09-05 resume until the
    # stale sentence "Agents halt if any of: ... Active=no ..." was rewritten.
    assert parse_active_from_night_state(
        NIGHT_STATE_ACTIVE_YES + chr(10) + "Agents halt if Active=no." + chr(10)
    ) is False


def test_semantic_contract_refuses_non_none_authority_effect() -> None:
    """P1: authority_effect must remain 'None' (no GlobalGreen smuggle)."""
    with pytest.raises(SemanticInvariantFailed) as ei:
        _base_contract(authority_effect="GlobalGreen")
    assert ei.value.code == "AUTHORITY_EFFECT_NOT_NONE"
    with pytest.raises(SemanticInvariantFailed):
        _base_contract(authority_effect="Authorized")
    ok = _base_contract(authority_effect="None")
    assert ok.authority_effect == "None"


def test_operator_authority_evidence_class_is_candidate_internal() -> None:
    import yaml

    data = yaml.safe_load(
        (INTEGRITY / "operator_authority.yaml").read_text(encoding="utf-8")
    )
    assert data.get("evidence_class") == "CANDIDATE_INTERNAL_DIAGNOSTIC"
    assert data.get("authority_effect") == "None"


def test_integrity_packet_authorized_from_disk_while_stop_present(halted_root) -> None:
    """Integrity work stays authorized under a halt. That is the halt's whole design."""
    r = check_integrity_allowed(halted_root, packet_id="OMEGA-RESEARCH-INTEGRITY-1")
    assert r.terminal == Terminal.AUTHORIZED
    snap = load_operator_authority(halted_root)
    assert snap.stop_present is True
    assert "OMEGA-RESEARCH-INTEGRITY-1" in snap.integrity_packets


def test_run_if_authorized_never_calls_fn_when_blocked(halted_root) -> None:
    called = {"n": 0}

    def fn() -> int:
        called["n"] += 1
        return 42

    gate = gate_from_playpen(halted_root, packet_id="A3-L2-N5", action_kind="derivation")
    out = run_if_authorized(gate, fn)
    assert out.terminal == Terminal.BLOCKED
    assert called["n"] == 0


def test_integrity_authorized_is_not_execution_token(halted_root) -> None:
    """P0 hostile: integrity AUTHORIZED under STOP must not run arbitrary callables.

    Attack: obtain a legitimate integrity gate (packet on disk allowlist while
    rh_stop is present), then pass an arbitrary callback to run_if_authorized.
    Capability binding must refuse before invoking the callback.
    """
    called = {"n": 0}

    def arbitrary_callable() -> str:
        called["n"] += 1
        return "escalated"

    # Precondition: integrity is legitimately AUTHORIZED while STOP present
    pre = check_integrity_allowed(halted_root, packet_id="OMEGA-RESEARCH-INTEGRITY-1")
    assert pre.terminal == Terminal.AUTHORIZED
    assert load_operator_authority(halted_root).stop_present is True

    gate = gate_from_playpen(
        PLAYPEN,
        packet_id="OMEGA-RESEARCH-INTEGRITY-1",
        action_kind="integrity",
    )
    assert gate.check().terminal == Terminal.AUTHORIZED

    out = run_if_authorized(gate, arbitrary_callable)
    assert out.terminal == Terminal.REFUSED
    assert "execution token" in out.reason.lower() or "refuses action_kind" in out.reason
    assert called["n"] == 0
    assert out.value is None


def test_rh_execute_spoe_blocks_derivation_under_stop(spoe_root) -> None:
    """P0: the real entrypoint never runs an experiment body under STOP.

    Runs against a copied package root rather than the live estate. An earlier
    version armed and disarmed the live `rh_stop`; that was correct serially and
    raced under `pytest -n 8`, where another worker would see the temporary halt
    file and report a half-completed handshake.

    The canary writes a marker file from its body, so this asserts the body never
    executed -- not merely that the exit code was 2.
    """
    script = spoe_root / "experiments" / "exp_canary.py"
    assert script.is_file()
    proc = subprocess.run(
        [sys.executable, str(spoe_root / "rh_execute.py"), str(script), "--packet", "A3-L2-N5"],
        capture_output=True,
        text=True,
        cwd=str(spoe_root),
        timeout=30,
    )
    assert proc.returncode == 2
    assert "BLOCKED" in proc.stderr
    assert "stop" in proc.stderr.lower()
    assert not (spoe_root / "CANARY_RAN").exists(), (
        "the experiment body executed under STOP -- the gate did not fail closed"
    )
    assert "CANARY BODY EXECUTED" not in proc.stdout


def test_rh_execute_spoe_runs_the_body_once_the_halt_is_lifted(spoe_root) -> None:
    """The positive control for the test above.

    Without it, that test could pass on a runner that refuses everything -- and a
    gate that never authorizes is not a gate.
    """
    (spoe_root / "rh_stop").unlink()
    script = spoe_root / "experiments" / "exp_canary.py"
    proc = subprocess.run(
        [sys.executable, str(spoe_root / "rh_execute.py"), str(script), "--packet", "A3-L2-N5"],
        capture_output=True,
        text=True,
        cwd=str(spoe_root),
        timeout=30,
    )
    assert proc.returncode == 0, proc.stderr
    assert (spoe_root / "CANARY_RAN").is_file()


def test_enforcement_ceiling_documented() -> None:
    """The ceiling is documented in a file that survives a resume.

    It used to be read from `rh_stop`, which vanishes the moment the halt is
    lifted -- so the honesty record disappeared exactly when execution began.
    """
    snap = load_operator_authority(PLAYPEN)
    assert any(tok in snap.enforcement_ceiling for tok in ("PARTIAL", "NOT_ENFORCED", "ENFORCED"))
    authority = (PLAYPEN / "omega_integrity" / "operator_authority.yaml").read_text(
        encoding="utf-8"
    )
    assert "GATE_LIBRARY" in authority or "SPOE" in authority or "rh_execute" in authority


def test_search_ceiling_is_not_found() -> None:
    r = classify_search_outcome(found=True, hit_ceiling=True, value=1.0, bound=10.0)
    assert r.terminal == Terminal.EXHAUSTED
    found = classify_search_outcome(found=True, hit_ceiling=False, value=0.5)
    assert found.terminal == Terminal.FOUND


def test_terminal_enum_covers_required_results() -> None:
    required = {
        "AUTHORIZED",
        "REFUSED",
        "BLOCKED",
        "FOUND",
        "EXHAUSTED",
        "INFEASIBLE",
        "RECEIPT_MISMATCH",
        "SEMANTIC_INVARIANT_FAILED",
    }
    assert required <= {t.value for t in Terminal}


# ---------------------------------------------------------------------------
# Ω4 fail-closed compiler
# ---------------------------------------------------------------------------


def test_claim_state_compiler_overlay(tmp_path: Path) -> None:
    bundle = compile_current_state(INTEGRITY)
    assert bundle["packet_id"] == "OMEGA-RESEARCH-INTEGRITY-1"
    assert bundle["authoritative"] is False
    assert bundle["current_overlay"]["defect_count"] >= 10
    out = write_overlay_json(
        INTEGRITY, tmp_path / "claim_state_overlay.generated.json"
    )
    assert out.is_file()


def test_yaml_load_fail_closed_on_malformed(tmp_path) -> None:
    """Malformed YAML must fail closed, not parse to an empty allowlist.

    Written under tmp_path. It used to write `_tmp_bad.yaml` into the live
    `omega_integrity/` directory, which raced with anything reading that directory
    under `pytest -n 8`.
    """
    bad = tmp_path / "_bad.yaml"
    bad.write_text(":\n  - not: valid: yaml: [", encoding="utf-8")
    with pytest.raises(ClaimStateCompileError) as ei:
        _load_yaml_strict(bad)
    assert ei.value.code == "YAML_PARSE_FAILED"


def test_yaml_load_fail_closed_on_missing() -> None:
    with pytest.raises(ClaimStateCompileError) as ei:
        _load_yaml_strict(INTEGRITY / "does_not_exist.yaml")
    assert ei.value.code == "MISSING_SOURCE"


def test_spawn_next_packet_false_in_packet_docs() -> None:
    text = (PLAYPEN / "rh_next_packet.md").read_text(encoding="utf-8")
    assert "spawn_next_packet: false" in text or "spawn_next_packet:** false" in text
    assert "OMEGA-RESEARCH-INTEGRITY-1" in text


def test_content_hash_stable() -> None:
    a = content_hash({"z": 1, "a": 2})
    b = content_hash({"a": 2, "z": 1})
    assert a == b


def test_reject_certificate_key_under_sampled_m4() -> None:
    """Assert that any payload with sampled_m4_used: True containing certificate keys is rejected."""
    valid_payload = {
        "sampled_m4_used": True,
        "m4_value": 1.25,
        "status": "NUMERICAL_REPLAY",
        "margin": 0.05,
    }
    validate_no_certificate_under_sampled_m4(valid_payload)

    forbidden_cases = [
        {"sampled_m4_used": True, "certified_positive": True},
        {"sampled_m4_used": True, "type": "interval_cert"},
        {"sampled_m4_used": True, "interval_cert_assembly": {"status": "ok"}},
        {"sampled_m4_used": True, "cert_at_5e5": 1e-4},
    ]
    for case in forbidden_cases:
        with pytest.raises(SemanticInvariantFailed) as ei:
            validate_no_certificate_under_sampled_m4(case)
        assert ei.value.code == "CERTIFICATE_KEY_UNDER_SAMPLED_M4"


def test_reject_sl02a_resurrection_under_old_id() -> None:
    """Assert that any claim or node reviving SL-02a or SL-02a-origin as PROVED/PROOF_CANDIDATE without a new replacement ID is rejected."""
    with pytest.raises(SemanticInvariantFailed) as ei:
        validate_no_sl02a_resurrection({"id": "SL-02a", "status": "PROVED"})
    assert ei.value.code == "SL02A_RESURRECTION_REFUSED"

    with pytest.raises(SemanticInvariantFailed) as ei:
        validate_no_sl02a_resurrection({"id": "SL-02a-origin", "status": "PROOF_CANDIDATE"})
    assert ei.value.code == "SL02A_RESURRECTION_REFUSED"

    with pytest.raises(SemanticInvariantFailed) as ei:
        validate_no_sl02a_resurrection({"id": "SL02_ORIGIN_DENSITY", "status": "PROVED"})
    assert ei.value.code == "SL02A_RESURRECTION_REFUSED"

    import yaml
    graph = yaml.safe_load((PLAYPEN / "rh_theorem_graph.yaml").read_text(encoding="utf-8"))
    for node in graph.get("nodes", []):
        validate_no_sl02a_resurrection(node)


def test_ban_bare_proven_in_ledgers() -> None:
    """Scan rh_claim_ledger.md and ensure bare PROVEN (outside PROOF_CANDIDATE, FINITE COMPUTATION, etc.) is absent from status columns."""
    ledger_path = PLAYPEN / "RH_CLAIM_LEDGER.md"
    if not ledger_path.is_file():
        ledger_path = PLAYPEN / "rh_claim_ledger.md"
    ledger_text = ledger_path.read_text(encoding="utf-8")

    for line in ledger_text.splitlines():
        line = line.strip()
        if not line.startswith("|") or line.startswith("|---") or line.startswith("| ID"):
            continue
        parts = [p.strip() for p in line.split("|")]
        if len(parts) >= 4:
            status = parts[3].strip().replace("*", "").upper()
            assert status not in {"PROVEN", "PROVED"}, f"Bare PROVEN/PROVED found in ledger row: {line}"


def test_reject_gram_psd_quoted_without_conditionality() -> None:
    """Assert that any Path B Gram result must carry conditionality tokens (NOT_CERTIFIED / conditional)."""
    valid_result = {
        "id": "LADDER_G16",
        "title": "G16 replay",
        "status": "EXPERIMENTAL",
        "certificate_status": "NOT_CERTIFIED",
    }
    validate_gram_result_conditionality(valid_result)

    unconditional_result = {
        "id": "LADDER_G16",
        "title": "G16 positive",
        "status": "ACCEPTED",
        "certificate_status": "CERTIFIED",
    }
    with pytest.raises(SemanticInvariantFailed) as ei:
        validate_gram_result_conditionality(unconditional_result)
    assert ei.value.code == "GRAM_PSD_MISSING_CONDITIONALITY"

    import yaml
    graph = yaml.safe_load((PLAYPEN / "rh_theorem_graph.yaml").read_text(encoding="utf-8"))
    path_b_ids = {
        "SIMP01_M4", "ORIGIN_MODE_BASIS", "ORIGIN_G5_CERT_OK",
        "ORIGIN_G16_OK", "ORIGIN_G32_OK", "ORIGIN_G64_OK",
        "LADDER_G16", "LADDER_G32", "LADDER_G64",
    }
    for node in graph.get("nodes", []):
        if node.get("id") in path_b_ids:
            validate_gram_result_conditionality(node)


@pytest.mark.parametrize("payload", [
    {"sampled_m4_used": True, "rows": [{"certified_positive": True}]},
    {"rows": [{"sampled_m4_used": True, "certified_positive": True}]},
    {"sampled_m4_used": True, "rows": [{"sampled_m4_used": False, "certificate_status": "CERTIFIED"}]},
    {"sampled_m4_used": True, "certificate_status": "NOT_CERTIFIED", "rows": [{"certificate_status": None}]},
    {"sampled_m4_used": True, "rows": [{"type": "interval_cert"}]},
])
def test_sampled_m4_scope_recurses_without_child_disclaimer_masking(payload) -> None:
    with pytest.raises(SemanticInvariantFailed) as caught:
        validate_no_certificate_under_sampled_m4(payload)
    assert caught.value.code == "CERTIFICATE_KEY_UNDER_SAMPLED_M4"
    assert "$.rows[0]" in str(caught.value)


def test_sampled_m4_scope_accepts_explicit_noncertificate_rows_and_does_not_leak_to_siblings() -> None:
    validate_no_certificate_under_sampled_m4({
        "sampled_m4_used": True,
        "rows": [{"certificate_status": "NOT_CERTIFIED", "nested": {"margin": 1.0}}],
    })
    # This validator is scoped to sampled-M4 claims, not a universal certifier.
    validate_no_certificate_under_sampled_m4({
        "rows": [
            {"sampled_m4_used": True, "certificate_status": "NOT_CERTIFIED"},
            {"sampled_m4_used": False, "certified_positive": True},
        ],
    })


@pytest.mark.parametrize("payload", [
    {"certificate_status": "CERTIFIED", "title": "replay"},
    {"certificate_status": "NOT_CERTIFIED", "rows": [{"certificate_status": "CERTIFIED"}]},
    {"certificate_status": "NOT_CERTIFIED", "rows": [{"certificate_status": None}]},
    {"title": "conditional", "nested": {"kind": "certificate"}},
    {"title": "experimental", "rows": [{"status": "PROVED"}]},
    {"title": "unconditional"},
])
def test_gram_disclaimer_never_overrides_explicit_or_nested_certificate_claims(payload) -> None:
    with pytest.raises(SemanticInvariantFailed) as caught:
        validate_gram_result_conditionality(payload)
    assert caught.value.code == "GRAM_PSD_MISSING_CONDITIONALITY"


def test_gram_explicit_consistent_conditional_rows_remain_admissible_as_metadata() -> None:
    validate_gram_result_conditionality({
        "certificate_status": "NOT_CERTIFIED",
        "rows": [{"certificate_status": "NOT_CERTIFIED", "status": "EXPERIMENTAL"}],
    })
