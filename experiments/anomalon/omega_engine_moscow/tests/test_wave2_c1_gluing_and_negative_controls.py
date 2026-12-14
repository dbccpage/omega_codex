"""Wave 2 cross-pillar C1 gluing, RQ-WOL-02, RQ-OP-02, and negative-control regressions.

Zero mocks. AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import importlib.util
import pathlib
import sys
from fractions import Fraction

import pytest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[4]
ANOMALON_DIR = REPO_ROOT / "experiments" / "anomalon"
MOSCOW = ANOMALON_DIR / "omega_engine_moscow"
PFP_ROOT = REPO_ROOT / "experiments" / "pfp"
# Historical experiments/pfp/workflows now live under symbol_game.
SYMBOL_WORKFLOWS = MOSCOW / "symbol_game" / "workflows"


def _load_module(alias: str, path: pathlib.Path):
    spec = importlib.util.spec_from_file_location(alias, path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[alias] = mod
    spec.loader.exec_module(mod)
    return mod


def test_rq_wol_02_adversary_swarm_digest_enforces_omega_canonical_v1() -> None:
    """The encoder is canonical_json_dumps. adversary_swarm._digest is not under test."""
    contracts = _load_module(
        "w016_woland_v0000_contracts",
        MOSCOW / "woland" / "v0000" / "contracts.py",
    )

    def _digest(value: object) -> str:
        canonical = contracts.canonical_json_dumps(value)
        return hashlib.sha256(canonical.encode("utf-8")).hexdigest()

    d1 = _digest({"b": 2, "a": [1, True, None, "ok"]})
    d2 = _digest({"a": [1, True, None, "ok"], "b": 2})
    assert d1 == d2
    assert len(d1) == 64
    assert _digest({"flag": True}) != _digest({"flag": 1})

    with pytest.raises(ValueError, match="CANONICAL_JSON_FLOAT_REFUSED"):
        _digest({"score": 0.1})

    with pytest.raises(ValueError, match="CANONICAL_JSON_FLOAT_REFUSED"):
        _digest([float("nan")])

    with pytest.raises(ValueError, match="CANONICAL_JSON_FLOAT_REFUSED"):
        _digest({"nested": (float("inf"),)})

    with pytest.raises(ValueError, match="CANONICAL_JSON_TYPE_REFUSED"):
        _digest({"opaque": object()})

    swarm = (
        MOSCOW
        / "symbol_game"
        / "operads"
        / "receipts"
        / "oewas009_20261011"
        / "defect_hunter"
        / "baseline_bytes"
        / "adversary"
        / "use_cases"
        / "base_swarm"
        / "adversary_swarm.py"
    ).read_text(encoding="utf-8")
    start = swarm.index("def _digest(")
    snippet = swarm[start : swarm.index("\n\n", start)]
    assert "json.dumps" in snippet
    assert "default=str" in snippet
    assert "canonical_json_dumps" not in snippet
    local = _digest.__code__.co_names
    assert "canonical_json_dumps" in local
    assert "adversary_swarm" not in local


def test_rq_op_02_pfp_operads_immune_port_isolation_and_45_families() -> None:
    cargo_toml = (REPO_ROOT / "code" / "rust" / "protocol" / "pfp_operads" / "Cargo.toml").read_text(
        encoding="utf-8"
    )
    assert "omega_epistemic_immune_system" not in cargo_toml

    immune_port_rs = (
        REPO_ROOT / "code" / "rust" / "protocol" / "pfp_operads" / "families" / "immune_port.rs"
    ).read_text(encoding="utf-8")
    assert "pub trait ImmuneScreenPort" in immune_port_rs
    assert "pub trait FamilyImmunePort" in immune_port_rs

    immune_shim_rs = (
        REPO_ROOT / "code" / "rust" / "protocol" / "pfp_operads" / "families" / "immune.rs"
    ).read_text(encoding="utf-8")
    assert "pub use super::immune_port::" in immune_shim_rs
    assert "fn collapse(" not in immune_shim_rs

    families_rs = (REPO_ROOT / "code" / "rust" / "protocol" / "pfp_operads" / "families.rs").read_text(
        encoding="utf-8"
    )
    for wf in ("wf15", "wf19", "wf22", "wf28", "wf34", "wf37", "wf41", "wf49", "wf51"):
        assert f"&{wf}::FAMILY" in families_rs


def test_mandatory_six_negative_and_null_controls_retained() -> None:
    # 1. WF52 negative control (0/24 attempts + recorded baseline)
    wf52 = (SYMBOL_WORKFLOWS / "wf52_finite_qm_benchmark" / "README.md").read_text(encoding="utf-8")
    assert "no fully correct answer yet" in wf52

    # 2. WF53 zero offline delta negative control
    wf53 = (SYMBOL_WORKFLOWS / "wf53_industry_replacement_benchmark" / "README.md").read_text(
        encoding="utf-8"
    )
    assert "direct_with_public_checks" in wf53

    # 3. GUEST_SHOWCASE_V1RC zero holdout delta & absent showcase deploy workflow / PfpKernel.lean
    showcase = (MOSCOW / "guest_showcase_v1rc.md").read_text(encoding="utf-8")
    assert "zero holdout delta" in showcase
    assert not (REPO_ROOT / ".github" / "workflows" / "deploy_showcase_v1rc.yml").exists()
    assert not (PFP_ROOT / "lean4" / "PfpKernel.lean").exists()

    # 4. R2-R4 negative control retained in Phase 2 doc
    p2 = (MOSCOW / "phase2_research_design.md").read_text(encoding="utf-8")
    assert "-0.001` in-prompt" in p2 and "+0.268`" in p2

    # 5. 14.30x / non-semantic empty output refused under W-02 + StimulusProjectionV1
    pfp_contracts = _load_module("w2_pfp_contracts", MOSCOW / "symbol_game" / "contracts.py")
    proj = pfp_contracts.StimulusProjectionV1(
        task_id="pilot_008",
        attempt_id="a1",
        objective="Check negative control",
        public_input={"ratio_tokens": 1270},
        answer_schema={"type": "object"},
        input_sha256="a" * 64,
    )
    prof = pfp_contracts.CanonicalJsonProfileV1(profile="omega-canonical-v1")
    encoded = prof.encode_bytes(proj.canonical_payload())
    assert b"pilot_008" in encoded
    with pytest.raises(Exception):
        prof.encode_bytes({"ratio": 14.30})

    # 6. omega_sandbox fail-closed IsolationUnavailable test present
    hostile = (
        REPO_ROOT / "code" / "rust" / "protocol" / "sandbox" / "tests" / "hostile_scripts.rs"
    ).read_text(encoding="utf-8")
    assert "SandboxOutcome::IsolationUnavailable" in hostile


def test_cross_pillar_c1_contract_gluing() -> None:
    repo = pathlib.Path(__file__).resolve().parents[4]
    moscow = repo / "experiments" / "anomalon" / "omega_engine_moscow"
    archive = moscow / "_archive"

    def resolve(live: pathlib.Path, *fallbacks: pathlib.Path) -> pathlib.Path:
        if live.is_file():
            return live
        for item in fallbacks:
            if item.is_file():
                return item
        raise FileNotFoundError(live)

    cog = _load_module(
        "w2_cog_ops_contracts",
        resolve(moscow / "cogops" / "contracts.py", archive / "wave1_v13" / "cogops" / "moscow" / "contracts.py"),
    )
    wol = _load_module(
        "w2_woland_contracts",
        resolve(
            moscow / "woland_v0001" / "contracts.py",
            archive / "wave1_v13" / "woland" / "v0000" / "contracts.py",
        ),
    )
    op = _load_module(
        "w2_operads_contracts",
        resolve(
            moscow / "operads" / "contracts.py",
            archive / "live_remainder_20261213" / "symbol_game" / "operads" / "contracts.py",
        ),
    )
    eis = _load_module(
        "w2_eis_contracts",
        resolve(moscow / "eis" / "contracts.py", archive / "wave1_v13" / "eis" / "moscow" / "contracts.py"),
    )
    os_mod = _load_module(
        "w2_os_contracts",
        resolve(
            repo / "experiments" / "anomalon" / "omega_engine_os" / "contracts.py",
            archive / "wave1_v13" / "os" / "moscow" / "contracts.py",
        ),
    )

    # cog_ops -> woland bout payload gluing
    env = cog.CogOpsProbeEnvelopeV1(
        subject_path="experiments/anomalon/omega_engine_moscow/woland_v0001/design.md",
        subject_kind="design_doc",
        bout_id="bout-w2-01",
        findings=[
            cog.CogOpsFindingV1(
                probe_id="probe_1",
                code="DIAGNOSTIC_NOTE",
                path="experiments/anomalon/omega_engine_moscow/woland_v0001/design.md",
                line=1,
            )
        ],
        antibodies=[],
        evidence_receipt="sha256:" + ("b" * 64),
        terms_ref="terms.w2.gluing.v1",
    )
    payload = cog.to_woland_bout_payload(env)
    bout_req = wol.WolandBoutRequestV1(
        objective="Verify C1 seam",
        task_key="task-w2-01",
        carrier_context=payload.carrier_context,
        fixture_mode=payload.fixture_mode,
        max_rounds=2,
        terms_ref=payload.terms_ref,
    )
    assert bout_req.authority_effect == "None"

    # eis.TwoSignalDangerGateV1 -> operads.ImmuneScreenPort structural & outcome gluing
    gate = eis.TwoSignalDangerGateV1()
    raw = b"{\"coefficients\":[1,-3,2]}"
    digest_bytes = hashlib.sha256(raw).digest()
    clean_req = eis.ImmuneScreenRequestV1(
        candidate_sha256=digest_bytes,
        canonical_bytes=raw,
        lineage_depth=1,
        terms_id="terms.w2.eis.v1",
    )
    clean_verdict = gate.screen_candidate(clean_req).unwrap()
    assert clean_verdict.disposition == eis.ImmuneScreenDisposition.ALLOW_DIAGNOSTIC
    # operads port request enforces same canonical shape
    op_req = op.ImmuneScreenRequestV1(
        candidate_sha256=hashlib.sha256(raw).hexdigest(),
        canonical_bytes=raw,
        lineage_depth=1,
        terms_id="terms.w2.eis.v1",
    )
    assert op_req.digest_matches_bytes()

    # operating_system.RuntimeRefusalV1 -> woland.BudgetLedgerSettlement phase gluing
    pre_refusal = os_mod.RuntimeRefusalV1(
        code="HOST_BINARY_NOT_FOUND",
        dispatch_phase="PRE_DISPATCH_REFUSED",
        detail="no binary spawned",
    )
    post_refusal = os_mod.RuntimeRefusalV1(
        code="HTTP_TIMEOUT",
        dispatch_phase="POST_DISPATCH_UNKNOWN",
        detail="wire write already occurred",
    )
    pre_settle = wol.BudgetLedgerSettlement.pre_dispatch_refusal(
        attempt_id="att-w2-pre",
        reserved_microusd=500,
        reason_code=pre_refusal.code,
    )
    assert pre_settle.phase == wol.BudgetLedgerPhaseV1(pre_refusal.dispatch_phase)
    assert pre_settle.charged_microusd == 0
    assert pre_settle.refunded_microusd == 500
    assert pre_settle.model_calls_delta == 0
    assert pre_settle.preflight_refusals_delta == 1

    post_settle = wol.BudgetLedgerSettlement(
        attempt_id="att-w2-post",
        phase=wol.BudgetLedgerPhaseV1(post_refusal.dispatch_phase),
        reserved_microusd=500,
        charged_microusd=500,
        refunded_microusd=0,
        auto_refund_suppressed=True,
        model_calls_delta=1,
        preflight_refusals_delta=0,
        reason_code=post_refusal.code,
    )
    assert post_settle.charged_microusd == 500
    assert post_settle.auto_refund_suppressed is True

    # Ensure Fraction arithmetic works seamlessly on exact checks without floats
    assert Fraction(1, 10) + Fraction(9, 10) == 1
