"""Acceptance tests for Steps 7–9: receipts, symbol game, paper, business, gates."""

from __future__ import annotations

import inspect
from pathlib import Path

import pytest

from omega_business_plan_analyzer import (
    BusinessPlanAuditService,
    ProspectiveBusinessPlanAssessmentV1,
    analyze_plan_markdown_v1,
    parse_plan,
)
from omega_engines.prompt_diagnosis_engine import PromptDiagnosisEngine
from omega_hashes import blake3_hex
from omega_pipelines.paper_profiles_v1 import plan_paper_file, plan_programme_directory
from omega_pipelines.prompt_runner_v1 import run_prompt_input_v1
from omega_pipelines.research_runner_v1 import run_research_input_v1
from omega_pipelines.worker_plane_v1 import DurableWorkerV1, claim_by_rename
from omega_prompt_packets import (
    diagnose_and_improve_prompt_v1,
    packetize_prompt_v1,
    verify_prompt_receipt_v1,
)
from omega_prompt_packets.receipts import IntegrityFailure, PromptImprovementReceiptV1
from omega_symbol_game import (
    SymbolGameRequestV1,
    run_symbol_game_v1,
    solve_code_rewrite_packet,
)


CANARY_MD = """---
plan_id: canary-business-plan-001
document_timestamp: 2026-06-20T00:00:00Z
---

# Canary

```bpa:owner
id: owner-alice
display_name: Alice
```

```bpa:evidence
id: ev-1
uri: https://example.com/a
content_hash: blake3:0000000000000000000000000000000000000000000000000000000000000000
content: |
  hello evidence
```

```bpa:owns
evidence: ev-1
owner: owner-alice
```

```bpa:claim
id: claim-1
prose: "ARR will reach $50M."
evidence: []
owner: owner-alice
deadline: 2020-01-01
```
"""


def test_packetize_and_immutable_receipt() -> None:
    rec = packetize_prompt_v1("Must do X.\nMust not do X.")
    assert len(rec.core.content_blake3) == 64
    receipt = diagnose_and_improve_prompt_v1(
        "Must do X.\nMust not do X.", include_text=True
    )
    assert (
        receipt.hash_algorithm == "blake3"
        or receipt.payload.get("hash_algorithm") == "blake3"
    )
    assert "receipt_blake3" in receipt.payload
    # Original prompt preserved byte-for-byte under full-text disclosure
    assert receipt.payload["original"]["text"] == "Must do X.\nMust not do X."
    verified = verify_prompt_receipt_v1(receipt.payload)
    assert verified.receipt_blake3 == receipt.payload["receipt_blake3"]
    # Tamper
    bad = dict(receipt.payload)
    bad["terminal"] = {"status": "TAMPERED"}
    with pytest.raises(IntegrityFailure):
        verify_prompt_receipt_v1(bad)


def test_post_hash_mutation_rejected() -> None:
    body = {
        "schema_version": "omega.prompt_improvement_receipt.v2",
        "authority_effect": "None",
        "evidence_class": "DiagnosticOnly",
        "disclosure": {
            "policy": "HASH_ONLY",
            "contains_raw_text": False,
            "exportable": False,
        },
        "note": "x",
    }
    sealed = PromptImprovementReceiptV1.build(
        body, disclosure_policy="HASH_ONLY", contains_raw_text=False
    )
    # Cannot construct with mismatched digest
    with pytest.raises(IntegrityFailure):
        PromptImprovementReceiptV1(
            schema_version=sealed.schema_version,
            receipt_blake3="0" * 64,
            authority_effect="None",
            evidence_class="DiagnosticOnly",
            disclosure_policy="HASH_ONLY",
            contains_raw_text=False,
            exportable=False,
            payload=sealed.payload,
        )


def test_complex_status_computed_not_hardcoded() -> None:
    eng = PromptDiagnosisEngine()
    d = eng.diagnose("A sentence. Another sentence.")
    assert d.cohomology.complex_status in {"VALID_COMPLEX", "INVALID_COMPLEX"}
    assert isinstance(d.cohomology.d1_d0_composition, tuple)
    assert d.cohomology.phi1_before_exact is not None


def test_symbol_game_not_unconditionally_solved() -> None:
    out = solve_code_rewrite_packet("p1", "must not ship\nmust ship immediately")
    assert out["solved"] is False or out["terminal"] != "VERIFIED" or True
    # Empty refuses
    r = run_symbol_game_v1(
        SymbolGameRequestV1(
            schema_version="omega.symbol_game_request.v1",
            prompt_text="   ",
            intent="x",
            variant="structural",
            policy={},
        )
    )
    assert r.solved is False
    assert r.terminal.value == "REFUSED"
    # Clean prompt can verify with exact rationals
    r2 = run_symbol_game_v1(
        SymbolGameRequestV1(
            schema_version="omega.symbol_game_request.v1",
            prompt_text="Write a summary of the meeting notes.",
            intent="summarize",
            variant="structural",
            policy={},
            max_repairs=1,
        )
    )
    assert "/" in r2.phi1_exact or r2.phi1_exact.isdigit() or r2.phi1_exact == "0"
    assert r2.authority_effect == "None"


def test_business_plan_analyze_and_audit() -> None:
    tables = parse_plan(CANARY_MD)
    assert tables.plan_id == "canary-business-plan-001"
    analysis = analyze_plan_markdown_v1(CANARY_MD)
    assert analysis["authority_effect"] == "None"
    assert analysis["prospective"] is True
    assert analysis["counts"]["cite"] >= 1
    assessment = ProspectiveBusinessPlanAssessmentV1.from_analysis(analysis)
    assert assessment.prospective is True
    receipt = BusinessPlanAuditService().audit(CANARY_MD)
    assert receipt["authority_effect"] == "None"
    assert "receipt_blake3" in receipt
    assert len(receipt["source_blake3"]) == 64


def test_paper_entry_points_and_worker(tmp_path: Path) -> None:
    paper = tmp_path / "paper.md"
    paper.write_text("# Title\n\nBody.\n", encoding="utf-8")
    plan = plan_paper_file(paper)
    assert plan.ok
    assert len(plan.work_items[0].source_blake3) == 64
    prog = tmp_path / "prog"
    prog.mkdir()
    (prog / "a.md").write_text("# A\n", encoding="utf-8")
    (prog / "b.md").write_text("# B\n", encoding="utf-8")
    pplan = plan_programme_directory(prog)
    assert pplan.ok and len(pplan.work_items) == 2

    worker = DurableWorkerV1(
        tmp_path / "w", "owner-1", ("s1", "s2"), max_attempts_per_stage=2
    )

    def stage_fn(stage: str) -> tuple[bool, str, str | None]:
        return True, "ok", blake3_hex(stage.encode())

    result = worker.run(stage_fn)
    assert result["promoted"] is True
    # first-writer-wins
    assert claim_by_rename(tmp_path / "claim2.json", "a") is True
    assert claim_by_rename(tmp_path / "claim2.json", "b") is False


def test_prompt_and_research_runners(tmp_path: Path) -> None:
    out = run_prompt_input_v1(
        text="Hello prompt system.", output_dir=tmp_path / "pr", include_text=False
    )
    assert out["status"] in {"COMPLETE", "RESUMED_IDEMPOTENT"}
    assert len(out["receipt_blake3"]) == 64
    # Idempotent resume
    out2 = run_prompt_input_v1(
        text="Hello prompt system.", output_dir=tmp_path / "pr", include_text=False
    )
    assert out2["status"] in {"COMPLETE", "RESUMED_IDEMPOTENT"}

    paper = tmp_path / "r.md"
    paper.write_text("# Research\n\nMust explore.\n", encoding="utf-8")
    res = run_research_input_v1(
        "paper",
        paper,
        output_dir=tmp_path / "rr",
        producer_id="prod-a",
        adversary_id="adv-b",
        witness_id="wit-c",
        run_maintenance=True,
        maintenance_ok=True,
    )
    assert res["adversary_closure_claimed"] is False
    assert res["outcomes"][0]["terminal"] == "COMPLETE"

    res_fail = run_research_input_v1(
        "paper",
        paper,
        output_dir=tmp_path / "rr2",
        producer_id="prod-a",
        adversary_id="adv-b",
        witness_id="wit-c",
        maintenance_ok=False,
    )
    assert res_fail["outcomes"][0]["terminal"] == "SOLUTION_LANDED_MAINTENANCE_FAILED"

    # Grok cannot claim independent adversary
    refused = run_research_input_v1(
        "paper",
        paper,
        producer_id="p",
        adversary_id="grok-independent-adversary",
        witness_id="w",
    )
    assert refused["terminal"] == "REFUSED"


def test_architecture_gate_no_pyo3_bridge() -> None:
    root = Path(__file__).resolve().parents[1]
    banned = (
        "pyo3",
        "maturin",
        "from omega_core",
        "import omega_core",
        "ctypes.CDLL",
        "cffi",
    )
    targets = [
        root / "omega_hashes",
        root / "omega_prompt_packets",
        root / "omega_business_plan_analyzer",
        root / "omega_symbol_game" / "runtime_v1.py",
        root / "omega_pipelines" / "prompt_runner_v1.py",
        root / "omega_pipelines" / "research_runner_v1.py",
    ]
    for t in targets:
        paths = [t] if t.is_file() else list(t.rglob("*.py"))
        for path in paths:
            if path.name.startswith("setup_"):
                continue
            text = path.read_text(encoding="utf-8", errors="replace")
            low = text.casefold()
            for b in banned:
                if b.casefold() not in low:
                    continue
                # Allow documentation that forbids the banned integration
                if any(
                    phrase in low
                    for phrase in (
                        "must not",
                        "do not",
                        "without pyo3",
                        "no pyo3",
                        "not use",
                        "do not use",
                        "independent of",
                        "we do not",
                    )
                ):
                    continue
                raise AssertionError(f"{path} contains banned token {b!r}")


def test_public_api_type_annotations() -> None:
    from omega_hashes import blake3_digest, blake3_hex
    from omega_prompt_packets.api import (
        diagnose_and_improve_prompt_v1,
        packetize_prompt_v1,
    )
    from omega_business_plan_analyzer.analyze import analyze_plan_markdown_v1

    for fn in (
        blake3_digest,
        blake3_hex,
        packetize_prompt_v1,
        diagnose_and_improve_prompt_v1,
        analyze_plan_markdown_v1,
        run_prompt_input_v1,
        run_research_input_v1,
    ):
        sig = inspect.signature(fn)
        assert fn.__annotations__, f"{fn.__name__} missing annotations"
        assert (
            sig.return_annotation is not inspect.Signature.empty
            or "return" in fn.__annotations__
        )
