"""Finite C011 requests must use the owned native composition. AuthorityEffect: None."""
import json

from omega_engine_woland.domain.models import SymbolGameRequestV1
from omega_engine_woland.runtime import build_woland_service


def test_c011_request_keeps_native_composition(tmp_path):
    request = SymbolGameRequestV1(json.dumps({
        "challenge": "c011", "nodes": ["a", "b"], "edges": [["a", "b"]],
        "claims": {"a->b": "1/10"},
    }))
    service = build_woland_service(tmp_path, symbol_game_request=request)
    assert service.native_execution is not None
    assert service.native_execution.symbol_game_request == request
    assert not hasattr(service, "candidate_checker")  # the Python checker slot is retired


def test_c011_actual_native_service_rejects_narrative_fixture_content(tmp_path):
    import hashlib
    from pathlib import Path

    from omega_engine_woland.domain.models import WolandBoutRequestV1
    request = SymbolGameRequestV1(json.dumps({
        "challenge": "c011", "nodes": ["a", "b"], "edges": [["a", "b"]],
        "claims": {"a->b": "1/10"},
    }))
    result = build_woland_service(tmp_path, symbol_game_request=request).execute_bout(
        WolandBoutRequestV1("Check the exact finite certificate", "c011_python_native"),
    )
    assert result.is_ok, result
    outcome = result.unwrap()
    summary = json.loads(Path(outcome.summary_path).read_text(encoding="utf-8"))
    assert len(summary["candidate_checks"]) == 3
    assert {check["checker_id"] for check in summary["candidate_checks"].values()} == {request.checker_id}
    assert {check["verdict"] for check in summary["candidate_checks"].values()} == {"REJECTED"}
    assert outcome.is_check_passed is False
    assert outcome.status == "REFUSED"
    assert outcome.selected_candidate_id == ""
    assert "NO_ELIGIBLE_CANDIDATE" in summary["authorization_blockers"]
    assert summary["fixture_seats"] is True
    folder = Path(outcome.summary_path).parent
    assert {path.name for path in folder.iterdir()} == {
        "receipt.json", "uns.md", "uts.jsonl", "summary.json", "ddc.jsonl", "mam",
    }
    assert outcome.novella_path == str(folder / "uns.md")
    assert outcome.ddc_path == str(folder / "ddc.jsonl")
    assert not (folder / "novella.md").exists()
    assert not (folder / "dda_actions.jsonl").exists()
    receipt = json.loads((folder / "receipt.json").read_text(encoding="utf-8"))
    for name, field in [("uns.md", "uns_sha256"),
                        ("uts.jsonl", "uts_sha256"), ("ddc.jsonl", "ddc_sha256"),
                        ("summary.json", "summary_sha256")]:
        assert hashlib.sha256((folder / name).read_bytes()).hexdigest() == receipt[field]
    assert not (tmp_path / "_intelligence/_woland/seat_calls.jsonl").exists()


def test_c011_request_rejects_duplicate_keys_before_canonicalization():
    import pytest
    for case_json in [
        '{"challenge":"c012","challenge":"c011","nodes":[],"edges":[]}',
        '{"challenge":"c011","nodes":["a","b"],"edges":[["a","b"]],"claims":{"a->b":"1","a->b":"0"}}',
    ]:
        with pytest.raises(ValueError, match="duplicate JSON key"):
            SymbolGameRequestV1(case_json)
