"""Immediate canonical producer defaults, independent of historical activation."""
from __future__ import annotations

import json
from pathlib import Path

from anomalon.omega_engine.operads.infrastructure.ddc_execution.ddc_tape import (
    FileDdcReceiptStorage,
)
from anomalon.omega_engine.pfp.domain.bridge.symbol_game_packet_ledger import PacketLedgerWriter
from anomalon.omega_engine.pfp.domain.bridge.unified_oe_trace import UnifiedOETraceStore
from anomalon.omega_engine.pfp.infrastructure.persistence.run_artifact_sink import (
    FilesystemRunArtifactSink,
)
from omega_engine_woland.infrastructure.researcher.run_custody_store import (
    FileRunCustody,
)
from omega_engine_woland.use_cases.intelligence_digestion.corpora_scraper import (
    CorporaScraper,
)
from omega_engine_woland.use_cases.intelligence_digestion.omc_dag_miner import (
    OMCDagMiner,
)
from omega_engine_woland.use_cases.intelligence_digestion.paper_review_miner import (
    PaperReviewMiner,
)
from omega_engine_woland.use_cases.nomos_compliance_use_case import BlackrodDefectLogger


def test_research_custody_writes_and_reads_canonical_default(tmp_path):
    store = FileRunCustody(tmp_path)
    assert store.runs == tmp_path / "intelligence_community/darpa/research/runs"
    folder = store._run("bounded")
    folder.mkdir(parents=True)
    assert store.write_raw("bounded", 0, "bounded", b"raw\r\n").is_ok
    assert (folder / "rounds/0/raw/bounded.txt").read_bytes() == b"raw\r\n"
    assert not (tmp_path / "_intelligence").exists()


def test_standalone_miner_default_pipeline_writes_canonical_digest(tmp_path):
    miner = PaperReviewMiner(tmp_path)
    report = miner.run_pipeline(farm=False)
    path = tmp_path / report["output_jsonl"]
    assert path == tmp_path / "intelligence_community/inr/omega_paper_reviews/paper_reviews_digest.jsonl"
    assert path.read_bytes() == b""
    assert OMCDagMiner(tmp_path).archive_root == tmp_path / "intelligence_community/nara/_archive"
    assert CorporaScraper(tmp_path).archive_root == tmp_path / "intelligence_community/nara/_archive"
    assert not (tmp_path / "_intelligence").exists()


def test_blackrod_default_write_is_canonical(tmp_path):
    report = BlackrodDefectLogger.log_investigation(
        "bounded", "bounded", "finite", "fixture", [], "root", "repair", repo_root=tmp_path,
    )
    assert report.parent == tmp_path / "intelligence_community/fbi/blackrod/investigations"
    assert "AuthorityEffect: None" in report.read_text(encoding="utf-8")
    assert not (tmp_path / "_intelligence").exists()


def test_symbol_game_trace_actual_append_and_reader_default_are_canonical(tmp_path):
    sink = FilesystemRunArtifactSink(tmp_path)
    store = UnifiedOETraceStore(sink)
    store.append_trace(task_id="finite", initial_input="bounded", terminal_status="BlockedByEvidence",
                       rounds_completed=0, final_phi1=1.0, final_gamma2=1.0, final_active_count=1,
                       evidence_sha256="a" * 64)
    path = tmp_path / "intelligence_community/odni/unified_oe_trace.jsonl"
    assert json.loads(path.read_bytes())["task_id"] == "finite"
    assert len(store.read_all_traces()) == 1
    assert not (tmp_path / "_intelligence").exists()


def test_ddc_default_persist_readback_and_explicit_custom_destination(tmp_path, monkeypatch):
    monkeypatch.chdir(tmp_path)
    monkeypatch.setenv("OMEGA_INTELLIGENCE_ROOT", str(tmp_path))
    storage = FileDdcReceiptStorage()
    target = storage.destination("finite", None, None)
    assert target == str(tmp_path / "intelligence_community/nara/legacy/evidence/ddc_operad_receipts/finite_operad_receipt.json")
    class Receipt:
        def to_dict(self):
            return {"authority_effect": "None", "bounded": True}
    assert storage.persist(Receipt(), target).is_ok
    assert json.loads(Path(target).read_bytes())["bounded"] is True
    assert storage.destination("finite", "custom/receipt.json", None) == "custom/receipt.json"
    assert not (tmp_path / "_intelligence").exists()


def test_symbol_game_packet_actual_append_uses_canonical_master_ledger(tmp_path):
    class Packet:
        packet_id = "finite"
        carrier_id = "fixture"
        def to_dict(self):
            return {"fixture": True}
    sink = FilesystemRunArtifactSink(tmp_path)
    PacketLedgerWriter().write(artifact_sink=sink, run_dir="run", timestamp_str="finite", clean_slug="fixture",
                              task_id="finite", packet_0=Packet(), step_results=())
    path = tmp_path / "intelligence_community/nara/legacy/unified_oe_packets.jsonl"
    assert json.loads(path.read_bytes())["packet_id"] == "finite"
    assert sink.read_lines(path.relative_to(tmp_path).as_posix())
    assert not (tmp_path / "_intelligence").exists()


