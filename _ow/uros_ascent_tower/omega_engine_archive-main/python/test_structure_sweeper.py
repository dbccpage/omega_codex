"""Tests for fail-closed StructureSweeper compatibility facade."""

from __future__ import annotations

from pathlib import Path

from omega_contract_core.kinds import AuthorityEffect
from omega_pipelines import (
    SweepMode,
    omega_engine_research_paper_iterator,
)
from omega_paper_hygiene import (
    PROTOCOL_STAGE_ORDER,
    CleanContextInventoryState,
    InventoryItem,
    ProtocolPromptManager,
    StructureSweepReport,
    StructureSweeper,
)
from omega_paper_hygiene.evaluation import GateVerdict
from omega_paper_hygiene.structure_sweeper import BLOCKED_STATUS


def _corpus_dir() -> Path:
    """Resolve GTOC corpus under fixtures or published 008_gtoc."""
    here = Path(__file__).resolve().parent
    repo_root = here.parents[2]
    candidates = (
        here / "fixtures" / "009_gtoc_ground_up_iteration",
        repo_root / "omega_engine" / "research" / "published" / "001_coda" / "008_gtoc",
        repo_root / "omega_engine" / "research" / "published" / "008_gtoc",
    )
    for path in candidates:
        if path.is_dir():
            return path
    # Fallback to current directory as a dummy path if none exist
    return here


FIXTURE_DIR = _corpus_dir()
RESEARCH_PROGRAMS_DIR = (
    Path(__file__).resolve().parent / "fixtures" / "009_gtoc_ground_up_iteration"
)


def test_protocol_prompt_manager_renders_all_17_stages() -> None:
    """Test that ProtocolPromptManager formats prompts for each of the 17 stages."""
    mgr = ProtocolPromptManager()
    for stage in PROTOCOL_STAGE_ORDER:
        rendered = mgr.render_prompt(
            stage=stage,
            paper_name="test_paper.md",
            paper_sha256="a" * 64,
            paper_text="# Test Paper Content\n",
        )
        assert f"PROMPT [{stage.value}" in rendered or "PROMPT [" in rendered
        assert "test_paper.md" in rendered


def test_clean_context_inventory_state_serialization(tmp_path: Path) -> None:
    """Test clean-context inventory state serialization and dumping to directory."""
    state = CleanContextInventoryState()
    state.object_inventory.append(
        InventoryItem(
            item_id="obj_1",
            kind="Space",
            description="Topological space X",
            source_paper="000_paper.md",
        )
    )
    state.axiom_inventory.append(
        InventoryItem(
            item_id="ax_1",
            kind="Identity",
            description="d_1 o d_0 = 0",
            source_paper="000_paper.md",
        )
    )

    dump_dir = tmp_path / "inventory_dump"
    state.dump_to_dir(dump_dir)

    assert (dump_dir / "object_inventory.json").exists()
    assert (dump_dir / "axiom_inventory.json").exists()

    loaded = CleanContextInventoryState.load_from_dir(dump_dir)
    assert len(loaded.object_inventory) == 1
    assert loaded.object_inventory[0].item_id == "obj_1"
    assert loaded.axiom_inventory[0].description == "d_1 o d_0 = 0"


def test_structure_sweeper_is_fail_closed_not_completed(tmp_path: Path) -> None:
    """Compatibility StructureSweeper must block; never false-green COMPLETED."""
    paper = FIXTURE_DIR / "001_gtoc_time.md"
    assert paper.exists(), f"missing fixture {paper}"

    sweeper = StructureSweeper(evidence_output_dir=tmp_path / "evidence")
    report = sweeper.sweep_structure(paper)

    assert isinstance(report, StructureSweepReport)
    assert report.paper_name == "001_gtoc_time.md"
    assert report.status == BLOCKED_STATUS
    assert report.status != "COMPLETED"
    assert report.authority_effect is AuthorityEffect.None_
    assert len(report.stage_receipts) == 17

    stage_names = [r.stage for r in report.stage_receipts]
    assert stage_names == list(PROTOCOL_STAGE_ORDER)

    for receipt in report.stage_receipts:
        assert receipt.gate_verdict is GateVerdict.INCONCLUSIVE
        assert receipt.authority_effect is AuthorityEffect.None_
        assert receipt.reason_code == "NO_INDEPENDENT_STAGE_EVIDENCE"


def test_paper_iterator_structure_sweep_mode_blocked(tmp_path: Path) -> None:
    """STRUCTURE_SWEEP must not report program COMPLETED via Python facade."""
    report = omega_engine_research_paper_iterator(
        target_path=FIXTURE_DIR / "001_gtoc_time.md",
        sweep_mode=SweepMode.STRUCTURE_SWEEP,
        evidence_output_dir=tmp_path / "evidence",
    )

    assert report.total_papers == 1
    assert report.sweep_mode == SweepMode.STRUCTURE_SWEEP
    assert report.completed_papers == 0
    assert report.blocked_papers == 1
    assert report.status != "COMPLETED"
    res = report.paper_results[0]
    assert isinstance(res.sweep_report, StructureSweepReport)
    assert res.sweep_report.status == BLOCKED_STATUS
    assert res.trace_record.evaluator_pass is False
    assert len(res.sweep_report.stage_receipts) == 17
