"""Tests for CategoricalSwarm architecture, NaturalTransformations, and CATEGORICAL_SWARM mode."""

from __future__ import annotations

from pathlib import Path

from omega_agent_registry import CategoricalSwarm, CategoricalSwarmReport
from omega_category_theory import Category, Functor, Morphism, Object
from omega_pipelines import SweepMode, omega_engine_research_paper_iterator
from omega_higher_category_theory import NaturalTransformation

RESEARCH_PROGRAMS_DIR = (
    Path(__file__).resolve().parent / "fixtures" / "009_gtoc_ground_up_iteration"
)


def test_natural_transformation_2_morphism() -> None:
    """Test 2-morphism NaturalTransformation between functors."""
    c = Category("C_Test")
    f1 = Functor("F1", c, c, lambda obj: obj, lambda m: m)
    f2 = Functor("F2", c, c, lambda obj: obj, lambda m: m)

    obj_x = Object("X")
    obj_y = Object("Y")
    c.add_object(obj_x)
    c.add_object(obj_y)

    alpha_x = Morphism(source=obj_x, target=obj_x, mapping=lambda x: x, name="alpha_X")
    alpha_y = Morphism(source=obj_y, target=obj_y, mapping=lambda y: y, name="alpha_Y")

    nt = NaturalTransformation("alpha", f1, f2, {obj_x: alpha_x, obj_y: alpha_y})
    assert nt.component(obj_x).name == "alpha_X"

    m = Morphism(source=obj_x, target=obj_y, mapping=lambda x: x, name="f")
    assert nt.verify_naturality(m) is True


def test_categorical_swarm_initialization_and_execution(tmp_path: Path) -> None:
    """Test CategoricalSwarm agent functors and swarm execution over preprints."""
    swarm = CategoricalSwarm()
    assert len(swarm.agents) == 11
    assert "ImproverAgent" in swarm.agents
    assert "BlackrodAgent" in swarm.agents

    paper_file = RESEARCH_PROGRAMS_DIR / "001_gtoc_time.md"
    assert paper_file.exists()

    report = swarm.execute_swarm(paper_file)
    assert isinstance(report, CategoricalSwarmReport)
    assert report.total_papers == 1
    assert report.status == "COMPLETED"
    assert len(report.functor_traces) == 8  # 8 functor agent steps per paper


def test_paper_iterator_categorical_swarm_mode(tmp_path: Path) -> None:
    """Test omega_engine_research_paper_iterator running in CATEGORICAL_SWARM mode."""
    report = omega_engine_research_paper_iterator(
        target_path=RESEARCH_PROGRAMS_DIR,
        sweep_mode=SweepMode.CATEGORICAL_SWARM,
    )

    # Corpus is 11 papers (000-010), not the historical 13: the Phase 5
    # disposition ruling (commit 2a0da0e7d; see
    # omega_engine/omega_layer_applications/docs/phase5_gtoc_iteration_disposition.md)
    # certified DISCARD_CERTIFIED for 000-010 and removed drafts 011/012 from
    # this fixture corpus (absorbed into published papers 042/043 instead).
    # The "13" expectation here predates that ruling and was never updated.
    assert report.total_papers == 11
    assert report.completed_papers == 11
    assert report.status == "COMPLETED"
    assert report.sweep_mode == SweepMode.CATEGORICAL_SWARM
    assert report.epk_metrics is not None
    assert report.epk_metrics.gpr == 1.0
