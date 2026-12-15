"""EPIC-OE-PAPER-003 — increment scratchpad + --increment yes|no."""

from __future__ import annotations

from pathlib import Path

import pytest

from omega_engine_woland.domain.research.paper_run_graph import (
    PaperRunGraphError,
)
from omega_engine_woland.entrypoints.research.plan_cli import (
    main as plan_main,
)
from omega_engine_woland.infrastructure.research.increment_pad import (
    load_pad,
    open_increment_pad,
    open_or_plan,
    refuse_merge_unless_ready,
    run_py_adversary,
)


@pytest.fixture()
def mini_paper(tmp_path: Path) -> Path:
    root = tmp_path / "pkg"
    root.mkdir()
    (root / "docs").mkdir()
    (root / "paper.md").write_text("# P\n", encoding="utf-8")
    (root / "docs" / "claim_ir.yaml").write_text(
        "schema_version: claim_ir/v1\nclaims:\n  - claim_id: C1\n"
        "    mechanization_class: PYTHON_INSTANCE\n",
        encoding="utf-8",
    )
    return root


def test_increment_no_is_plan_only(mini_paper: Path):
    out = open_or_plan(mini_paper, increment="no")
    assert out["increment"] == "no"
    assert out["pad"] is None
    assert out["plan"]["read_only"] is True
    assert not (mini_paper / "docs" / "scratchpad").exists()


def test_increment_yes_requires_residual(mini_paper: Path):
    with pytest.raises(PaperRunGraphError, match="residual"):
        open_or_plan(mini_paper, increment="yes", residual_id="")


def test_open_pad_and_py_adversary_fail_then_pass(mini_paper: Path):
    pad = open_increment_pad(mini_paper, "R-DEMO-1", lanes="prose,py")
    assert Path(pad.pad_root).is_dir()
    assert (Path(pad.pad_root) / "pad_manifest.json").is_file()
    assert "scratchpad" in pad.pad_root

    pad = run_py_adversary(pad)
    assert pad.adversary_status == "fail"

    # Proposer fixes candidate (host does not; test simulates)
    cand = Path(pad.pad_root) / "py" / "candidate.py"
    cand.write_text(
        f"RESIDUAL_ID = {pad.residual_id!r}\n\n"
        "def extend_marker() -> str:\n"
        "    return RESIDUAL_ID\n",
        encoding="utf-8",
    )
    pad = run_py_adversary(pad)
    assert pad.adversary_status == "pass"

    with pytest.raises(PaperRunGraphError, match="P3-07D/P3-07A"):
        refuse_merge_unless_ready(pad, authorizer_accept=False)

    with pytest.raises(PaperRunGraphError, match="P3-07D/P3-07A"):
        refuse_merge_unless_ready(pad, authorizer_accept=True)
    assert not (mini_paper / "src").exists()


def test_merge_refused_while_fail(mini_paper: Path):
    pad = open_increment_pad(mini_paper, "R-X", lanes="py")
    pad = run_py_adversary(pad)
    assert pad.adversary_status == "fail"
    with pytest.raises(PaperRunGraphError, match="adversary_status"):
        refuse_merge_unless_ready(pad, authorizer_accept=True)


def test_cli_plan_increment_yes(mini_paper: Path):
    rc = plan_main(
        [
            "plan",
            str(mini_paper),
            "--increment",
            "yes",
            "--residual",
            "R-CLI",
            "--lanes",
            "prose,py",
        ]
    )
    assert rc == 0
    pads = list((mini_paper / "docs" / "scratchpad").iterdir())
    assert len(pads) == 1
    man = load_pad(pads[0])
    assert man.residual_id == "R-CLI"
    # seeded test fails until fixed
    assert man.adversary_status == "fail"


def test_cli_increment_no_default(mini_paper: Path, capsys):
    rc = plan_main(["plan", str(mini_paper)])
    assert rc == 0
    out = capsys.readouterr().out
    assert "PLAN_OK" in out
    assert "INCREMENT" not in out or "increment: no" in out
