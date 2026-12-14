"""Dry-run calls the built woland_v001 binary. It does not open a socket."""

from __future__ import annotations

import json
from pathlib import Path

from anomalon.omega_engine.woland_v001.swarm import CannedSource, load_canned, run

MUB = (
    Path(__file__).resolve().parents[8]
    / "atlas"
    / "papers"
    / "006_quantum_mechanics_and_gravity"
    / "006_mub"
    / "quantitative-gap"
    / "prompts"
    / "08_one_ray_torus.md"
)
TOKEN = "CONSTRUCT_ONLY_TOKEN_9182"
SCRATCH = "SCRATCH_NOT_SEALED"


def test_dry_run_seals_with_integer_zero_cost(tmp_path: Path):
    out = tmp_path / "run"
    receipt = run(
        MUB,
        out,
        dry_run=True,
        command="py -3.12 -m anomalon.omega_engine.woland_v001.cli run --prompt 08_one_ray_torus.md --out run --dry-run",
    )
    assert receipt["status"] == "sealed"
    assert receipt["calls"] == 0
    assert receipt["cost_usd"] == 0
    assert isinstance(receipt["cost_usd"], int)
    assert receipt["authority_effect"] == "None"
    assert receipt["authorized_by"] is None
    assert len(receipt["input_sha256"]) == 64
    operads = [json.loads(line) for line in (out / "operads.jsonl").read_text(encoding="utf-8").splitlines() if line]
    two_step = [row for row in operads if row["stage_sequence"] == ["PROPOSE", "CHECK"]]
    assert len(two_step) == 1
    assert two_step[0]["outcome_count"] == 1
    assert two_step[0]["operad_id"].startswith("op_")
    assert (out / "antibodies.jsonl").read_text(encoding="utf-8") == ""
    final = (out / "final_answer.md").read_text(encoding="utf-8")
    assert "Blocking obstruction" in final
    transcript = (out / "transcript.jsonl").read_text(encoding="utf-8")
    assert "API_KEY" not in transcript
    assert SCRATCH not in transcript


def test_missing_prompt_is_refused_without_a_model_call(tmp_path: Path):
    receipt = run(
        tmp_path / "missing.md",
        tmp_path / "out",
        dry_run=True,
        command="dry-run missing",
    )
    assert receipt["status"] == "refused"
    assert receipt["calls"] == 0
    assert receipt["cost_usd"] == 0
    assert isinstance(receipt["cost_usd"], int)


def test_retry_then_valid_keeps_scratch_out_of_later_seats(tmp_path: Path):
    canned = load_canned()
    source = CannedSource(canned, {"Construct": [canned["construct_invalid"]]})
    out = tmp_path / "retry"
    receipt = run(
        MUB,
        out,
        dry_run=True,
        command="dry-run retry",
        source=source,
    )
    assert receipt["status"] == "sealed"
    discriminate = [prompt for seat, prompt in source.prompts if seat == "Discriminate"]
    check = [prompt for seat, prompt in source.prompts if seat == "Check"]
    assert discriminate
    assert check
    assert all(TOKEN not in prompt for prompt in discriminate)
    assert all(SCRATCH not in prompt for prompt in check)
    assert all("Sealed inputs" in prompt for prompt in check)
    joined = "\n".join(prompt for _seat, prompt in source.prompts)
    assert SCRATCH not in joined or any(seat == "Construct" for seat, _prompt in source.prompts)
    later = "\n".join(prompt for seat, prompt in source.prompts if seat != "Construct")
    assert SCRATCH not in later
