"""Multi-mode Symbol Game orchestrator tests (Modes 1, 2, 5).

These run in mock-LLM mode (``conftest`` forces ``ANOMALON_LLM_PROVIDER=mock``
and every orchestrator below is also constructed with ``provider="mock"``), so
they are deterministic and never touch the network.

The suite is deliberately *discriminating*: a "no exception" check would pass
even if the orchestrator silently fell back to stub prompts or never wrote a
log. The assertions below pin the two failure modes that would otherwise be
invisible -- the real Rust YAML must load, and the JSON-L DAG must be written.
"""

import os

import pytest

from omega_pipelines.symbol_game_orchestrator import SymbolGameOrchestrator

MODES = ["candidate_ideas", "proofer", "operator"]

# Markers that appear ONLY in the real Rust YAML templates. If the orchestrator
# resolves the wrong YAML directory it falls back to empty/stub prompts and
# these vanish -- so they are the load-bearing assertions for the path fix.
CONTROLLER_MARKER = "MSS-0 GRAMMAR CONSTRAINT"
STAGE5_MARKER = "MSS-μ Kernel Evaluator"  # "MSS-μ Kernel Evaluator"


def _orch(
    mode: str, seed: str = "Prove the composition of two retractions is a retraction."
) -> SymbolGameOrchestrator:
    return SymbolGameOrchestrator(mode=mode, seed=seed, provider="mock")


# --------------------------------------------------------------------------- #
# Real-prompt loading (catches the YAML-path fallback bug)
# --------------------------------------------------------------------------- #
@pytest.mark.parametrize("mode", MODES)
def test_mode_loads_real_yaml_prompts(mode):
    orch = _orch(mode)
    preamble = orch._load_preamble()
    assert preamble, f"controller preamble for {mode} is empty (wrong YAML path?)"
    assert CONTROLLER_MARKER in preamble
    stage5 = orch._load_template_system_prompt("stage_5_mss_mu_evaluator.yaml")
    assert STAGE5_MARKER in stage5, (
        f"stage-5 template for {mode} did not load real YAML"
    )


def test_unknown_mode_rejected():
    with pytest.raises(ValueError):
        SymbolGameOrchestrator(mode="nonsense", seed="x", provider="mock")


# --------------------------------------------------------------------------- #
# Full execution across all three modes (catches the missing `import json`)
# --------------------------------------------------------------------------- #
@pytest.mark.parametrize("mode", MODES)
def test_mode_executes_all_eight_stages(mode):
    orch = _orch(mode)
    result = orch.execute()

    assert result["status"] == "success"
    steps = result["steps"]
    # Mock responses never trip a terminal flag, so all 8 stages run.
    assert len(steps) == 8
    assert [s for s in steps if "Mechanical" in s["name"]], (
        "stage 5 mechanical step missing"
    )

    # The real controller preamble is threaded into every LLM stage's system
    # prompt -- proves prompts were genuinely loaded end to end, not stubbed.
    llm_steps = [s for s in steps if "Mechanical" not in s["name"]]
    assert llm_steps
    for s in llm_steps:
        assert CONTROLLER_MARKER in s["details"]["system_prompt"]

    for key in ("operators", "epk", "terminal_status", "solved", "authority"):
        assert key in result

    # Firewall: the run must never present itself as an Omega authority terminal,
    # no matter the mode or how ``solved`` reads.
    assert result["authority"]["is_auth"] is False

    # The JSON-L DAG log exists and has a line per stage (catches `import json`).
    assert os.path.exists(orch.jsonl_path)
    with open(orch.jsonl_path, encoding="utf-8") as f:
        lines = [ln for ln in f if ln.strip()]
    assert len(lines) >= 8


@pytest.mark.parametrize("mode", MODES)
def test_run_manifest_and_stage_artifacts_written(mode):
    orch = _orch(mode)
    orch.execute()
    manifest = os.path.join(orch.runs_dir, "manifest.json")
    assert os.path.exists(manifest), "run manifest not written"
    import json

    with open(manifest, encoding="utf-8") as f:
        data = json.load(f)
    assert data["mode"] == mode
    assert data["stage_count"] == 8
    # Each stage response persisted as its own artifact.
    artifacts = [n for n in os.listdir(orch.runs_dir) if n.startswith("stage_")]
    assert len(artifacts) == 8


def test_stage5_output_is_schema_compliant():
    orch = _orch("proofer", seed="seed term about edges and nodes")
    result = orch.execute()
    mech = [s for s in result["steps"] if "Mechanical" in s["name"]]
    assert len(mech) == 1
    body = mech[0]["details"]["response"]
    # Compliant MSS-μ evaluator schema (matches the Rust response_schema shape).
    for token in (
        "result:",
        "classification:",
        "chain_condition:",
        "trichotomy_class:",
        "authority_ceiling: lift_contract",
    ):
        assert token in body


# --------------------------------------------------------------------------- #
# Stage 5 mechanical classifier: the trichotomy is the load-bearing claim.
# The ring complex makes phi==0 <=> gamma==0, so Surv (phi>0, gamma~0) is
# unreachable *through the solver*; we therefore table-test the pure decision
# function over all three branches AND drive the reachable Ex/Open cases through
# the real cochain. d1 d0 = 0 is asserted as a genuine computed check.
# --------------------------------------------------------------------------- #
def test_label_from_metrics_covers_full_trichotomy():
    orch = _orch("proofer")
    assert orch._label_from_metrics(0.0, 0.0)[0] == "Ex"  # exact & closed
    assert orch._label_from_metrics(0.5, 0.0)[0] == "Surv"  # closed, not exact
    assert orch._label_from_metrics(0.5, 0.5)[0] == "Open"  # not closed

    _, closed, exact = orch._label_from_metrics(0.0, 0.0)
    assert closed and exact
    _, closed, exact = orch._label_from_metrics(0.5, 0.5)
    assert not closed and not exact


def test_classify_cochain_zero_mass_is_exact_and_chain_holds():
    orch = _orch("proofer")
    review = {"obstruction": {"obstructions": [{"severity": 0.0}] * 4}}
    cls = orch._classify_cochain(review)
    assert cls["label"] == "Ex"
    assert cls["phi_value"] < 1e-4 and cls["gamma_value"] < 1e-4
    assert cls["chain_ok"] is True  # genuine d1 ∘ d0 == 0 check, not a literal


def test_classify_cochain_circulation_is_open_with_residual():
    orch = _orch("proofer")
    review = {
        "obstruction": {
            "obstructions": [
                {"severity": 0.9},
                {"severity": 0.1},
                {"severity": 0.5},
                {"severity": 0.2},
            ]
        }
    }
    cls = orch._classify_cochain(review)
    assert cls["label"] == "Open"
    assert cls["gamma_value"] > 1e-4
    assert any(
        abs(x) > 1e-6 for x in cls["residual"]
    )  # non-empty higher-arity residual
    assert cls["chain_ok"] is True


def test_classify_is_deterministic_and_input_sensitive():
    orch = _orch("proofer")
    zero = orch._classify_cochain(
        {"obstruction": {"obstructions": [{"severity": 0.0}] * 4}}
    )
    big = orch._classify_cochain(
        {
            "obstruction": {
                "obstructions": [
                    {"severity": 1.0},
                    {"severity": 0.2},
                    {"severity": 0.7},
                    {"severity": 0.3},
                ]
            }
        }
    )
    assert zero["label"] == "Ex"
    assert big["label"] == "Open"
    # Determinism: identical input -> identical classification.
    again = orch._classify_cochain(
        {"obstruction": {"obstructions": [{"severity": 0.0}] * 4}}
    )
    assert again["label"] == zero["label"]
    assert abs(again["phi_value"] - zero["phi_value"]) < 1e-9
    assert abs(again["gamma_value"] - zero["gamma_value"]) < 1e-9


def test_format_stage5_emits_chain_fail_refusal_and_terminal():
    """A violated chain condition must surface a CHAIN_FAIL refusal that is
    detectable as an early-exit terminal (consistency with the LLM branch)."""
    orch = _orch("proofer")
    broken = {
        "phi_value": 0.5,
        "gamma_value": 0.5,
        "residual": [0.5],
        "label": "Open",
        "closed": False,
        "exact": False,
        "chain_ok": False,
        "chain_max": 0.3,
        "n": 3,
    }
    body = orch._format_stage_5_yaml(broken, "t0")
    assert "CHAIN_FAIL" in body
    assert orch.check_terminal_condition(body) == "ProcessObstruction"

    # And the healthy path issues no refusal / no terminal.
    ok = {
        "phi_value": 0.0,
        "gamma_value": 0.0,
        "residual": [0.0, 0.0, 0.0],
        "label": "Ex",
        "closed": True,
        "exact": True,
        "chain_ok": True,
        "chain_max": 0.0,
        "n": 3,
    }
    healthy = orch._format_stage_5_yaml(ok, "t0")
    assert "CHAIN_FAIL" not in healthy
    assert orch.check_terminal_condition(healthy) is None
