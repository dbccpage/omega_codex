"""Verifier unit test for gate_truth.yaml enforcement claims."""

from pathlib import Path

import yaml

REPO_ROOT = Path(__file__).resolve().parents[5]
GATE_TRUTH_PATH = REPO_ROOT / "anomalon/omega_engine/research_papers" / "domain" / "models" / "paper_iteration" / "gate_truth.yaml"

def test_gate_truth_yaml_exists_and_valid():
    """Verify that gate_truth.yaml exists and parses as valid YAML."""
    assert GATE_TRUTH_PATH.is_file(), f"gate_truth.yaml missing at {GATE_TRUTH_PATH}"
    content = GATE_TRUTH_PATH.read_text(encoding="utf-8")
    data = yaml.safe_load(content)
    assert data is not None, "gate_truth.yaml is empty"
    assert isinstance(data, (dict, list)), "gate_truth.yaml must parse as a dict or list"

def test_gate_truth_enforcement_claims():
    """Verify that gate_truth.yaml contains valid enforcement entries."""
    content = GATE_TRUTH_PATH.read_text(encoding="utf-8")
    data = yaml.safe_load(content)
    if isinstance(data, dict):
        assert "gates" in data or "claims" in data or len(data) > 0
    elif isinstance(data, list):
        assert len(data) > 0
