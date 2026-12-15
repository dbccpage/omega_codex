#!/usr/bin/env python3
"""Tests for validate_submission.py.

Uses lora_trainer.create_dry_run_adapter() to generate test fixtures
programmatically. No committed binary fixtures needed.
"""

import json
import os
import sys
import tempfile
import zipfile

# Ensure the omega_core directory is on the path
sys.path.insert(0, os.path.dirname(__file__))

from lora_trainer import create_dry_run_adapter
from validate_submission import MAX_RANK, MODEL_NAME, validate


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

def _make_fixture(tmp_dir: str, rank: int = 16) -> str:
    """Create a valid dry-run adapter fixture and return the zip path."""
    adapter_dir = os.path.join(tmp_dir, "adapter_output")
    return create_dry_run_adapter(adapter_dir, rank=rank)


def _repack_zip(original_zip: str, modifier_fn, new_zip: str | None = None):
    """Unpack a zip, apply modifier_fn to the extracted directory, re-zip.

    modifier_fn(extract_dir) should mutate files in extract_dir.
    Returns path to new zip.
    """
    if new_zip is None:
        new_zip = original_zip

    extract_dir = original_zip + "_extracted"
    os.makedirs(extract_dir, exist_ok=True)

    with zipfile.ZipFile(original_zip, "r") as zf:
        zf.extractall(extract_dir)

    modifier_fn(extract_dir)

    with zipfile.ZipFile(new_zip, "w", zipfile.ZIP_DEFLATED) as zf:
        for root, _dirs, files in os.walk(extract_dir):
            for fname in files:
                full = os.path.join(root, fname)
                arcname = os.path.relpath(full, extract_dir)
                zf.write(full, arcname)

    return new_zip


# ---------------------------------------------------------------------------
# Tests: Valid submission
# ---------------------------------------------------------------------------

def test_valid_submission_passes(capsys):
    """A properly formed dry-run adapter passes validation."""
    with tempfile.TemporaryDirectory() as tmp:
        zip_path = _make_fixture(tmp)
        result = validate(zip_path)
        assert result is True
        captured = capsys.readouterr()
        assert "Result: PASS" in captured.out


def test_valid_submission_rank_32(capsys):
    """Max rank (32) is allowed."""
    with tempfile.TemporaryDirectory() as tmp:
        zip_path = _make_fixture(tmp, rank=32)
        result = validate(zip_path)
        assert result is True
        captured = capsys.readouterr()
        assert "Result: PASS" in captured.out


def test_valid_submission_rank_1(capsys):
    """Minimum rank (1) is allowed."""
    with tempfile.TemporaryDirectory() as tmp:
        zip_path = _make_fixture(tmp, rank=1)
        result = validate(zip_path)
        assert result is True
        captured = capsys.readouterr()
        assert "Result: PASS" in captured.out


# ---------------------------------------------------------------------------
# Tests: File not found / invalid zip
# ---------------------------------------------------------------------------

def test_file_not_found(capsys):
    """Non-existent file returns False."""
    result = validate("/nonexistent/path/submission.zip")
    assert result is False
    captured = capsys.readouterr()
    assert "FAIL" in captured.out
    assert "not found" in captured.out.lower()


def test_invalid_zip(capsys, tmp_path):
    """A non-zip file returns False."""
    fake = tmp_path / "not_a_zip.zip"
    fake.write_text("this is not a zip file")
    result = validate(str(fake))
    assert result is False
    captured = capsys.readouterr()
    assert "FAIL" in captured.out
    assert "not a valid zip" in captured.out.lower()


# ---------------------------------------------------------------------------
# Tests: Missing adapter_config.json
# ---------------------------------------------------------------------------

def test_missing_adapter_config(capsys):
    """Zip without adapter_config.json fails."""
    with tempfile.TemporaryDirectory() as tmp:
        zip_path = os.path.join(tmp, "no_config.zip")
        with zipfile.ZipFile(zip_path, "w") as zf:
            zf.writestr("adapter_model.safetensors", b"\x00" * 16)
        result = validate(zip_path)
        assert result is False
        captured = capsys.readouterr()
        assert "adapter_config.json not found" in captured.out


# ---------------------------------------------------------------------------
# Tests: Invalid JSON in adapter_config
# ---------------------------------------------------------------------------

def test_invalid_json_config(capsys):
    """adapter_config.json with invalid JSON fails."""
    with tempfile.TemporaryDirectory() as tmp:
        zip_path = os.path.join(tmp, "bad_json.zip")
        with zipfile.ZipFile(zip_path, "w") as zf:
            zf.writestr("adapter_config.json", "{not valid json!!!")
            zf.writestr("adapter_model.safetensors", b"\x00" * 16)
        result = validate(zip_path)
        assert result is False
        captured = capsys.readouterr()
        assert "not valid JSON" in captured.out


# ---------------------------------------------------------------------------
# Tests: LoRA rank violations
# ---------------------------------------------------------------------------

def test_rank_exceeds_max(capsys):
    """LoRA rank > 32 fails validation."""
    with tempfile.TemporaryDirectory() as tmp:
        zip_path = _make_fixture(tmp, rank=16)

        def set_rank_64(extract_dir):
            config_path = os.path.join(extract_dir, "adapter_config.json")
            with open(config_path) as f:
                config = json.load(f)
            config["r"] = 64
            with open(config_path, "w") as f:
                json.dump(config, f)

        _repack_zip(zip_path, set_rank_64)
        result = validate(zip_path)
        assert result is False
        captured = capsys.readouterr()
        assert "exceeds maximum" in captured.out.lower()
        assert "r=64" in captured.out


def test_rank_missing(capsys):
    """Missing 'r' field in adapter_config fails validation."""
    with tempfile.TemporaryDirectory() as tmp:
        zip_path = _make_fixture(tmp)

        def remove_rank(extract_dir):
            config_path = os.path.join(extract_dir, "adapter_config.json")
            with open(config_path) as f:
                config = json.load(f)
            del config["r"]
            with open(config_path, "w") as f:
                json.dump(config, f)

        _repack_zip(zip_path, remove_rank)
        result = validate(zip_path)
        assert result is False
        captured = capsys.readouterr()
        assert "missing 'r'" in captured.out.lower()


def test_rank_exactly_33(capsys):
    """Rank 33 (one over max) fails validation."""
    with tempfile.TemporaryDirectory() as tmp:
        zip_path = _make_fixture(tmp)

        def set_rank_33(extract_dir):
            config_path = os.path.join(extract_dir, "adapter_config.json")
            with open(config_path) as f:
                config = json.load(f)
            config["r"] = 33
            with open(config_path, "w") as f:
                json.dump(config, f)

        _repack_zip(zip_path, set_rank_33)
        result = validate(zip_path)
        assert result is False
        captured = capsys.readouterr()
        assert "exceeds maximum" in captured.out.lower()


# ---------------------------------------------------------------------------
# Tests: Wrong model name
# ---------------------------------------------------------------------------

def test_wrong_model_name(capsys):
    """Wrong base model name fails validation."""
    with tempfile.TemporaryDirectory() as tmp:
        zip_path = _make_fixture(tmp)

        def change_model(extract_dir):
            config_path = os.path.join(extract_dir, "adapter_config.json")
            with open(config_path) as f:
                config = json.load(f)
            config["base_model_name_or_path"] = "meta-llama/Llama-3-8B"
            with open(config_path, "w") as f:
                json.dump(config, f)

        _repack_zip(zip_path, change_model)
        result = validate(zip_path)
        assert result is False
        captured = capsys.readouterr()
        assert "does not reference" in captured.out.lower()
        assert MODEL_NAME in captured.out


# ---------------------------------------------------------------------------
# Tests: Missing safetensors
# ---------------------------------------------------------------------------

def test_missing_safetensors(capsys):
    """Zip without .safetensors file fails validation."""
    with tempfile.TemporaryDirectory() as tmp:
        zip_path = _make_fixture(tmp)

        def remove_safetensors(extract_dir):
            for fname in os.listdir(extract_dir):
                if fname.endswith(".safetensors"):
                    os.remove(os.path.join(extract_dir, fname))

        _repack_zip(zip_path, remove_safetensors)
        result = validate(zip_path)
        assert result is False
        captured = capsys.readouterr()
        assert "no .safetensors file" in captured.out.lower()


# ---------------------------------------------------------------------------
# Tests: Warning cases (peft_type)
# ---------------------------------------------------------------------------

def test_wrong_peft_type_warns_but_passes(capsys):
    """Wrong peft_type produces a warning but still passes."""
    with tempfile.TemporaryDirectory() as tmp:
        zip_path = _make_fixture(tmp)

        def change_peft_type(extract_dir):
            config_path = os.path.join(extract_dir, "adapter_config.json")
            with open(config_path) as f:
                config = json.load(f)
            config["peft_type"] = "ADALORA"
            with open(config_path, "w") as f:
                json.dump(config, f)

        _repack_zip(zip_path, change_peft_type)
        result = validate(zip_path)
        # peft_type mismatch is a warning, not an error
        assert result is True
        captured = capsys.readouterr()
        assert "WARNING" in captured.out
        assert "ADALORA" in captured.out


# ---------------------------------------------------------------------------
# Tests: Constants
# ---------------------------------------------------------------------------

def test_constants():
    """Verify module constants match competition requirements."""
    assert MODEL_NAME == "nvidia/Nemotron-3-Nano-30B"
    assert MAX_RANK == 32


if __name__ == "__main__":
    import pytest
    sys.exit(pytest.main([__file__, "-v"]))
