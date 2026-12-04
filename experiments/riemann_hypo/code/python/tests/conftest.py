"""Fixture roots for the authority-gate tests.

Before 2026-09-05 these tests asserted the halt mechanism by reading the **live**
estate root: `PLAYPEN = Path(__file__).resolve().parents[1]`. That coupled the
regression suite to operational state, so when the operator lifted the halt the
suite reported ten failures — none of which was a defect in the gate.

A halt mechanism should be tested against a root you construct, not against
whatever the estate happens to be doing today. These fixtures build such roots.
The live root is still used, but only for assertions that are true regardless of
halt state: that a snapshot cannot be caller-constructed, that the gate refuses a
snapshot argument, that an unlisted packet is refused.

AuthorityEffect: None.
"""

from __future__ import annotations

import pathlib
import shutil

import pytest

NIGHT_STATE_ACTIVE_NO = """# RH Night State (fixture)

## Loop status

| Field | Value |
|-------|--------|
| Active | **no** |
"""

NIGHT_STATE_ACTIVE_YES = """# RH Night State (fixture)

## Loop status

| Field | Value |
|-------|--------|
| Active | **yes** |
"""

AUTHORITY_NO_DERIVATION = """schema_version: 1
packet_id: OMEGA-RESEARCH-INTEGRITY-1
authority_effect: None
evidence_class: CANDIDATE_INTERNAL_DIAGNOSTIC
enforcement_ceiling: GATE_LIBRARY_IMPLEMENTED_PARTIAL
derivation:
  require_stop_file_absent: true
  require_active_yes_in_night_state: true
  authorized_packet_ids: []
integrity:
  authorized_packet_ids:
    - OMEGA-RESEARCH-INTEGRITY-1
"""

AUTHORITY_WITH_DERIVATION = AUTHORITY_NO_DERIVATION.replace(
    "  authorized_packet_ids: []",
    "  authorized_packet_ids:\n    - A3-L2-N5",
    1,
)

STOP_TEXT = """OPERATOR HALT — derivation (fixture)

Forbidden while this file is present: derivation packets.
"""


def _build(root: pathlib.Path, *, stop: bool, night: str, authority: str) -> pathlib.Path:
    (root / "omega_integrity").mkdir(parents=True, exist_ok=True)
    (root / "rh_night_state.md").write_text(night, encoding="utf-8")
    (root / "omega_integrity" / "operator_authority.yaml").write_text(authority, encoding="utf-8")
    if stop:
        (root / "rh_stop").write_text(STOP_TEXT, encoding="utf-8")
    return root


@pytest.fixture
def halted_root(tmp_path: pathlib.Path) -> pathlib.Path:
    """A package root under an active halt: stop file present, Active no."""
    return _build(
        tmp_path / "halted",
        stop=True,
        night=NIGHT_STATE_ACTIVE_NO,
        authority=AUTHORITY_NO_DERIVATION,
    )


@pytest.fixture
def stop_only_root(tmp_path: pathlib.Path) -> pathlib.Path:
    """Stop file present but Active yes and a packet listed.

    Isolates the stop file as the sole blocker, so a test can prove the stop
    file alone is sufficient to block.
    """
    return _build(
        tmp_path / "stop_only",
        stop=True,
        night=NIGHT_STATE_ACTIVE_YES,
        authority=AUTHORITY_WITH_DERIVATION,
    )


@pytest.fixture
def active_no_root(tmp_path: pathlib.Path) -> pathlib.Path:
    """No stop file, but Active no. Isolates the night-state condition."""
    return _build(
        tmp_path / "active_no",
        stop=False,
        night=NIGHT_STATE_ACTIVE_NO,
        authority=AUTHORITY_WITH_DERIVATION,
    )


@pytest.fixture
def unlisted_packet_root(tmp_path: pathlib.Path) -> pathlib.Path:
    """No stop file, Active yes, but no derivation packet listed."""
    return _build(
        tmp_path / "unlisted",
        stop=False,
        night=NIGHT_STATE_ACTIVE_YES,
        authority=AUTHORITY_NO_DERIVATION,
    )


@pytest.fixture
def resumed_root(tmp_path: pathlib.Path) -> pathlib.Path:
    """All four conditions met. The only root on which derivation is authorized."""
    return _build(
        tmp_path / "resumed",
        stop=False,
        night=NIGHT_STATE_ACTIVE_YES,
        authority=AUTHORITY_WITH_DERIVATION,
    )


CANARY = """# Canary: writing this file proves the experiment body ran.
from pathlib import Path
Path(__file__).resolve().parents[1].joinpath("CANARY_RAN").write_text("ran", encoding="utf-8")
print("CANARY BODY EXECUTED")
"""


@pytest.fixture
def spoe_root(tmp_path: pathlib.Path) -> pathlib.Path:
    """A standalone copy of the SPOE runner under an armed halt.

    `rh_execute.py` resolves its own package root from `__file__`, so testing that
    it refuses to run under STOP used to mean arming and disarming the *live*
    estate's halt file. That worked serially and raced under `pytest -n 8`: another
    worker would observe the temporary stop file and report a half-completed
    handshake. Copying the runner and its gate into a fixture root removes the
    shared mutable state entirely.

    The experiments directory holds a canary that writes a marker file when its
    body executes, so a test can assert the body never ran rather than only that
    the exit code was 2.
    """
    root = tmp_path / "spoe"
    root.mkdir()
    live = pathlib.Path(__file__).resolve().parents[1]

    # Copy named files rather than copytree-ing the live directory: another test
    # writes a transient `_tmp_bad.yaml` there, and a whole-tree copy races with
    # its cleanup (WinError 2 mid-copy under `pytest -n 8`).
    dest = root / "omega_integrity"
    dest.mkdir()
    for pattern in ("*.py", "*.yaml", "*.json"):
        for src in sorted((live / "omega_integrity").glob(pattern)):
            if src.name.startswith("_tmp"):
                continue
            try:
                shutil.copy2(src, dest / src.name)
            except FileNotFoundError:  # vanished under us; not ours to copy
                continue
    shutil.copy2(live / "rh_execute.py", root / "rh_execute.py")

    (root / "omega_integrity" / "operator_authority.yaml").write_text(
        AUTHORITY_WITH_DERIVATION, encoding="utf-8"
    )
    (root / "rh_night_state.md").write_text(NIGHT_STATE_ACTIVE_YES, encoding="utf-8")
    (root / "rh_stop").write_text(STOP_TEXT, encoding="utf-8")

    (root / "experiments").mkdir()
    (root / "experiments" / "exp_canary.py").write_text(CANARY, encoding="utf-8")
    return root
