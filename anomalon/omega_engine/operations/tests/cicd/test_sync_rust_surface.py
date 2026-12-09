"""Unit tests for sync_rust_surface relocation and quarantine fences.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
from pathlib import Path, PurePosixPath

import pytest

from anomalon.omega_engine.operations.use_cases.cicd.sync_rust_surface import (
    PYTHON_RELOCATIONS,
    RustSurfaceSyncRefusal,
    legacy_generator_status,
    main,
    resolve_python_destination,
    sync_crate,
    validate_python_destination,
    validate_runtime_relocations,
)


def test_deleted_contract_python_destination_is_refused() -> None:
    with pytest.raises(RustSurfaceSyncRefusal) as captured:
        validate_python_destination("omega_contracts/contracts.py")

    assert captured.value.code == "DELETED_CONTRACT_DESTINATION"
    assert captured.value.authority_effect is None
    assert not captured.value.creates_execution_authority

    with pytest.raises(RustSurfaceSyncRefusal) as resolved:
        resolve_python_destination("omega_contracts", "lib.rs")
    assert resolved.value.code == "DELETED_CONTRACT_DESTINATION"


@pytest.mark.parametrize(
    "destination",
    [
        "OMEGA_CONTRACTS/contracts.py",
        "omega_contracts./contracts.py",
        "omega_contracts /contracts.py",
        "omega_contracts.../contracts.py",
        "omega_contracts.__init__.py",
        "OMEGA_~1/contracts.py",
        "OMEGAC~1/contracts.py",
    ],
)
def test_deleted_destination_windows_aliases_are_refused(destination: str) -> None:
    with pytest.raises(RustSurfaceSyncRefusal) as captured:
        validate_python_destination(destination)

    assert captured.value.code == "DELETED_CONTRACT_DESTINATION"


@pytest.mark.parametrize(
    "destination, code",
    [
        ("canonical./contracts.py", "DESTINATION_WINDOWS_ALIAS"),
        ("canonical /contracts.py", "DESTINATION_WINDOWS_ALIAS"),
        ("canonical:stream/contracts.py", "DESTINATION_WINDOWS_ALIAS"),
        ("NUL/contracts.py", "DESTINATION_WINDOWS_RESERVED"),
    ],
)
def test_noncanonical_windows_destination_components_are_refused(
    destination: str, code: str
) -> None:
    with pytest.raises(RustSurfaceSyncRefusal) as captured:
        validate_python_destination(destination)

    assert captured.value.code == code


def test_legacy_generator_is_explicitly_quarantined_not_certified(
    tmp_path: Path,
    capsys: pytest.CaptureFixture[str],
) -> None:
    report = legacy_generator_status()

    assert report.status == "QUARANTINED"
    assert not report.rust_mirror_repaired
    assert not report.behavioral_parity_claimed
    assert report.authority_effect is None
    assert not report.creates_execution_authority

    with pytest.raises(RustSurfaceSyncRefusal) as captured:
        sync_crate(tmp_path, tmp_path, "omega_epk")
    assert captured.value.code == "LEGACY_GENERATOR_QUARANTINED"
    assert list(tmp_path.iterdir()) == []

    exit_code = main(["--check"])
    payload = json.loads(capsys.readouterr().out)
    assert exit_code == 2
    assert payload == report.to_dict()


def test_runtime_relocations_cannot_recreate_deleted_contract_package() -> None:
    destinations = validate_runtime_relocations()

    assert destinations == (
        PurePosixPath("omega_runtimes/contracts/__init__.py"),
        PurePosixPath("omega_runtimes/contracts/subsystem.py"),
    )
    assert resolve_python_destination(
        "omega_contracts", "runtime/mod.rs"
    ) == PurePosixPath("omega_runtimes/contracts/__init__.py")

    with pytest.raises(TypeError):
        PYTHON_RELOCATIONS[("omega_contracts", "lib.rs")] = PurePosixPath(  # type: ignore[index]
            "omega_contracts/__init__.py"
        )

    with pytest.raises(RustSurfaceSyncRefusal) as captured:
        validate_runtime_relocations(
            {
                ("omega_contracts", "lib.rs"): PurePosixPath(
                    "omega_contracts/__init__.py"
                )
            }
        )
    assert captured.value.code == "DELETED_CONTRACT_DESTINATION"
