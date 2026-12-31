"""Live subprocess bridge and receipt parsers for GR-relevant Rust physics crates.

Covers omega_general_relativity, tfqm_ravera_dfm (with TFQ-1137 kept OPEN),
and prebuilt/fail-closed engine_quantum_physics finite_cli --qm122.
AuthorityEffect: None.
"""

from __future__ import annotations

import json
import re
import shutil
import subprocess
from collections.abc import Sequence
from fractions import Fraction
from pathlib import Path
from typing import Any

from gr_l1.domain.ports import (
    RaveraDfmPillar9Receipt,
    Regge4DReceipt,
    RustCommandReceipt,
    SimplicialDynamicsReceipt,
)
from gr_l1.domain.result import DomainError, Err, Ok, Result
from gr_l1.infrastructure.rust_bridge.regge_4d_receipt import (
    _parse_rational,
    _require_exact_bool,
    _require_exact_int,
    _require_exact_str,
    _require_mapping,
    build_rust_clean_env,
    find_repo_root,
    resolve_rust_binary,
    run_live_regge_4d_receipt,
)

_TEST_SUMMARY_RE = re.compile(r"test result:\s+\w+\.\s+(\d+)\s+passed;\s+(\d+)\s+failed;")

_PILLAR9_BOOL_KEYS: tuple[str, ...] = (
    "boost_preserves_minkowski_metric",
    "boost_velocity_addition_group_law_holds",
    "induced_spacetime_metric_lorentz_invariant",
    "dressed_levi_civita_connection_lorentz_invariant",
    "dressed_connection_metric_compatible",
    "artificial_hinge_holonomy_is_identity",
    "substantial_hinge_dressed_trace_matches_spin_trace",
    "discrete_bianchi_identity_holds_around_3cell",
)

_QM122_GRAVITY_CHECK_KEYS: tuple[str, ...] = (
    "global_force_zero",
    "global_torque_zero",
    "four_dimensional_conservation",
    "angular_momentum_conservation",
    "regge_boundary_nilpotency",
    "four_dimensional_tetrad",
    "connections_isometric",
    "boundary_area_preserved",
    "master_nonnegative",
    "scalar_anomaly_definition",
    "evolution_isometric",
    "frozen_boundary_connections_preserved",
)


# Crates outside the paper's own workspace, relative to the repository root.
_EXTERNAL_MANIFESTS: dict[str, Path] = {
    "tfqm_ravera_dfm": Path("src/physics/quantum_physics/field_theory/dressing_field_method")
    / "Cargo.toml",
}


def _default_manifest(package: str, root: Path) -> Path:
    """The paper's crate, or the package's own manifest elsewhere in the repository."""
    rel = _EXTERNAL_MANIFESTS.get(package)
    if rel is not None:
        for parent in Path(__file__).resolve().parents:
            if (parent / rel).is_file():
                return parent / rel
    return root / "code" / "rust" / "Cargo.toml"


def default_ravera_dfm_dossier_path() -> Path:
    """Locate dag/derivations/evidence/ravera_dfm/dossier.json."""
    rel = Path("dag") / "derivations" / "evidence" / "ravera_dfm" / "dossier.json"
    resolved = Path(__file__).resolve()
    for parent in resolved.parents:
        candidate = parent / rel
        if candidate.is_file():
            return candidate
    return resolved.parents[8] / rel


def _build_ravera_dfm_receipt(
    raw: dict[str, Any],
    source_mode: str,
) -> Result[RaveraDfmPillar9Receipt, DomainError]:
    all_pass = _require_exact_bool(raw["all_nine_pillars_pass"], "all_nine_pillars_pass")
    p9 = _require_mapping(
        raw["pillar9_cartan_regge_lorentz_tetrad_dfm"],
        "pillar9_cartan_regge_lorentz_tetrad_dfm",
    )
    flags = {k: _require_exact_bool(p9[k], f"pillar9.{k}") for k in _PILLAR9_BOOL_KEYS}
    plane_tr = _parse_rational(
        p9["substantial_hinge_boost_plane_trace"],
        "pillar9.substantial_hinge_boost_plane_trace",
    )
    holo_tr = _parse_rational(
        p9["substantial_hinge_holonomy_trace"],
        "pillar9.substantial_hinge_holonomy_trace",
    )
    if not all_pass or not all(flags.values()):
        return Err(
            DomainError(
                "RAVERA_DFM_INVARIANT_VIOLATION",
                "Ravera DFM dossier reported failed pillar or boolean invariant",
            ),
            refusal=True,
        )
    if plane_tr != Fraction(10, 3) or holo_tr != Fraction(16, 3):
        return Err(
            DomainError(
                "RAVERA_DFM_INVARIANT_VIOLATION",
                f"Unexpected traces: plane={plane_tr}, holonomy={holo_tr}",
            ),
            refusal=True,
        )
    return Ok(
        RaveraDfmPillar9Receipt(
            all_nine_pillars_pass=all_pass,
            boost_preserves_minkowski_metric=flags["boost_preserves_minkowski_metric"],
            boost_velocity_addition_group_law_holds=flags[
                "boost_velocity_addition_group_law_holds"
            ],
            induced_spacetime_metric_lorentz_invariant=flags[
                "induced_spacetime_metric_lorentz_invariant"
            ],
            dressed_levi_civita_connection_lorentz_invariant=flags[
                "dressed_levi_civita_connection_lorentz_invariant"
            ],
            dressed_connection_metric_compatible=flags["dressed_connection_metric_compatible"],
            artificial_hinge_holonomy_is_identity=flags["artificial_hinge_holonomy_is_identity"],
            substantial_hinge_boost_plane_trace=plane_tr,
            substantial_hinge_holonomy_trace=holo_tr,
            substantial_hinge_dressed_trace_matches_spin_trace=flags[
                "substantial_hinge_dressed_trace_matches_spin_trace"
            ],
            discrete_bianchi_identity_holds_around_3cell=flags[
                "discrete_bianchi_identity_holds_around_3cell"
            ],
            tfq_1137_status="OPEN",
            tfq_1137_open=True,
            source_mode=source_mode,
        )
    )


def parse_and_verify_ravera_dfm_json(
    raw_text: str,
    source_mode: str = "fixture",
) -> Result[RaveraDfmPillar9Receipt, DomainError]:
    """Parse ravera_dfm JSON and verify Pillar 9 exact rationals (TFQ-1137 kept OPEN)."""
    if not isinstance(raw_text, str) or not raw_text.strip():
        return Err(
            DomainError("MALFORMED_RECEIPT", "Empty ravera_dfm JSON payload"),
            refusal=True,
        )
    try:
        raw = _require_mapping(json.loads(raw_text), "root")
        return _build_ravera_dfm_receipt(raw, source_mode=source_mode)
    except (KeyError, TypeError, ValueError, ZeroDivisionError, json.JSONDecodeError) as exc:
        return Err(
            DomainError("MALFORMED_RECEIPT", f"Invalid ravera_dfm receipt: {exc}"),
            refusal=True,
        )


def load_ravera_dfm_dossier_pillar9(
    dossier_path: Path | None = None,
) -> Result[RaveraDfmPillar9Receipt, DomainError]:
    """Load dag/derivations/evidence/ravera_dfm/dossier.json and verify Pillar 9."""
    target = default_ravera_dfm_dossier_path() if dossier_path is None else dossier_path
    if not target.is_file():
        return Err(
            DomainError("MISSING_RECEIPT", f"Ravera DFM dossier not found: {target}"),
            refusal=True,
        )
    return parse_and_verify_ravera_dfm_json(
        target.read_text(encoding="utf-8"),
        source_mode="fixture",
    )


def _resolve_package_binary_command(
    package: str,
    binary_name: str,
    extra_args: Sequence[str],
    cargo_manifest: Path | None,
    prefer_prebuilt: bool,
    allow_cargo_run: bool,
) -> Result[tuple[list[str], Path, str, str | None], DomainError]:
    root = cargo_manifest.resolve().parents[2] if cargo_manifest is not None else find_repo_root()
    if root is None:
        return Err(
            DomainError("MISSING_CARGO_MANIFEST", "Could not locate code/rust/Cargo.toml"),
            refusal=True,
        )
    manifest = _default_manifest(package, root) if cargo_manifest is None else cargo_manifest
    if prefer_prebuilt:
        binary = resolve_rust_binary(binary_name, repo_root=root)
        if binary is not None:
            return Ok(([str(binary), *extra_args], root, "prebuilt_bin", str(binary)))
    if not allow_cargo_run:
        return Err(
            DomainError(
                "RUST_CRATE_COMPILE_BLOCKED",
                f"Prebuilt {binary_name} unavailable and cargo build/run disallowed",
            ),
            refusal=True,
        )
    if not manifest.is_file():
        return Err(
            DomainError("MISSING_CARGO_MANIFEST", f"Cargo manifest not found: {manifest}"),
            refusal=True,
        )
    cargo_exe = shutil.which("cargo")
    if not cargo_exe:
        return Err(
            DomainError("CARGO_UNAVAILABLE", "cargo executable not found on PATH"),
            refusal=True,
        )
    cmd = [
        cargo_exe,
        "run",
        "--offline",
        "--locked",
        "--manifest-path",
        str(manifest),
        "-p",
        package,
        "--bin",
        binary_name,
    ]
    if extra_args:
        cmd.extend(["--", *extra_args])
    return Ok((cmd, root, "cargo_run", None))


def _run_subprocess(
    cmd: Sequence[str],
    cwd: Path,
    temp_dir: Path | None,
    timeout: float,
) -> Result[subprocess.CompletedProcess[str], DomainError]:
    try:
        proc = subprocess.run(
            list(cmd),
            cwd=str(cwd),
            env=build_rust_clean_env(temp_dir=temp_dir, repo_root=cwd),
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout,
            check=False,
        )
    except (OSError, subprocess.TimeoutExpired) as exc:
        return Err(
            DomainError("RUST_EXECUTION_FAILED", f"Rust subprocess failed: {exc}"),
            refusal=True,
        )
    return Ok(proc)


def _is_compile_failure(proc: subprocess.CompletedProcess[str]) -> bool:
    combined = f"{proc.stderr}\n{proc.stdout}"
    return "error[E" in combined or "could not compile" in combined


def run_live_ravera_dfm_pillar9(
    cargo_manifest: Path | None = None,
    temp_dir: Path | None = None,
    *,
    prefer_prebuilt: bool = False,
    allow_cargo_run: bool = True,
    timeout: float = 180.0,
) -> Result[RaveraDfmPillar9Receipt, DomainError]:
    """Execute tfqm_ravera_dfm --bin ravera_dfm and verify Pillar 9 JSON output."""
    cmd_res = _resolve_package_binary_command(
        package="tfqm_ravera_dfm",
        binary_name="ravera_dfm",
        extra_args=(),
        cargo_manifest=cargo_manifest,
        prefer_prebuilt=prefer_prebuilt,
        allow_cargo_run=allow_cargo_run,
    )
    if isinstance(cmd_res, Err):
        return cmd_res
    cmd, root, source_mode, _ = cmd_res.value
    proc_res = _run_subprocess(cmd, root, temp_dir, timeout)
    if isinstance(proc_res, Err):
        return proc_res
    proc = proc_res.value
    if proc.returncode != 0:
        code = (
            "RUST_CRATE_COMPILE_BLOCKED"
            if _is_compile_failure(proc)
            else "RUST_EXECUTION_FAILED"
        )
        detail = (proc.stderr or proc.stdout).strip()[:400]
        return Err(
            DomainError(code, f"ravera_dfm exited {proc.returncode}: {detail}"),
            refusal=True,
        )
    return parse_and_verify_ravera_dfm_json(proc.stdout, source_mode=source_mode)


def _parse_test_counts(stdout: str) -> tuple[int, int]:
    passed_total = 0
    failed_total = 0
    for match in _TEST_SUMMARY_RE.finditer(stdout):
        passed_total += int(match.group(1))
        failed_total += int(match.group(2))
    return passed_total, failed_total


def run_rust_crate_tests(
    package: str,
    *,
    lib_only: bool = False,
    test_filter: str | None = None,
    cargo_manifest: Path | None = None,
    temp_dir: Path | None = None,
    timeout: float = 180.0,
) -> Result[RustCommandReceipt, DomainError]:
    """Run offline locked cargo test on a single crate and fail closed on compile/test errors."""
    if package == "tfqm_ravera_dfm" and not lib_only:
        return Err(
            DomainError(
                "UPSTREAM_TEST_PATH_BLOCKED",
                "tfqm_ravera_dfm tests/dossier.rs:7 has an upstream path depth defect; "
                "pass lib_only=True",
            ),
            refusal=True,
        )
    root = cargo_manifest.resolve().parents[2] if cargo_manifest is not None else find_repo_root()
    if root is None:
        return Err(
            DomainError("MISSING_CARGO_MANIFEST", "Could not locate code/rust/Cargo.toml"),
            refusal=True,
        )
    manifest = _default_manifest(package, root) if cargo_manifest is None else cargo_manifest
    if not manifest.is_file():
        return Err(
            DomainError("MISSING_CARGO_MANIFEST", f"Cargo manifest not found: {manifest}"),
            refusal=True,
        )
    cargo_exe = shutil.which("cargo")
    if not cargo_exe:
        return Err(
            DomainError("CARGO_UNAVAILABLE", "cargo executable not found on PATH"),
            refusal=True,
        )
    cmd = [
        cargo_exe,
        "test",
        "--offline",
        "--locked",
        "--manifest-path",
        str(manifest),
        "-p",
        package,
    ]
    if lib_only:
        cmd.append("--lib")
    if test_filter:
        cmd.extend(["--", test_filter])
    proc_res = _run_subprocess(cmd, root, temp_dir, timeout)
    if isinstance(proc_res, Err):
        return proc_res
    proc = proc_res.value
    passed, failed = _parse_test_counts(proc.stdout)
    if proc.returncode != 0 or failed > 0:
        code = "RUST_CRATE_COMPILE_BLOCKED" if _is_compile_failure(proc) else "RUST_TEST_FAILED"
        detail = (proc.stderr or proc.stdout).strip()[:400]
        return Err(
            DomainError(code, f"cargo test -p {package} exited {proc.returncode}: {detail}"),
            refusal=True,
        )
    return Ok(
        RustCommandReceipt(
            package=package,
            command=tuple(cmd),
            exit_code=proc.returncode,
            passed_count=passed,
            failed_count=failed,
            stdout_excerpt=proc.stdout.strip()[:400],
        )
    )


def _verify_bianchi_vectors(bianchi: dict[str, Any]) -> Result[None, DomainError]:
    force = bianchi["total_force"]
    torque = bianchi["torque"]
    if not isinstance(force, list) or len(force) != 3:
        return Err(DomainError("MALFORMED_RECEIPT", "bianchi.total_force must have length 3"), True)
    if (
        not isinstance(torque, list)
        or len(torque) != 3
        or any(not isinstance(row, list) or len(row) != 3 for row in torque)
    ):
        return Err(DomainError("MALFORMED_RECEIPT", "bianchi.torque must be a 3×3 matrix"), True)
    if any(_parse_rational(val, "bianchi.total_force") != 0 for val in force):
        return Err(DomainError("BIANCHI_FORCE_NONZERO", "bianchi.total_force must be zero"), True)
    if any(_parse_rational(v, "bianchi.torque") != 0 for row in torque for v in row):
        return Err(
            DomainError("BIANCHI_TORQUE_NONZERO", "bianchi.torque must be identically zero"),
            refusal=True,
        )
    return Ok(None)


def _build_simplicial_receipt(
    raw: dict[str, Any],
    source_mode: str,
) -> Result[SimplicialDynamicsReceipt, DomainError]:
    auth = _require_exact_str(raw["authority_effect"], "authority_effect")
    source_commit = _require_exact_str(raw["source_commit"], "source_commit")
    claim_count = _require_exact_int(raw["claim_count"], "claim_count")
    if auth != "None" or not source_commit or claim_count <= 0:
        return Err(
            DomainError("INVALID_QM122_HEADER", "Invalid authority_effect, commit, or claim_count"),
            refusal=True,
        )
    gravity = _require_mapping(raw["gravity"], "gravity")
    if _require_exact_str(gravity["authority_effect"], "gravity.authority_effect") != "None":
        return Err(
            DomainError("AUTHORITY_EFFECT_VIOLATION", "gravity.authority_effect must be 'None'"),
            refusal=True,
        )
    checks = _require_mapping(gravity["checks"], "gravity.checks")
    parsed_checks = {
        k: _require_exact_bool(checks[k], f"gravity.checks.{k}") for k in _QM122_GRAVITY_CHECK_KEYS
    }
    if not all(parsed_checks.values()):
        return Err(
            DomainError("SIMPLICIAL_GRAV_CHECK_FAILED", "One or more gravity.checks failed"),
            refusal=True,
        )
    bianchi_res = _verify_bianchi_vectors(_require_mapping(gravity["bianchi"], "gravity.bianchi"))
    if isinstance(bianchi_res, Err):
        return bianchi_res
    return Ok(
        SimplicialDynamicsReceipt(
            source_commit=source_commit,
            claim_count=claim_count,
            global_force_zero=parsed_checks["global_force_zero"],
            global_torque_zero=parsed_checks["global_torque_zero"],
            four_dimensional_conservation=parsed_checks["four_dimensional_conservation"],
            angular_momentum_conservation=parsed_checks["angular_momentum_conservation"],
            regge_boundary_nilpotency=parsed_checks["regge_boundary_nilpotency"],
            four_dimensional_tetrad=parsed_checks["four_dimensional_tetrad"],
            connections_isometric=parsed_checks["connections_isometric"],
            boundary_area_preserved=parsed_checks["boundary_area_preserved"],
            master_nonnegative=parsed_checks["master_nonnegative"],
            scalar_anomaly_definition=parsed_checks["scalar_anomaly_definition"],
            evolution_isometric=parsed_checks["evolution_isometric"],
            source_mode=source_mode,
        )
    )


def parse_and_verify_finite_cli_qm122_json(
    raw_text: str,
    source_mode: str = "prebuilt_bin",
) -> Result[SimplicialDynamicsReceipt, DomainError]:
    """Parse finite_cli --qm122 JSON output and verify gravity checks."""
    if not isinstance(raw_text, str) or not raw_text.strip():
        return Err(
            DomainError("MALFORMED_RECEIPT", "Empty finite_cli --qm122 JSON payload"),
            refusal=True,
        )
    try:
        raw = _require_mapping(json.loads(raw_text), "root")
        return _build_simplicial_receipt(raw, source_mode=source_mode)
    except (KeyError, TypeError, ValueError, ZeroDivisionError, json.JSONDecodeError) as exc:
        return Err(
            DomainError("MALFORMED_RECEIPT", f"Invalid finite_cli --qm122 receipt: {exc}"),
            refusal=True,
        )


def run_live_finite_cli_qm122(
    cargo_manifest: Path | None = None,
    temp_dir: Path | None = None,
    *,
    prefer_prebuilt: bool = False,
    allow_cargo_build: bool = False,
    timeout: float = 180.0,
) -> Result[SimplicialDynamicsReceipt, DomainError]:
    """Execute finite_cli --qm122 via prebuilt binary or fail closed on compile break."""
    cmd_res = _resolve_package_binary_command(
        package="engine_quantum_physics",
        binary_name="finite_cli",
        extra_args=("--qm122",),
        cargo_manifest=cargo_manifest,
        prefer_prebuilt=prefer_prebuilt,
        allow_cargo_run=allow_cargo_build,
    )
    if isinstance(cmd_res, Err):
        return cmd_res
    cmd, root, source_mode, _ = cmd_res.value
    proc_res = _run_subprocess(cmd, root, temp_dir, timeout)
    if isinstance(proc_res, Err):
        return proc_res
    proc = proc_res.value
    if proc.returncode != 0:
        code = (
            "RUST_CRATE_COMPILE_BLOCKED"
            if _is_compile_failure(proc)
            else "RUST_EXECUTION_FAILED"
        )
        detail = (proc.stderr or proc.stdout).strip()[:400]
        return Err(
            DomainError(code, f"finite_cli --qm122 exited {proc.returncode}: {detail}"),
            refusal=True,
        )
    return parse_and_verify_finite_cli_qm122_json(proc.stdout, source_mode=source_mode)


class RustPhysicsCratesBridge:
    """Composite adapter implementing PhysicsCratesBridgePort."""

    def __init__(
        self,
        *,
        cargo_manifest: Path | None = None,
        temp_dir: Path | None = None,
        timeout: float = 180.0,
    ) -> None:
        self._cargo_manifest = cargo_manifest
        self._temp_dir = temp_dir
        self._timeout = timeout

    def execute_regge_4d(
        self,
        *,
        prefer_prebuilt: bool = False,
        allow_cargo_run: bool = True,
    ) -> Result[Regge4DReceipt, DomainError]:
        return run_live_regge_4d_receipt(
            cargo_manifest=self._cargo_manifest,
            temp_dir=self._temp_dir,
            prefer_prebuilt=prefer_prebuilt,
            allow_cargo_run=allow_cargo_run,
            timeout=self._timeout,
        )

    def execute_ravera_dfm(
        self,
        *,
        prefer_prebuilt: bool = False,
        allow_cargo_run: bool = True,
    ) -> Result[RaveraDfmPillar9Receipt, DomainError]:
        return run_live_ravera_dfm_pillar9(
            cargo_manifest=self._cargo_manifest,
            temp_dir=self._temp_dir,
            prefer_prebuilt=prefer_prebuilt,
            allow_cargo_run=allow_cargo_run,
            timeout=self._timeout,
        )

    def run_omega_gr_tests(self) -> Result[RustCommandReceipt, DomainError]:
        return run_rust_crate_tests(
            "omega_general_relativity",
            cargo_manifest=self._cargo_manifest,
            temp_dir=self._temp_dir,
            timeout=self._timeout,
        )

    def run_ravera_dfm_lib_tests(self) -> Result[RustCommandReceipt, DomainError]:
        return run_rust_crate_tests(
            "tfqm_ravera_dfm",
            lib_only=True,
            cargo_manifest=self._cargo_manifest,
            temp_dir=self._temp_dir,
            timeout=self._timeout,
        )

    def run_finite_cli_qm122(
        self,
        *,
        prefer_prebuilt: bool = False,
        allow_cargo_build: bool = False,
    ) -> Result[SimplicialDynamicsReceipt, DomainError]:
        return run_live_finite_cli_qm122(
            cargo_manifest=self._cargo_manifest,
            temp_dir=self._temp_dir,
            prefer_prebuilt=prefer_prebuilt,
            allow_cargo_build=allow_cargo_build,
            timeout=self._timeout,
        )


__all__ = [
    "RustPhysicsCratesBridge",
    "default_ravera_dfm_dossier_path",
    "load_ravera_dfm_dossier_pillar9",
    "parse_and_verify_finite_cli_qm122_json",
    "parse_and_verify_ravera_dfm_json",
    "run_live_finite_cli_qm122",
    "run_live_ravera_dfm_pillar9",
    "run_rust_crate_tests",
]
