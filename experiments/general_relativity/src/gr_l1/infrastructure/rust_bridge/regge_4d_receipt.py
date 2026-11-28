"""Exact-rational parser, live runner, and parity verifier for Rust regge_4d receipts.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
import math
import os
import shutil
import subprocess
from fractions import Fraction
from pathlib import Path
from typing import Any

import numpy as np

from gr_l1.domain.geometry.simplex import cayley_menger_volume_sq
from gr_l1.domain.ports import OrthogonalPentatopeCheck, Regge4DReceipt
from gr_l1.domain.result import DomainError, Err, Ok, Result

_TEAMWORK_TMP_ANCHOR = Path(
    r"C:\Users\a343o\.gemini\antigravity\scratch\teamwork_tmp"
)


def _parse_rational(value: Any, field_name: str) -> Fraction:
    if isinstance(value, (bool, float)) or not isinstance(value, (int, str)):
        raise ValueError(f"{field_name} must be exact integer or rational string")
    return Fraction(value)


def _require_exact_bool(value: Any, field_name: str) -> bool:
    if type(value) is not bool:
        raise ValueError(f"{field_name} must be an exact boolean")
    return value


def _require_exact_int(value: Any, field_name: str) -> int:
    if type(value) is not int:
        raise ValueError(f"{field_name} must be an exact integer")
    return value


def _require_exact_str(value: Any, field_name: str) -> str:
    if type(value) is not str:
        raise ValueError(f"{field_name} must be an exact string")
    return value


def _require_mapping(value: Any, field_name: str) -> dict[str, Any]:
    if not isinstance(value, dict):
        raise ValueError(f"{field_name} must be a JSON object")
    return value


def find_repo_root(start: Path | None = None) -> Path | None:
    """Locate repository/worktree root containing code/rust/Cargo.toml."""
    anchor = (Path(__file__).resolve() if start is None else start.resolve())
    for parent in (anchor, *anchor.parents):
        if (parent / "code" / "rust" / "Cargo.toml").is_file():
            return parent
    return None


def default_cargo_manifest_path(repo_root: Path | None = None) -> Path | None:
    """Return path to code/rust/Cargo.toml if discoverable."""
    root = find_repo_root() if repo_root is None else repo_root
    if root is None:
        return None
    manifest = root / "code" / "rust" / "Cargo.toml"
    return manifest if manifest.is_file() else None


def resolve_rust_binary(binary_name: str, repo_root: Path | None = None) -> Path | None:
    """Resolve prebuilt debug binary in worktree or shared main-checkout gitdir."""
    root = find_repo_root() if repo_root is None else repo_root
    if root is None:
        return None
    exe_name = f"{binary_name}.exe" if os.name == "nt" else binary_name
    rel = Path("code") / "rust" / "target" / "debug" / exe_name
    direct = root / rel
    if direct.is_file():
        return direct
    git_marker = root / ".git"
    if git_marker.is_file():
        raw = git_marker.read_text(encoding="utf-8", errors="ignore").strip()
        if raw.lower().startswith("gitdir:"):
            gitdir = Path(raw.split(":", 1)[1].strip())
            if not gitdir.is_absolute():
                gitdir = (root / gitdir).resolve()
            if gitdir.parent.name == "worktrees" and gitdir.parents[1].name == ".git":
                shared = gitdir.parents[2] / rel
                if shared.is_file():
                    return shared
    return None


def resolve_isolated_temp_dir(
    temp_dir: Path | None = None,
    repo_root: Path | None = None,
) -> Path:
    """Choose isolated scratch TEMP/TMP directory outside system /tmp."""
    if temp_dir is not None:
        chosen = temp_dir
    elif _TEAMWORK_TMP_ANCHOR.parent.is_dir():
        chosen = _TEAMWORK_TMP_ANCHOR / "m3_rust_bridge"
    elif repo_root is not None:
        chosen = repo_root / ".pytest_tmp" / "m3_rust_bridge"
    else:
        chosen = Path.cwd() / ".pytest_tmp" / "m3_rust_bridge"
    chosen.mkdir(parents=True, exist_ok=True)
    return chosen


def build_rust_clean_env(
    temp_dir: Path | None = None,
    repo_root: Path | None = None,
) -> dict[str, str]:
    """Build UTF-8 clean subprocess environment with isolated TEMP/TMP."""
    env = os.environ.copy()
    env["PYTHONUTF8"] = "1"
    env["PYTHONIOENCODING"] = "utf-8"
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    isolated = resolve_isolated_temp_dir(temp_dir=temp_dir, repo_root=repo_root)
    env["TEMP"] = str(isolated)
    env["TMP"] = str(isolated)
    return env


def _verify_closed_s4_invariants(receipt: Regge4DReceipt) -> DomainError | None:
    if receipt.closed_s4_euler_characteristic != 2:
        return DomainError("CLOSED_S4_INVARIANT_VIOLATION", "closed_s4 failed chi==2")
    if not (
        receipt.closed_s4_closure
        and receipt.closed_s4_nondegenerate
        and receipt.closed_s4_simple
    ):
        return DomainError(
            "CLOSED_S4_INVARIANT_VIOLATION",
            "closed_s4 failed closure/nondegenerate/simple checks",
        )
    if receipt.closed_s4_vertices < 6 or receipt.closed_s4_pentatopes < 6:
        return DomainError(
            "CLOSED_S4_INVARIANT_VIOLATION",
            "closed_s4 requires >= 6 vertices and >= 6 pentatopes for a closed 4-sphere",
        )
    if receipt.closed_s4_pentatopes > math.comb(receipt.closed_s4_vertices, 5):
        return DomainError(
            "CLOSED_S4_INVARIANT_VIOLATION",
            "closed_s4 pentatope count exceeds simplicial vertex combination bound C(V, 5)",
        )
    return None


def _verify_refinement_and_top_level(receipt: Regge4DReceipt) -> DomainError | None:
    if (
        receipt.refinement_children <= 0
        or not receipt.refinement_volume_conserved
        or not receipt.refinement_defect_bound_holds
        or receipt.refinement_flat_proxy != 0
    ):
        return DomainError(
            "REFINEMENT_INVARIANT_VIOLATION",
            "refinement failed child count, volume_conserved, defect_bound_holds, or flat_proxy==0",
        )
    if not (
        receipt.holonomy_identity
        and receipt.manufactured_bound_accepts
        and receipt.manufactured_bound_rejects
    ):
        return DomainError(
            "TOP_LEVEL_CHECK_VIOLATION",
            "receipt reported failed holonomy_identity or manufactured_bound check",
        )
    return None


def _verify_receipt_invariants(receipt: Regge4DReceipt) -> Result[Regge4DReceipt, DomainError]:
    if receipt.flat_einstein_hilbert != 0:
        return Err(
            DomainError(
                "FLAT_ACTION_NONZERO",
                f"flat_einstein_hilbert={receipt.flat_einstein_hilbert} != 0",
            ),
            refusal=True,
        )
    ortho = receipt.orthogonal_pentatope
    if ortho.signed_volume <= 0:
        return Err(
            DomainError("NONPOSITIVE_VOLUME", f"signed_volume={ortho.signed_volume} <= 0"),
            refusal=True,
        )
    if ortho.signed_volume * ortho.signed_volume != ortho.volume_squared:
        return Err(
            DomainError(
                "VOLUME_SQUARE_MISMATCH",
                f"{ortho.signed_volume}^2 != {ortho.volume_squared}",
            ),
            refusal=True,
        )
    if (
        ortho.euler_characteristic != 1
        or not ortho.closure
        or not ortho.nondegenerate
        or not ortho.simple
    ):
        return Err(
            DomainError(
                "PENTATOPE_INVARIANT_VIOLATION",
                "orthogonal_pentatope failed euler_characteristic==1 or topology checks",
            ),
            refusal=True,
        )
    s4_err = _verify_closed_s4_invariants(receipt)
    if s4_err is not None:
        return Err(s4_err, refusal=True)
    ref_err = _verify_refinement_and_top_level(receipt)
    if ref_err is not None:
        return Err(ref_err, refusal=True)
    return Ok(receipt)


def _build_receipt_from_mapping(
    raw: dict[str, Any],
    source_mode: str,
) -> Result[Regge4DReceipt, DomainError]:
    authority_effect = _require_exact_str(raw["authority_effect"], "authority_effect")
    scalar = _require_exact_str(raw["scalar"], "scalar")
    float_arithmetic = _require_exact_bool(raw["float_arithmetic"], "float_arithmetic")
    if authority_effect != "None":
        return Err(
            DomainError("AUTHORITY_EFFECT_VIOLATION", "authority_effect must be 'None'"),
            refusal=True,
        )
    if float_arithmetic is not False or scalar != "BigRational":
        return Err(
            DomainError("EXACTNESS_VIOLATION", "Receipt must use BigRational without floats"),
            refusal=True,
        )
    flat_eh = _parse_rational(raw["flat_einstein_hilbert"], "flat_einstein_hilbert")
    ortho = _require_mapping(raw["orthogonal_pentatope"], "orthogonal_pentatope")
    ortho_check = OrthogonalPentatopeCheck(
        signed_volume=_parse_rational(ortho["signed_volume"], "signed_volume"),
        volume_squared=_parse_rational(ortho["volume_squared"], "volume_squared"),
        euler_characteristic=_require_exact_int(
            ortho["euler_characteristic"], "orthogonal_pentatope.euler_characteristic"
        ),
        closure=_require_exact_bool(ortho["closure"], "orthogonal_pentatope.closure"),
        nondegenerate=_require_exact_bool(
            ortho["nondegenerate"], "orthogonal_pentatope.nondegenerate"
        ),
        simple=_require_exact_bool(ortho["simple"], "orthogonal_pentatope.simple"),
    )
    closed_s4 = _require_mapping(raw["closed_s4"], "closed_s4")
    refinement = _require_mapping(raw["refinement"], "refinement")
    return Ok(
        Regge4DReceipt(
            authority_effect=authority_effect,
            scalar=scalar,
            float_arithmetic=float_arithmetic,
            flat_einstein_hilbert=flat_eh,
            orthogonal_pentatope=ortho_check,
            closed_s4_euler_characteristic=_require_exact_int(
                closed_s4["euler_characteristic"], "closed_s4.euler_characteristic"
            ),
            closed_s4_pentatopes=_require_exact_int(
                closed_s4["pentatopes"], "closed_s4.pentatopes"
            ),
            closed_s4_vertices=_require_exact_int(closed_s4["vertices"], "closed_s4.vertices"),
            closed_s4_closure=_require_exact_bool(closed_s4["closure"], "closed_s4.closure"),
            closed_s4_nondegenerate=_require_exact_bool(
                closed_s4["nondegenerate"], "closed_s4.nondegenerate"
            ),
            closed_s4_simple=_require_exact_bool(closed_s4["simple"], "closed_s4.simple"),
            refinement_children=_require_exact_int(
                refinement["children"], "refinement.children"
            ),
            refinement_volume_conserved=_require_exact_bool(
                refinement["volume_conserved"], "refinement.volume_conserved"
            ),
            refinement_defect_bound_holds=_require_exact_bool(
                refinement["defect_bound_holds"], "refinement.defect_bound_holds"
            ),
            refinement_flat_proxy=_parse_rational(
                refinement["flat_proxy"], "refinement.flat_proxy"
            ),
            holonomy_identity=_require_exact_bool(raw["holonomy_identity"], "holonomy_identity"),
            manufactured_bound_accepts=_require_exact_bool(
                raw["manufactured_bound_accepts"], "manufactured_bound_accepts"
            ),
            manufactured_bound_rejects=_require_exact_bool(
                raw["manufactured_bound_rejects"], "manufactured_bound_rejects"
            ),
            classical_regge_action=_require_exact_str(
                raw["classical_regge_action"], "classical_regge_action"
            ),
            source_mode=source_mode,
        )
    )


def parse_and_verify_regge_4d_json(
    raw_text: str,
    source_mode: str = "fixture",
) -> Result[Regge4DReceipt, DomainError]:
    """Parse raw regge_4d JSON and verify exact BigRational invariants (fail-closed)."""
    if not isinstance(raw_text, str) or not raw_text.strip():
        return Err(
            DomainError("MALFORMED_RECEIPT", "Empty regge_4d JSON payload"),
            refusal=True,
        )
    try:
        raw = _require_mapping(json.loads(raw_text), "root")
        built = _build_receipt_from_mapping(raw, source_mode=source_mode)
    except (KeyError, TypeError, ValueError, ZeroDivisionError, json.JSONDecodeError) as exc:
        return Err(
            DomainError("MALFORMED_RECEIPT", f"Invalid regge_4d receipt: {exc}"),
            refusal=True,
        )
    if isinstance(built, Err):
        return built
    verified = _verify_receipt_invariants(built.value)
    if isinstance(verified, Err):
        return verified
    parity_res = verify_orthogonal_pentatope_parity(verified.value)
    if isinstance(parity_res, Err):
        return parity_res
    return verified


def default_regge_4d_receipt_path() -> Path:
    """Locate code/rust/sciences/physics/.../regge_4d_receipt.json."""
    rel_candidates = (
        Path("code")
        / "rust"
        / "sciences"
        / "physics"
        / "relativity"
        / "general_relativity"
        / "fixtures"
        / "regge_4d_receipt.json",
        Path("code")
        / "rust"
        / "src"
        / "sciences"
        / "physics"
        / "relativity"
        / "general_relativity"
        / "fixtures"
        / "regge_4d_receipt.json",
    )
    resolved = Path(__file__).resolve()
    for parent in resolved.parents:
        for rel_fixture in rel_candidates:
            candidate = parent / rel_fixture
            if candidate.is_file():
                return candidate
    return resolved.parents[6] / rel_candidates[0]


def load_and_verify_regge_4d_receipt(
    receipt_path: Path | None = None,
) -> Result[Regge4DReceipt, DomainError]:
    """Load regge_4d_receipt.json and check exact BigRational invariants (fail-closed)."""
    target = default_regge_4d_receipt_path() if receipt_path is None else receipt_path
    if not target.is_file():
        return Err(
            DomainError("MISSING_RECEIPT", f"Receipt not found: {target}"),
            refusal=True,
        )
    raw_text = target.read_text(encoding="utf-8")
    return parse_and_verify_regge_4d_json(raw_text, source_mode="fixture")


def _resolve_regge_4d_command(
    cargo_manifest: Path | None,
    prefer_prebuilt: bool,
    allow_cargo_run: bool,
) -> Result[tuple[list[str], Path, str], DomainError]:
    root = cargo_manifest.resolve().parents[2] if cargo_manifest is not None else find_repo_root()
    if root is None:
        return Err(
            DomainError("MISSING_CARGO_MANIFEST", "Could not locate code/rust/Cargo.toml"),
            refusal=True,
        )
    manifest = (root / "code" / "rust" / "Cargo.toml") if cargo_manifest is None else cargo_manifest
    if prefer_prebuilt:
        binary = resolve_rust_binary("regge_4d", repo_root=root)
        if binary is not None:
            return Ok(([str(binary)], root, "prebuilt_bin"))
    if not allow_cargo_run:
        return Err(
            DomainError("RUST_BINARY_UNAVAILABLE", "Prebuilt regge_4d binary not found"),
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
        "omega_general_relativity",
        "--bin",
        "regge_4d",
    ]
    return Ok((cmd, root, "cargo_run"))


def run_live_regge_4d_receipt(
    cargo_manifest: Path | None = None,
    temp_dir: Path | None = None,
    *,
    prefer_prebuilt: bool = True,
    allow_cargo_run: bool = True,
    timeout: float = 180.0,
) -> Result[Regge4DReceipt, DomainError]:
    """Execute omega_general_relativity --bin regge_4d and verify stdout receipt."""
    cmd_res = _resolve_regge_4d_command(cargo_manifest, prefer_prebuilt, allow_cargo_run)
    if isinstance(cmd_res, Err):
        return cmd_res
    cmd, root, source_mode = cmd_res.value
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(root),
            env=build_rust_clean_env(temp_dir=temp_dir, repo_root=root),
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
            DomainError("RUST_EXECUTION_FAILED", f"regge_4d subprocess failed: {exc}"),
            refusal=True,
        )
    if proc.returncode != 0:
        detail = (proc.stderr or proc.stdout).strip()[:400]
        return Err(
            DomainError(
                "RUST_EXECUTION_FAILED",
                f"regge_4d exited {proc.returncode}: {detail}",
            ),
            refusal=True,
        )
    return parse_and_verify_regge_4d_json(proc.stdout, source_mode=source_mode)


class RustRegge4DBridge:
    """Adapter implementing Regge4DExecutionPort via live binary or offline cargo run."""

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
        prefer_prebuilt: bool = True,
        allow_cargo_run: bool = True,
    ) -> Result[Regge4DReceipt, DomainError]:
        return run_live_regge_4d_receipt(
            cargo_manifest=self._cargo_manifest,
            temp_dir=self._temp_dir,
            prefer_prebuilt=prefer_prebuilt,
            allow_cargo_run=allow_cargo_run,
            timeout=self._timeout,
        )


def _exact_det_q(matrix: list[list[Fraction]]) -> Fraction:
    """Exact Gaussian elimination determinant over Q (Fraction)."""
    n = len(matrix)
    work = [[Fraction(val) for val in row] for row in matrix]
    det = Fraction(1)
    for col in range(n):
        pivot_row = next((r for r in range(col, n) if work[r][col] != 0), None)
        if pivot_row is None:
            return Fraction(0)
        if pivot_row != col:
            work[col], work[pivot_row] = work[pivot_row], work[col]
            det = -det
        pivot = work[col][col]
        det *= pivot
        for r in range(col + 1, n):
            factor = work[r][col] / pivot
            if factor != 0:
                for c in range(col, n):
                    work[r][c] -= factor * work[col][c]
    return det


def _exact_unit_orthogonal_pentatope_vol_sq() -> Fraction:
    """Exact Fraction Cayley-Menger V^2 for the unit orthogonal 4-simplex."""
    coords = (
        (Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(0), Fraction(1)),
    )
    cm = [[Fraction(0) for _ in range(6)] for _ in range(6)]
    for i in range(5):
        cm[0][i + 1] = Fraction(1)
        cm[i + 1][0] = Fraction(1)
        for j in range(5):
            cm[i + 1][j + 1] = sum(
                ((coords[i][k] - coords[j][k]) ** 2 for k in range(4)),
                Fraction(0),
            )
    det_cm = _exact_det_q(cm)
    return Fraction(-1, (2**4) * (math.factorial(4) ** 2)) * det_cm


def verify_orthogonal_pentatope_parity(
    receipt: Regge4DReceipt,
    tol: float = 1e-12,
) -> Result[Fraction, DomainError]:
    """Compare exact Fraction Cayley-Menger V^2 on the unit orthogonal 4-simplex against Rust."""
    exact_vol_sq = _exact_unit_orthogonal_pentatope_vol_sq()
    if exact_vol_sq != receipt.orthogonal_pentatope.volume_squared:
        return Err(
            DomainError(
                "PARITY_MISMATCH",
                f"Python Fraction V^2={exact_vol_sq} != "
                f"Rust V^2={receipt.orthogonal_pentatope.volume_squared}",
            ),
            refusal=True,
        )
    coords = np.vstack([np.zeros((1, 4), dtype=float), np.eye(4, dtype=float)])
    diffs = coords[:, np.newaxis, :] - coords[np.newaxis, :, :]
    sq_dists = np.sum(diffs * diffs, axis=-1)
    py_float_vol_sq = cayley_menger_volume_sq(sq_dists)
    if abs(py_float_vol_sq - float(exact_vol_sq)) > tol:
        return Err(
            DomainError(
                "PARITY_MISMATCH",
                f"Float Cayley-Menger V^2={py_float_vol_sq} != Fraction V^2={exact_vol_sq}",
            ),
            refusal=True,
        )
    return Ok(exact_vol_sq)


__all__ = [
    "OrthogonalPentatopeCheck",
    "Regge4DReceipt",
    "RustRegge4DBridge",
    "build_rust_clean_env",
    "default_cargo_manifest_path",
    "default_regge_4d_receipt_path",
    "find_repo_root",
    "load_and_verify_regge_4d_receipt",
    "parse_and_verify_regge_4d_json",
    "resolve_isolated_temp_dir",
    "resolve_rust_binary",
    "run_live_regge_4d_receipt",
    "verify_orthogonal_pentatope_parity",
]
