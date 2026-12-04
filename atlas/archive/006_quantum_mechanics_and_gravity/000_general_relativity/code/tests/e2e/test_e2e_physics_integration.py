"""Opaque-box 4-Tier E2E test suite for GR Physics Source Integration.

Derived from ``ORIGINAL_REQUEST.md``, ``PROJECT.md``, ``TEST_INFRA.md``, and
``SOURCE_TRIAGE_2026-11-28.md``. Covers F1..F5 across Tiers 1..4 (65 tests)
with fail-loud ``e2e.require_public_api`` / ``e2e.require_module_any`` checks.
AuthorityEffect: None.
"""

from __future__ import annotations

import json
import re
import subprocess
import tomllib
from fractions import Fraction
from pathlib import Path
from typing import Any

import pytest

from gr_l1.application.pipelines import PresheafOverlapMap, extract_simplicial_d0_and_overlap
from gr_l1.application.regge.rust_parity import (
    verify_cartan_regge_dfm_parity,
    verify_default_spin_structure_parity_witnesses,
    verify_lorentz_boost_and_gram_excess_parity,
    verify_regge_4d_domain_parity,
    verify_regge_deficit_holonomy_and_simplicial_parity,
    verify_spin_structure_obstruction_parity,
)
from gr_l1.domain.ports import RaveraDfmPillar9Receipt, Regge4DReceipt
from gr_l1.domain.regge.lorentz_norm import lorentz_boost_matrix
from gr_l1.infrastructure.rust_bridge.physics_crates_bridge import (
    run_live_ravera_dfm_pillar9,
)
from gr_l1.infrastructure.rust_bridge.regge_4d_receipt import (
    run_live_regge_4d_receipt,
    verify_orthogonal_pentatope_parity,
)

_LAKE_BUILD_CACHE: dict[Path, tuple[Path, str, str]] = {}

_MAIN_INVENTORY_REL = (
    Path("code") / "rust" / "physics_inventory" / "gr_source_inventory_2026-11-28.md"
)

_EXPECTED_11_SOURCE_PATHS: tuple[str, ...] = (
    "atlas/archive/quantum_like_files/code",
    "dag/derivations/24_dressing_field",
    "dag/derivations/12_black_holes",
    "fm/lean/Studies/RaveraDfmFiniteToContinuum.lean",
    "fm/lean/Math/LinearAlgebra/RaveraDfmTree.lean",
    "fm/lean/Math/MathematicalPhysics/ReggeFiniteAction.lean",
    "fm/lean/Studies/ReggeWdwCore.lean",
    "fm/lean/Math/MathematicalPhysics/WittenPairing.lean",
    "fm/lean/Studies/WorldLGGRWitness.lean",
    "fm/lean/Studies/WorldObserverDirectedColimitNoGo.lean",
    "code/rust/sciences/physics",
)

_EXPECTED_GIT_REVISIONS: tuple[str, ...] = (
    "27f89173efe4a2d98ce0ec48a618f0800595de30",
    "8dec7679185cd62ac7cf206b71db0e05825f9079",
    "d7fe5050d3b2cd8465ce808c4bf46515c9532276",
    "a32f21cbe0aaa85cac3c776878ae75093d5aef25",
    "9d630d6a681bf7d024054f9ef8f19a07413e89a4",
)

_NEW_GR002_MODULES: tuple[str, ...] = (
    "ReggeFiniteAction",
    "RaveraDfmCartanRegge",
    "HorizonReportFibre",
    "ObserverRefinementAndLGGR",
    "WittenSpectralPairing",
)

_TIER_D_QUARANTINED_STEMS: tuple[str, ...] = (
    "bi_crossed_product",
    "causal_dynamical_triangulation",
    "cosmological_constant",
    "gauge_transformation",
    "quantum_group_symmetry",
    "spectral_triple",
    "spin_connection",
    "spinor_field",
    "tetrad_formalism",
)

_NON_GR_OUT_OF_SCOPE_MODULES: tuple[str, ...] = (
    "omega_qed",
    "omega_qcd",
    "omega_mub",
    "tfqm_fsp",
    "engine_majorana",
    "electroweak_dfm_weinberg_control",
    "qcd_beta0_wilson_confinement_control",
)


def _resolve_main_checkout(repo_root: Path) -> Path:
    """Resolve main checkout path from worktree ``.git`` pointer or return ``repo_root``."""
    git_marker = repo_root / ".git"
    if git_marker.is_file():
        raw = git_marker.read_text(encoding="utf-8", errors="ignore").strip()
        if raw.lower().startswith("gitdir:"):
            gitdir = Path(raw.split(":", 1)[1].strip())
            if not gitdir.is_absolute():
                gitdir = (repo_root / gitdir).resolve()
            commondir = gitdir / "commondir"
            if commondir.is_file():
                rel_common = commondir.read_text(encoding="utf-8").strip()
                common_git = (gitdir / rel_common).resolve()
                if common_git.name == ".git" and common_git.parent.is_dir():
                    return common_git.parent
            if gitdir.parent.name == "worktrees" and gitdir.parents[1].name == ".git":
                return gitdir.parents[2]
    return repo_root


@pytest.fixture(scope="session")
def source_inventory(
    e2e: Any, repo_root: Path, exp_root: Path, tmp_path_factory: pytest.TempPathFactory
) -> Path:
    """Use the temporary inventory or regenerate it from the pinned Git objects."""
    existing = _resolve_main_checkout(repo_root) / _MAIN_INVENTORY_REL
    if existing.is_file():
        return existing
    generated = tmp_path_factory.mktemp("gr_source_inventory") / existing.name
    proc = subprocess.run(
        [
            *e2e.py312_command(),
            str(exp_root / "scripts" / "generate_gr_source_inventory.py"),
            "--output",
            str(generated),
        ],
        cwd=repo_root,
        capture_output=True,
        text=True,
        timeout=120,
        check=False,
    )
    assert proc.returncode == 0, proc.stderr
    return generated


@pytest.fixture(scope="session")
def live_regge_4d() -> Regge4DReceipt:
    receipt = _unwrap_ok(run_live_regge_4d_receipt(prefer_prebuilt=False))
    assert receipt.source_mode == "cargo_run"
    return receipt


@pytest.fixture(scope="session")
def live_ravera_dfm() -> RaveraDfmPillar9Receipt:
    receipt = _unwrap_ok(run_live_ravera_dfm_pillar9(prefer_prebuilt=False))
    assert receipt.source_mode == "cargo_run"
    return receipt


def _read_text(path: Path) -> str:
    if not path.is_file():
        raise AssertionError(f"Expected file does not exist: {path}")
    return path.read_text(encoding="utf-8")


def _unwrap_ok(value: Any) -> Any:
    assert hasattr(value, "is_ok") and hasattr(value, "is_err"), (
        f"Expected Result[T, DomainError], got {type(value).__name__}: {value!r}"
    )
    assert value.is_ok() and not value.is_err(), (
        f"Expected Ok result, got Err({getattr(value, 'error', value)})"
    )
    return value.value


def _assert_err_refusal(res: Any, expected_codes: tuple[str, ...] = ()) -> str:
    assert hasattr(res, "is_err") and res.is_err(), f"Expected Err refusal, got {res!r}"
    assert res.is_refusal(), f"Expected refusal=True on Err, got {res!r}"
    code = str(getattr(res.error, "code", ""))
    if expected_codes:
        assert code in expected_codes, f"Expected code in {expected_codes}, got {code!r}"
    return code


def _get_field(obj: Any, *names: str) -> Any:
    if isinstance(obj, dict):
        for name in names:
            if name in obj:
                return obj[name]
    for name in names:
        if hasattr(obj, name):
            return getattr(obj, name)
    raise AssertionError(f"Missing any of {names!r} on {obj!r}")


def _has_field(obj: Any, *names: str) -> bool:
    if isinstance(obj, dict):
        return any(name in obj for name in names)
    return any(hasattr(obj, name) for name in names)


def _strip_code_and_quotes(text: str) -> str:
    no_fences = re.sub(r"```[\s\S]*?```", " ", text)
    no_inline = re.sub(r"`[^`]*`", " ", no_fences)
    no_dq = re.sub(r'"[^"]*"', " ", no_inline)
    return re.sub(r"[“][^”]*[”]", " ", no_dq)


def _parse_inventory_section3(text: str) -> tuple[list[tuple[int, str, int, int, str]], int]:
    if "## 3. " not in text:
        raise AssertionError("Inventory missing '## 3.' Section 3 header")
    sec3 = text.split("## 3. ", 1)[1]
    rows: list[tuple[int, str, int, int, str]] = []
    backslashes = 0
    for line in sec3.splitlines():
        if not line.startswith("| "):
            continue
        cols = [c.strip() for c in line.strip("|").split("|")]
        if len(cols) >= 5 and cols[0].isdigit():
            rel_path = cols[1].strip("` ")
            if "\\" in rel_path:
                backslashes += 1
            rows.append((int(cols[0]), rel_path, int(cols[2]), int(cols[3]), cols[4]))
    return rows, backslashes


def _compile_gr002_lean(e2e: Any, gr_lean4_dir: Path) -> tuple[Path, str, str]:
    """Run ``lake build`` and ``lake env lean GR002/AxiomAudit.lean`` at most once."""
    if gr_lean4_dir in _LAKE_BUILD_CACHE:
        return _LAKE_BUILD_CACHE[gr_lean4_dir]
    lake_proc = e2e.run_lake_build(gr_lean4_dir)
    assert lake_proc.returncode == 0, (
        f"lake build failed in {gr_lean4_dir}:\n{lake_proc.stdout}\n{lake_proc.stderr}"
    )
    audit_file = gr_lean4_dir / "GR002" / "AxiomAudit.lean"
    assert audit_file.is_file(), f"Missing {audit_file}"
    audit_proc = e2e.run_lake_env_lean(audit_file, project_dir=gr_lean4_dir)
    assert audit_proc.returncode == 0, (
        f"lake env lean GR002/AxiomAudit.lean failed:\n"
        f"{audit_proc.stdout}\n{audit_proc.stderr}"
    )
    res = (audit_file, audit_proc.stdout, audit_proc.stderr)
    _LAKE_BUILD_CACHE[gr_lean4_dir] = res
    return res


def _run_lean_probe(e2e: Any, gr_lean4_dir: Path, probe_path: Path) -> tuple[str, str]:
    _compile_gr002_lean(e2e, gr_lean4_dir)
    proc = e2e.run_lake_env_lean(probe_path, project_dir=gr_lean4_dir)
    assert proc.returncode == 0, (
        f"Lean probe {probe_path.name} failed:\n{proc.stdout}\n{proc.stderr}"
    )
    ax_issues = e2e.audit_lean_axioms_output(proc.stdout, proc.stderr)
    assert not ax_issues, f"{probe_path.name} axiom issues: {'; '.join(ax_issues)}"
    return proc.stdout, proc.stderr



def _make_b2(b2_cls: Any, d1: int | Fraction, b: int | Fraction, d2: int | Fraction) -> Any:
    return _unwrap_ok(b2_cls.try_new(d1, b, d2))


def _b2_mul(a: Any, b: Any) -> Any:
    if hasattr(a, "mul"):
        return a.mul(b)
    return a @ b if hasattr(a, "__matmul__") else a * b


def _b2_inv(a: Any) -> Any:
    if hasattr(a, "inv"):
        out = a.inv()
        assert type(out).__name__ == "B2Matrix", f"Expected B2Matrix, got {out!r}"
        return out
    if hasattr(a, "try_inv"):
        return _unwrap_ok(a.try_inv())
    raise AssertionError(f"Matrix {a!r} exposes neither inv() nor try_inv()")


def _make_p5_cochain_and_gauge(
    mat2_cls: Any,
    b2_cls: Any,
    chains1: tuple[tuple[int, ...], ...],
) -> tuple[dict[tuple[int, ...], Any], list[Any]]:
    a_cochain = {
        ch: _unwrap_ok(mat2_cls.try_new(1 + ((idx + 1) % 2), idx + 1, 0, 1 + ((idx + 2) % 2)))
        for idx, ch in enumerate(chains1)
    }
    gauge_u = [
        _make_b2(b2_cls, 2, 2, 3),
        _make_b2(b2_cls, 1, Fraction(-3, 2), 2),
        _make_b2(b2_cls, Fraction(3, 4), Fraction(5, 3), 1),
        _make_b2(b2_cls, 2, Fraction(-7, 4), Fraction(1, 3)),
        _make_b2(b2_cls, Fraction(4, 3), Fraction(11, 5), Fraction(3, 2)),
    ]
    return a_cochain, gauge_u


def _make_diamond_presheaf(e2e: Any, compatible: bool) -> Any:
    ev_cls = e2e.require_public_api("gr_l1.domain.presheaf.causal_set", ["CausalEvent"])
    cs_cls = e2e.require_public_api("gr_l1.domain.presheaf.causal_set", ["CausalSet"])
    dm_cls = e2e.require_public_api("gr_l1.domain.presheaf.density", ["DensityMatrix"])
    qp_cls = e2e.require_public_api("gr_l1.domain.presheaf.quantum_presheaf", ["QuantumPresheaf"])

    ev0, ev1, ev2, ev3 = ev_cls(0), ev_cls(1), ev_cls(2), ev_cls(3)
    cset = cs_cls.from_relations((ev0, ev1, ev2, ev3), ((0, 2), (1, 2), (0, 3), (1, 3)))
    rho_past = _unwrap_ok(dm_cls.try_maximally_mixed(2))

    bell_entries = [Fraction(0)] * 64
    for r, c in ((0, 0), (0, 6), (6, 0), (6, 6)):
        bell_entries[r * 8 + c] = Fraction(1, 2)
    rho_a = _unwrap_ok(dm_cls.try_from_raw(8, bell_entries))

    if compatible:
        rho_b = rho_a
    else:
        mixed_entries = [Fraction(0)] * 64
        for idx in (0, 2, 4, 6):
            mixed_entries[idx * 8 + idx] = Fraction(1, 4)
        rho_b = _unwrap_ok(dm_cls.try_from_raw(8, mixed_entries))

    qp = qp_cls(causal_set=cset, event_indexed_qubits=True)
    for ev, st in ((ev0, rho_past), (ev1, rho_past), (ev2, rho_a), (ev3, rho_b)):
        qp = _unwrap_ok(qp.try_assign_state(ev, st))
    return qp


def _resolve_presheaf_coupler(e2e: Any) -> Any:
    return e2e.require_public_api(
        "gr_l1.application.pipelines.presheaf_lp_coupling",
        ["evaluate_presheaf_lp_coupling"],
    )


def _call_presheaf_coupler(
    e2e: Any, presheaf: Any, tolerance: Any = Fraction(0)
) -> Any:
    s3_builder = e2e.require_public_api(
        "gr_l1.domain.geometry.complex", ["build_4simplex_boundary_3sphere"]
    )
    coupler = _resolve_presheaf_coupler(e2e)
    complex_obj = s3_builder()
    _, link = _unwrap_ok(extract_simplicial_d0_and_overlap(complex_obj))
    mapping = PresheafOverlapMap(
        simplices=(link.simplex_a, link.simplex_b),
        vertex_events=((0, 0), (1, 1)),
        patch_events=(2, 3),
    )
    return coupler(complex_obj, presheaf, comparison_map=mapping, tolerance=tolerance)


# ---------------------------------------------------------------------------
# Tier 1: Isolated Happy-Path Tests (25 total: 5 per Feature Area F1..F5)
# ---------------------------------------------------------------------------


@pytest.mark.tier1
@pytest.mark.f1
def test_p_f1_t1_01_temp_inventory_exists_and_summarizes_11_paths(
    source_inventory: Path, repo_root: Path
) -> None:
    """The pinned inventory totals 733 files and tracked inventory evidence is present."""
    text = _read_text(source_inventory)
    assert "AuthorityEffect:" in text and "None" in text
    for src_path in _EXPECTED_11_SOURCE_PATHS:
        assert src_path in text, f"Inventory missing requested path {src_path!r}"
    assert "733" in text and "10,195,691" in text
    tracked = subprocess.check_output(
        ["git", "ls-files", "-z", "--", _MAIN_INVENTORY_REL.parent.as_posix()], cwd=repo_root
    )
    assert tracked, "Expected tracked physics inventory evidence"
    for path in tracked.decode().split("\0")[:-1]:
        assert (repo_root / path).is_file(), f"Missing tracked inventory evidence: {path}"


@pytest.mark.tier1
@pytest.mark.f1
def test_p_f1_t1_02_temp_inventory_section3_733_rows_and_posix_paths(
    source_inventory: Path,
) -> None:
    """Inventory Section 3 enumerates 733 rows across 3.1..3.11 with zero backslashes."""
    text = _read_text(source_inventory)
    for sub_idx in range(1, 12):
        assert f"### 3.{sub_idx} " in text, f"Missing Section 3.{sub_idx} header"
    rows, backslashes = _parse_inventory_section3(text)
    assert len(rows) == 733, f"Expected 733 Section 3 rows, got {len(rows)}"
    assert backslashes == 0, f"Found {backslashes} backslashes in Section 3 relative paths"


@pytest.mark.tier1
@pytest.mark.f1
def test_p_f1_t1_03_source_triage_exact_git_revisions_and_11_paths(exp_root: Path) -> None:
    """``SOURCE_TRIAGE_2026-11-28.md`` records exact Git revisions and all 11 paths."""
    triage = _read_text(exp_root / "SOURCE_TRIAGE_2026-11-28.md")
    for rev in _EXPECTED_GIT_REVISIONS:
        assert rev in triage, f"Missing provenance Git revision {rev}"
    for src_path in _EXPECTED_11_SOURCE_PATHS:
        assert src_path in triage, f"Missing source path {src_path!r} in SOURCE_TRIAGE"
    assert "What this triage supports:" in triage
    assert "What this triage does not support:" in triage
    assert "The narrowest defensible claim:" in triage
    assert "The next test needed:" in triage


@pytest.mark.tier1
@pytest.mark.f1
def test_p_f1_t1_04_source_triage_2026_10_21_errata_and_tfq_1137(exp_root: Path) -> None:
    """``SOURCE_TRIAGE_2026-11-28.md`` transfers 2026-10-21 errata, TFQ-1137, and DER-12801."""
    triage = _read_text(exp_root / "SOURCE_TRIAGE_2026-11-28.md")
    for token in (
        "TFQ-1134",
        "TFQ-1135",
        "TFQ-1136",
        "TFQ-1137",
        "TFQ-1106",
        "TFQ-1130",
        "TFQ-1131",
        "DFM-CODE-PATHS",
        "DFM-BIANCHI-GRIBOV-LEAN",
        "QM-229",
        "QM-218",
        "DER-12801",
    ):
        assert token in triage, f"Missing triage token {token!r}"
    assert "340" in triage and "40" in triage and "380" in triage


@pytest.mark.tier1
@pytest.mark.f1
def test_p_f1_t1_05_archive_zip_and_website_artifacts_absent(exp_root: Path) -> None:
    """Deleted ``archive/``, zip bundle, and website artifacts must remain absent."""
    assert not (exp_root / "archive").exists(), (
        "atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/archive/ must stay absent"
    )
    assert not (exp_root / "GR_review_and_experiments_2026-11-26.zip").exists(), (
        "GR_review_and_experiments_2026-11-26.zip must stay absent"
    )
    bad_web = [
        p
        for p in exp_root.rglob("*")
        if "algebraic_quantization_of_gravity_from_the_null_cone" not in p.parts
        and ".lake" not in p.parts
        and (p.name.lower() in ("website", "site", "index.html") or p.suffix.lower() == ".html")
    ]
    assert not bad_web, f"Unexpected website artifacts found: {bad_web}"


@pytest.mark.tier1
@pytest.mark.f3
def test_p_f2_t1_01_regge_finite_action_module_and_core_theorems(
    e2e: Any, gr_lean4_dir: Path
) -> None:
    """``GR002/ReggeFiniteAction.lean`` uses Core Lean 4 only and passes source & Lake audits."""
    mod_path = gr_lean4_dir / "GR002" / "ReggeFiniteAction.lean"
    text = _read_text(mod_path)
    assert not e2e.audit_lean_file_source(mod_path)
    code = e2e.strip_lean_comments(text)
    for sym in (
        "action",
        "deficit_expansion",
        "area_linearity",
        "flat_deficits_give_zero",
        "zero_action_does_not_imply_flat",
        "declared_areas_change_action",
    ):
        assert sym in code, f"ReggeFiniteAction.lean missing {sym!r}"
    _compile_gr002_lean(e2e, gr_lean4_dir)


@pytest.mark.tier1
@pytest.mark.f3
def test_p_f2_t1_02_ravera_dfm_cartan_regge_module_and_core_theorems(
    e2e: Any, gr_lean4_dir: Path
) -> None:
    """``GR002/RaveraDfmCartanRegge.lean`` formalizes Mat2Rat triangle & 2x2 boost Cartan-Regge."""
    mod_path = gr_lean4_dir / "GR002" / "RaveraDfmCartanRegge.lean"
    text = _read_text(mod_path)
    assert not e2e.audit_lean_file_source(mod_path)
    code = e2e.strip_lean_comments(text)
    for sym in (
        "Mat2Rat",
        "spanning_tree_nonabelian_mat2_factorization",
        "lorentz_boost_preserves_minkowski_and_det_one",
        "cartan_regge_tetrad_dressed_metric_invariance",
        "cartan_regge_hinge_holonomy_witness",
    ):
        assert sym in code, f"RaveraDfmCartanRegge.lean missing {sym!r}"
    _compile_gr002_lean(e2e, gr_lean4_dir)


@pytest.mark.tier1
@pytest.mark.f3
def test_p_f2_t1_03_horizon_report_fibre_module_and_core_theorems(
    e2e: Any, gr_lean4_dir: Path
) -> None:
    """``GR002/HorizonReportFibre.lean`` formalizes readBack_after_step_iff & Hadamard."""
    mod_path = gr_lean4_dir / "GR002" / "HorizonReportFibre.lean"
    text = _read_text(mod_path)
    assert not e2e.audit_lean_file_source(mod_path)
    code = e2e.strip_lean_comments(text)
    for sym in (
        "readBack_after_step_iff",
        "hadamard_no_integer_linear_left_inverse",
        "hadamard_reads_back",
        "mass_keeping_not_injective",
    ):
        assert sym in code, f"HorizonReportFibre.lean missing {sym!r}"
    assert "tangle" in code.lower() or "fibre" in code.lower()
    _compile_gr002_lean(e2e, gr_lean4_dir)


@pytest.mark.tier1
@pytest.mark.f3
def test_p_f2_t1_04_observer_refinement_and_lggr_module_and_core_theorems(
    e2e: Any, gr_lean4_dir: Path
) -> None:
    """``GR002/ObserverRefinementAndLGGR.lean`` formalizes LGGR, n^2 bound, ghost & ScopeFence."""
    mod_path = gr_lean4_dir / "GR002" / "ObserverRefinementAndLGGR.lean"
    text = _read_text(mod_path)
    assert not e2e.audit_lean_file_source(mod_path)
    code = e2e.strip_lean_comments(text)
    for sym in (
        "ExactLGGRWitness",
        "exactPairFactorOrLGGRWitness",
        "ZeroRefines",
        "reverse_unique_factor",
        "no_forward_factor",
        "strict_refinement_steps_le_sq",
        "ghost_unrealized",
        "ScopeFence",
    ):
        assert sym in code, f"ObserverRefinementAndLGGR.lean missing {sym!r}"
    _compile_gr002_lean(e2e, gr_lean4_dir)


@pytest.mark.tier1
@pytest.mark.f3
def test_p_f2_t1_05_witten_spectral_pairing_registration_and_axiom_audit(
    e2e: Any, gr_lean4_dir: Path
) -> None:
    """All 5 new ``GR002`` modules register in ``GR002.lean``, ``lakefile.toml``, ``AxiomAudit``."""
    witten_path = gr_lean4_dir / "GR002" / "WittenSpectralPairing.lean"
    assert not e2e.audit_lean_file_source(witten_path)
    w_code = e2e.strip_lean_comments(_read_text(witten_path))
    for sym in ("paired_trace", "weight_independent", "zero_index_with_ground_modes"):
        assert sym in w_code, f"WittenSpectralPairing.lean missing {sym!r}"

    gr002_root = _read_text(gr_lean4_dir / "GR002.lean")
    lake_data = tomllib.loads(_read_text(gr_lean4_dir / "lakefile.toml"))
    lean_libs = {lib["name"]: lib for lib in lake_data.get("lean_lib", [])}
    assert "GR002" in lake_data.get("defaultTargets", []), "lakefile.toml missing GR002 target"
    assert "GR002" in lean_libs.get("GR002", {}).get("roots", []), (
        "lakefile.toml missing GR002 root"
    )
    audit_src = _read_text(gr_lean4_dir / "GR002" / "AxiomAudit.lean")
    for mod in _NEW_GR002_MODULES:
        assert f"import GR002.{mod}" in gr002_root, f"GR002.lean missing import GR002.{mod}"
        assert f"GR002.{mod}" in audit_src, f"AxiomAudit.lean missing GR002.{mod} checks"

    _, stdout, stderr = _compile_gr002_lean(e2e, gr_lean4_dir)
    ax_issues = e2e.audit_lean_axioms_output(stdout, stderr)
    assert not ax_issues, "AxiomAudit.lean reported issues: " + "; ".join(ax_issues)


@pytest.mark.tier1
@pytest.mark.f5
def test_p_f3_t1_01_domain_ports_and_live_regge_4d_s4_closure(
    e2e: Any, live_regge_4d: Regge4DReceipt
) -> None:
    """Check the live Rust receipt and the Python orthogonal-pentatope parity."""
    e2e.require_public_api("gr_l1.domain.ports", ["TraceSink", "ExactQuotientPort"])
    receipt = live_regge_4d
    assert receipt.authority_effect == "None"
    assert receipt.scalar == "BigRational" and receipt.float_arithmetic is False
    assert receipt.orthogonal_pentatope.signed_volume == Fraction(1, 24)
    assert receipt.orthogonal_pentatope.volume_squared == Fraction(1, 576)
    assert receipt.closed_s4_vertices == 32
    assert receipt.closed_s4_pentatopes == 240
    assert receipt.closed_s4_euler_characteristic == 2
    assert receipt.refinement_children == 16
    assert receipt.classical_regge_action == "not_evaluated_transcendental_deficit"
    assert _unwrap_ok(verify_orthogonal_pentatope_parity(receipt)) == Fraction(1, 576)


@pytest.mark.tier1
@pytest.mark.f5
def test_p_f3_t1_02_regge_deficit_holonomy_and_simplicial_dynamics_bridge() -> None:
    """Check the exact hinge turn, boundary word and bivector Bianchi parity."""
    out = _unwrap_ok(verify_regge_deficit_holonomy_and_simplicial_parity())
    assert out.deficit_receipt.deficit_turn == Fraction(1, 5)
    assert out.deficit_receipt.d2_d1_nilpotent is True
    assert out.deficit_receipt.boundary_turn_trivial is True
    assert out.noncommuting_so4_word_identity is True
    assert out.bivector_boundary_zero is True
    assert out.cayley_so3_orthogonal is True
    assert out.cayley_so4_orthogonal is True


@pytest.mark.tier1
@pytest.mark.f5
def test_p_f3_t1_03_tfqm_ravera_dfm_cartan_regge_bridge(
    live_ravera_dfm: RaveraDfmPillar9Receipt,
) -> None:
    """Check the live Rust Pillar 9 traces and the open TFQ-1137 fence."""
    assert live_ravera_dfm.substantial_hinge_holonomy_trace == Fraction(16, 3)
    assert live_ravera_dfm.substantial_hinge_boost_plane_trace == Fraction(10, 3)
    assert live_ravera_dfm.discrete_bianchi_identity_holds_around_3cell is True
    parity = _unwrap_ok(verify_cartan_regge_dfm_parity(live_ravera_dfm))
    assert parity.tfq_1137_status == "OPEN"
    assert parity.errata_2026_10_21_respected is True


@pytest.mark.tier1
@pytest.mark.f5
def test_p_f3_t1_04_spin_structure_obstruction_su2_flat_lift_bridge() -> None:
    """Check the liftable and obstructed rational SO(3) parity witnesses."""
    liftable, obstructed = _unwrap_ok(verify_default_spin_structure_parity_witnesses())
    assert liftable.receipt.has_spin_structure is True
    assert liftable.receipt.flat_lift_count == 4
    assert liftable.receipt.gauge_class_count == 1
    assert obstructed.receipt.has_spin_structure is False
    assert obstructed.receipt.obstruction_bits == (True,)
    assert obstructed.receipt.flat_lift_count == 0


@pytest.mark.tier1
@pytest.mark.f5
def test_p_f3_t1_05_lorentz_boost_class_iiib_gram_excess_and_killing_signs() -> None:
    """Check the exact Class III(b) Gram excess and opposite Killing signs."""
    out = _unwrap_ok(verify_lorentz_boost_and_gram_excess_parity()).receipt
    assert out.checked_betas[0] == Fraction(1, 2)
    assert out.gram_excess_values[0] == Fraction(64, 9)
    assert out.killing_boost_sq_trace == 2
    assert out.killing_rot_sq_trace == -2


@pytest.mark.tier1
@pytest.mark.f5
def test_p_f4_t1_01_b2_matrix_group_laws_and_levi_decomposition(e2e: Any) -> None:
    """``B2Matrix`` obeys exact rational group laws, inverse, and ``T * N`` factorization."""
    b2_cls = e2e.require_public_api("gr_l1.domain.cochain.nonabelian_dfm", ["B2Matrix"])
    a = _make_b2(b2_cls, 2, 3, Fraction(1, 2))
    b = _make_b2(b2_cls, Fraction(1, 3), -2, 3)
    c = _make_b2(b2_cls, Fraction(3, 2), 5, Fraction(2, 3))
    ident = _make_b2(b2_cls, 1, 0, 1)

    assert _b2_mul(a, ident) == a and _b2_mul(ident, a) == a
    assert _b2_mul(_b2_mul(a, b), c) == _b2_mul(a, _b2_mul(b, c))
    a_inv = _b2_inv(a)
    assert _b2_mul(a, a_inv) == ident and _b2_mul(a_inv, a) == ident
    assert _b2_mul(a.torus_part(), a.unipotent_part()) == a


@pytest.mark.tier1
@pytest.mark.f5
def test_p_f4_t1_02_diamond_connection_three_way_classification(e2e: Any) -> None:
    """``classify_diamond_connection`` distinguishes GaugeTrivial, FlatNontrivial, and Curved."""
    b2_cls = e2e.require_public_api("gr_l1.domain.cochain.nonabelian_dfm", ["B2Matrix"])
    clf = e2e.require_public_api(
        "gr_l1.domain.cochain.nonabelian_dfm", ["classify_diamond_connection"]
    )
    diamond_edges = ((0, 1), (1, 2), (0, 2), (2, 3), (1, 3))
    g = [
        _make_b2(b2_cls, 1, 0, 1),
        _make_b2(b2_cls, 2, 3, Fraction(1, 2)),
        _make_b2(b2_cls, Fraction(1, 3), -2, 3),
        _make_b2(b2_cls, Fraction(3, 2), 5, Fraction(2, 3)),
    ]
    g_inv = [_b2_inv(m) for m in g]
    ident = _make_b2(b2_cls, 1, 0, 1)

    trivial_edges = [_b2_mul(_b2_mul(g[t], ident), g_inv[s]) for s, t in diamond_edges]
    chord = _make_b2(b2_cls, 2, 3, Fraction(1, 2))
    flat_base = [ident, ident, ident, ident, chord]
    flat_edges = [
        _b2_mul(_b2_mul(g[t], m), g_inv[s])
        for (s, t), m in zip(diamond_edges, flat_base, strict=True)
    ]
    curved_edges = [_make_b2(b2_cls, 2, 1, 1), _make_b2(b2_cls, 1, 2, 3), ident, ident, ident]

    v_triv = _unwrap_ok(clf(trivial_edges))
    v_flat = _unwrap_ok(clf(flat_edges))
    v_curv = _unwrap_ok(clf(curved_edges))
    assert v_triv.classification == "GaugeTrivial"
    assert (v_triv.is_local_green, v_triv.is_global_red) == (True, False)
    assert v_flat.classification == "FlatNontrivial"
    assert (v_flat.is_local_green, v_flat.is_global_red) == (True, True)
    assert v_curv.classification == "Curved"
    assert (v_curv.is_local_green, v_curv.is_global_red) == (False, False)


@pytest.mark.tier1
@pytest.mark.f5
def test_p_f4_t1_03_two_stage_borel_dressing_quotient_preservation(e2e: Any) -> None:
    """``two_stage_borel_dress`` satisfies ``u_T * u_N == full_dressing`` & preserves ``B/N``."""
    b2_cls = e2e.require_public_api("gr_l1.domain.cochain.nonabelian_dfm", ["B2Matrix"])
    dress_fn = e2e.require_public_api(
        "gr_l1.domain.cochain.nonabelian_dfm", ["two_stage_borel_dress"]
    )
    conn = [
        _make_b2(b2_cls, 2, 3, Fraction(1, 2)),
        _make_b2(b2_cls, 3, -1, 2),
        _make_b2(b2_cls, Fraction(1, 2), 4, 3),
        _make_b2(b2_cls, 4, 2, Fraction(1, 3)),
        _make_b2(b2_cls, Fraction(5, 2), -3, Fraction(2, 5)),
    ]
    out = _unwrap_ok(dress_fn(conn))
    assert out.factorization_matches_full_dressing is True
    assert out.stage1_preserves_quotient is True
    assert out.stage2_matches_full_residual is True
    assert out.stage1_all_unipotent is True
    assert out.stage2_all_diagonal is True


@pytest.mark.tier1
@pytest.mark.f5
def test_p_f4_t1_04_p5_dga_curvature_and_bianchi_invariant(e2e: Any) -> None:
    """``p5_dga_bianchi_residual`` verifies ``D_A K == 0`` on 2 3-chains before & after dressing."""
    mat2_cls = e2e.require_public_api("gr_l1.domain.cochain.nonabelian_dfm", ["Mat2Q"])
    b2_cls = e2e.require_public_api("gr_l1.domain.cochain.nonabelian_dfm", ["B2Matrix"])
    chains_fn = e2e.require_public_api("gr_l1.domain.cochain.nonabelian_dfm", ["poset_p5_chains"])
    p5_fn = e2e.require_public_api(
        "gr_l1.domain.cochain.nonabelian_dfm", ["p5_dga_bianchi_residual"]
    )
    chains1 = chains_fn(1)
    assert len(chains1) == 9
    a_cochain, gauge_u = _make_p5_cochain_and_gauge(mat2_cls, b2_cls, chains1)
    out = _unwrap_ok(p5_fn(a_cochain, vertex_gauge=gauge_u))
    assert len(out.curvature) == 7
    assert len(out.bianchi_residual) == 2
    assert out.b_squared_is_zero is True
    assert out.curvature_is_zero is False
    assert out.bianchi_is_zero is True
    assert out.gauged_covariance_exact is True
    assert out.gauged_bianchi_is_zero is True


@pytest.mark.tier1
@pytest.mark.f5
def test_p_f4_t1_05_three_layer_residual_import_ledger_qm207_to_211(e2e: Any) -> None:
    """``build_residual_import_ledger`` returns 5 three-layer entries ``QM-207..QM-211``."""
    ledger_fn = e2e.require_public_api(
        "gr_l1.domain.cochain.nonabelian_dfm", ["build_residual_import_ledger"]
    )
    entries = ledger_fn()
    assert isinstance(entries, tuple)
    assert len(entries) == 5, f"Expected 5 ledger entries QM-207..211, got {len(entries)}"
    assert tuple(e.import_id for e in entries) == (
        "QM-207",
        "QM-208",
        "QM-209",
        "QM-210",
        "QM-211",
    )
    for entry in entries:
        assert entry.finite_invariant.strip()
        assert entry.completion_step.strip()
        assert entry.residual_import.strip()
        assert entry.authority_effect == "None"


@pytest.mark.tier1
@pytest.mark.f6
def test_p_f5_t1_01_reversible_readback_invariance_tangle_fibre_2(e2e: Any) -> None:
    """``(i, o) -> (i, o ^ i)`` reversible step preserves outside fibre size ``2``."""
    fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_report_fibre",
        ["check_reversible_readback_invariance"],
    )
    step = (0, 1, 3, 2)
    outside = _unwrap_ok(fn(step, step, (0, 1, 0, 1)))
    assert outside.carrier_size == 4
    assert dict(outside.original_fibre_sizes) == {0: 2, 1: 2}
    assert outside.fibre_sizes_preserved is True
    assert outside.report_has_readback is False
    assert outside.stepped_has_readback is False
    assert outside.readback_after_step_iff is True

    full = _unwrap_ok(fn(step, step, (0, 1, 2, 3), readback=(0, 1, 2, 3)))
    assert full.report_has_readback is True
    assert full.stepped_has_readback is True
    assert full.supplied_readback_valid is True
    assert full.stepped_readback_valid is True


@pytest.mark.tier1
@pytest.mark.f6
def test_p_f5_t1_02_hadamard_2x2_orthogonality_and_integer_inverse_obstruction(e2e: Any) -> None:
    """Integer Hadamard ``[[1, 1], [1, -1]]`` satisfies ``K^2 = 2I`` with no ``Z`` inverse."""
    fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_report_fibre",
        ["hadamard_integer_inverse_obstruction"],
    )
    out = _unwrap_ok(fn())
    assert out.k_squared_is_twice_identity is True
    assert out.determinant == -2
    assert out.is_injective is True
    assert out.has_integer_inverse is False
    assert out.requires_half_extension is True
    assert out.no_integer_preimage_witness == (1, 0)


@pytest.mark.tier1
@pytest.mark.f6
def test_p_f5_t1_03_exact_lggr_witness_dichotomy(e2e: Any) -> None:
    """``find_lggr_witness`` returns ``LGGRWitness`` and dichotomy detects quotient factoring."""
    fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_report_fibre",
        ["find_lggr_witness"],
    )
    dich_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_report_fibre",
        ["exact_pair_factor_or_lggr_witness"],
    )
    out = _unwrap_ok(
        fn((0, 1, 2, 3), lambda x, y: (x % 2) == (y % 2), lambda x: x % 2, lambda x: x)
    )
    assert out is not None and out.left != out.right
    assert (out.left % 2) == (out.right % 2)
    assert out.local_value == (out.left % 2)
    assert out.global_left != out.global_right

    factor_rep = _unwrap_ok(
        dich_fn(
            (0, 1, 2, 3),
            lambda x, y: (x % 2) == (y % 2),
            lambda x: x % 2,
            lambda x: (x % 2) * 3,
        )
    )
    assert factor_rep.pair_factors_through_quotient is True
    assert factor_rep.witness is None


@pytest.mark.tier1
@pytest.mark.f6
def test_p_f5_t1_04_observer_refinement_fin_n_sq_budget(e2e: Any) -> None:
    """``check_observer_refinement_budget`` enforces strict refinement chain bound ``<= n**2``."""
    fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_report_fibre",
        ["check_observer_refinement_budget"],
    )
    cases = (
        (2, ((0, 0), (0, 1))),
        (3, ((0, 0, 0), (0, 0, 1), (0, 1, 2))),
        (4, ((0, 0, 0, 0), (0, 0, 1, 1), (0, 1, 2, 3))),
    )
    for n, stages in cases:
        out = _unwrap_ok(fn(n, stages))
        assert out.max_budget == n * n
        assert out.steps == len(stages) - 1
        assert out.budget_satisfied is True
        assert out.reverse_factor_exists_all is True
        assert out.forward_factor_blocked_all is True
        assert out.ghost_unrealized_checked is True
        assert out.scope_fence.frozen_directed_colimit_claimed is False


@pytest.mark.tier1
@pytest.mark.f4
@pytest.mark.f6
def test_p_f5_t1_05_presheaf_lp_coupling_consistent_overlap_zero_mismatch(e2e: Any) -> None:
    """A consistent causal diamond has zero Hasse and shared-past mismatch."""
    qp = _make_diamond_presheaf(e2e, compatible=True)
    report = _unwrap_ok(_call_presheaf_coupler(e2e, qp))
    assert report.mismatch.overlap_receipt.is_compatible is True
    assert report.mismatch.cech_report.zero_coboundary_norm == 0
    assert report.mismatch.overlap_mismatch_sum == 0
    assert report.mismatch.compatibility_regime == "Compatible"


# ---------------------------------------------------------------------------
# Tier 2: Boundary, Corner & Negative-Control Tests (25 total: 5 per Feature Area)
# ---------------------------------------------------------------------------


@pytest.mark.tier2
@pytest.mark.f1
def test_p_f1_t2_01_claim_hygiene_no_forbidden_hype_words_in_updated_docs(
    e2e: Any, exp_root: Path
) -> None:
    """Updated triage, walk, llm.txt, and ledgers contain zero unqualified forbidden hype words."""
    docs = (
        "SOURCE_TRIAGE_2026-11-28.md",
        "REGGE_WALK.md",
        "llm.txt",
        "constraint_closure_and_the_l1structure_of_physical_law_claim_ledger.md",
        "big_bang_and_the_gtoc_universe_claim_ledger.md",
    )
    hype_re = re.compile(
        r"(?:\b(not|no|never|neither|cannot|does\s+not|do\s+not)\s+)?\b("
        + "|".join(re.escape(w) for w in e2e.FORBIDDEN_HYPE_WORDS)
        + r")\b",
        flags=re.IGNORECASE,
    )
    violations: list[str] = []
    for rel in docs:
        cleaned = _strip_code_and_quotes(_read_text(exp_root / rel))
        for sent in re.split(r"(?<=[.!?])\s+|\n+", cleaned):
            for m in hype_re.finditer(sent):
                if m.group(1) is None:
                    violations.append(f"{rel}: {m.group(2)!r} in {sent.strip()!r}")
    assert not violations, "Claim Hygiene violations:\n" + "\n".join(violations)


@pytest.mark.tier2
@pytest.mark.f1
def test_p_f1_t2_02_terms_not_admission_in_new_triage_and_updated_prose(exp_root: Path) -> None:
    """New triage and updated prose use ``terms`` rather than unquoted ``admission``."""
    triage = _read_text(exp_root / "SOURCE_TRIAGE_2026-11-28.md")
    cleaned = _strip_code_and_quotes(triage)
    bad_hits: list[str] = []
    for line in cleaned.splitlines():
        sanitized = re.sub(r"\bchsh_norm_admission\b", " ", line, flags=re.IGNORECASE)
        if re.search(r"\badmission\b", sanitized, flags=re.IGNORECASE):
            bad_hits.append(line.strip())
    assert not bad_hits, (
        "Unquoted 'admission' found in SOURCE_TRIAGE_2026-11-28.md: " + str(bad_hits)
    )
    assert "terms" in triage.lower()


@pytest.mark.tier2
@pytest.mark.f1
def test_p_f1_t2_03_tier_d_and_non_gr_crates_excluded_from_gr_l1(exp_root: Path) -> None:
    """``src/gr_l1/`` excludes Tier D slop scaffolds and out-of-scope QED/QCD/EW/MUB6/FSP."""
    triage = _read_text(exp_root / "SOURCE_TRIAGE_2026-11-28.md")
    for stem in _TIER_D_QUARANTINED_STEMS:
        assert stem in triage, f"Expected Tier D scaffold {stem!r} documented as quarantined"
    src_text = "\n".join(
        p.read_text(encoding="utf-8") for p in sorted((exp_root / "src" / "gr_l1").rglob("*.py"))
    )
    for mod in _NON_GR_OUT_OF_SCOPE_MODULES:
        assert mod not in src_text, f"Out-of-scope module {mod!r} leaked into src/gr_l1"


@pytest.mark.tier2
@pytest.mark.f1
def test_p_f1_t2_04_qm229_naming_trap_and_inventory_backslash_rejection(exp_root: Path) -> None:
    """Triage flags ``QM-229`` naming trap, and Section 3 validator rejects backslash paths."""
    triage = _read_text(exp_root / "SOURCE_TRIAGE_2026-11-28.md")
    assert "QM-229" in triage and "regge_gravity_ghz_chern_control.py" in triage
    assert "zero Regge calculus" in triage or "no Regge" in triage.lower()

    synthetic_bad = "## 3. Complete\n| 1 | `code\\rust\\bad.rs` | 10 | 1 | Direct |\n"
    rows, backslashes = _parse_inventory_section3(synthetic_bad)
    assert len(rows) == 1 and backslashes == 1


@pytest.mark.tier2
@pytest.mark.f1
def test_p_f1_t2_05_markdown_links_resolve_in_triage_walk_and_ledgers(exp_root: Path) -> None:
    """All relative markdown links in triage, REGGE_WALK, and updated ledgers resolve on disk."""
    link_re = re.compile(r"\[[^\]]+\]\(([^)#]+)(?:#[^)]+)?\)")
    targets = (
        exp_root / "SOURCE_TRIAGE_2026-11-28.md",
        exp_root / "REGGE_WALK.md",
        exp_root / "constraint_closure_and_the_l1structure_of_physical_law_claim_ledger.md",
        exp_root / "big_bang_and_the_gtoc_universe_claim_ledger.md",
    )
    broken: list[str] = []
    for doc in targets:
        for raw in link_re.findall(_read_text(doc)):
            if raw.startswith(("http://", "https://", "mailto:")):
                continue
            if not (doc.parent / raw).resolve().exists():
                broken.append(f"{doc.name} -> {raw}")
    assert not broken, "Broken markdown links:\n" + "\n".join(broken)


@pytest.mark.tier2
@pytest.mark.f3
def test_p_f2_t2_01_regge_finite_action_zero_action_nonflat_probe(
    e2e: Any, gr_lean4_dir: Path, tmp_path: Path
) -> None:
    """Lean probe confirms ``zero_action_does_not_imply_flat``: action=0 yet deficit != 0."""
    probe = tmp_path / "probe_regge_zero_action.lean"
    probe.write_text(
        "import GR002.ReggeFiniteAction\n\n"
        "open GR002.ExactRat GR002.ReggeFiniteAction\n\n"
        "theorem probe_zero_action_nonflat :\n"
        "    action ([0, 1] : List Nat) (fun _ => (1 : Q))\n"
        "      (fun h => if h = 0 then (1 : Q) else -1) = 0 ∧ (1 : Q) ≠ 0 :=\n"
        "  GR002.ReggeFiniteAction.zero_action_does_not_imply_flat\n\n"
        "#print axioms probe_zero_action_nonflat\n",
        encoding="utf-8",
    )
    stdout, _ = _run_lean_probe(e2e, gr_lean4_dir, probe)
    assert "probe_zero_action_nonflat" in stdout


@pytest.mark.tier2
@pytest.mark.f3
def test_p_f2_t2_02_witten_spectral_pairing_zero_index_nonzero_ground_modes(
    e2e: Any, gr_lean4_dir: Path, tmp_path: Path
) -> None:
    """Lean probe confirms ``zero_index_with_ground_modes``: zero index with 1+1 > 0 modes."""
    probe = tmp_path / "probe_witten_zero_index.lean"
    probe.write_text(
        "import GR002.WittenSpectralPairing\n\n"
        "open GR002.WittenSpectralPairing\n\n"
        "theorem probe_witten_zero_index (w : Nat → Int) (h : w 0 = 1) :\n"
        "    traceWeight w [0] - traceWeight w [0] = 0 ∧ (1 : Nat) + 1 > 0 :=\n"
        "  GR002.WittenSpectralPairing.zero_index_with_ground_modes w h\n\n"
        "#print axioms probe_witten_zero_index\n",
        encoding="utf-8",
    )
    stdout, _ = _run_lean_probe(e2e, gr_lean4_dir, probe)
    assert "probe_witten_zero_index" in stdout


@pytest.mark.tier2
@pytest.mark.f3
def test_p_f2_t2_03_ravera_dfm_cartan_regge_open_tfq_1137_scope_fence(
    e2e: Any, gr_lean4_dir: Path
) -> None:
    """``RaveraDfmCartanRegge.lean`` remains bounded to 2x2 boost plane & Mat2Rat triangle."""
    code = e2e.strip_lean_comments(_read_text(gr_lean4_dir / "GR002" / "RaveraDfmCartanRegge.lean"))
    assert "lorentzBoost2" in code
    assert "Spin^+" not in code and "ew_dfm_goldstone" not in code and "ckm_" not in code


@pytest.mark.tier2
@pytest.mark.f3
def test_p_f2_t2_04_observer_refinement_scope_fence_lean_probe(
    e2e: Any, gr_lean4_dir: Path, tmp_path: Path
) -> None:
    """Lean probe confirms ``ScopeFence`` sets colimit/physics false and authorityEffect none."""
    probe = tmp_path / "probe_scope_fence.lean"
    probe.write_text(
        "import GR002.ObserverRefinementAndLGGR\n\n"
        "theorem probe_fence_bounds :\n"
        "    GR002.ObserverRefinementAndLGGR.scopeFence.frozenDirectedColimitClaimed = false ∧\n"
        "    GR002.ObserverRefinementAndLGGR.scopeFence.topologyOrPhysicsClaimed = false ∧\n"
        "    GR002.ObserverRefinementAndLGGR.scopeFence.authorityEffect = .none :=\n"
        "  ⟨rfl, rfl, rfl⟩\n\n"
        "#print axioms probe_fence_bounds\n",
        encoding="utf-8",
    )
    stdout, _ = _run_lean_probe(e2e, gr_lean4_dir, probe)
    assert "probe_fence_bounds" in stdout


@pytest.mark.tier2
@pytest.mark.f3
def test_p_f2_t2_05_regge_wdw_core_quarantine_and_mathlib_ban(
    e2e: Any, gr_lean4_dir: Path
) -> None:
    """``ReggeWdwCore.lean`` and vacuous Props stay quarantined out of ``lean4/``."""
    lean_files = [
        p for p in gr_lean4_dir.rglob("*.lean") if ".lake" not in p.parts
    ]
    assert not any(p.name == "ReggeWdwCore.lean" for p in lean_files), (
        "Quarantined ReggeWdwCore.lean must not appear inside atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/lean4/"
    )
    for lf in lean_files:
        txt = _read_text(lf)
        assert "ReggeWdwCore" not in txt, f"{lf.name} references quarantined ReggeWdwCore"
        assert "QuantumContinuumSpacetimeObstruction" not in txt
        assert "CoupledBoltzmannWeightPositivityPredicate" not in txt
        assert not e2e.audit_lean_file_source(lf), f"{lf.name} failed source axiom/Mathlib audit"


@pytest.mark.tier2
@pytest.mark.f5
def test_p_f3_t2_01_regge_4d_receipt_forged_payload_refusals(
    e2e: Any, repo_root: Path, tmp_path: Path
) -> None:
    """Malformed/forged ``Regge4DReceipt`` payloads trigger exact ROP ``Err(..., refusal=True)``."""
    load_fn = e2e.require_public_api(
        "gr_l1.infrastructure.rust_bridge.regge_4d_receipt",
        ["load_and_verify_regge_4d_receipt"],
    )
    base = e2e.load_regge_4d_fixture(repo_root)
    cases = (
        ("auth", {"authority_effect": "Promote"}, "AUTHORITY_EFFECT_VIOLATION"),
        ("float", {"float_arithmetic": True}, "EXACTNESS_VIOLATION"),
        ("flat", {"flat_einstein_hilbert": "1"}, "FLAT_ACTION_NONZERO"),
        (
            "vol",
            {"orthogonal_pentatope": {**base["orthogonal_pentatope"], "volume_squared": "1/500"}},
            "VOLUME_SQUARE_MISMATCH",
        ),
        (
            "s4",
            {"closed_s4": {**base["closed_s4"], "euler_characteristic": 0}},
            "CLOSED_S4_INVARIANT_VIOLATION",
        ),
    )
    for tag, patch, expected_code in cases:
        mutated = {**base, **patch}
        p = tmp_path / f"bad_receipt_{tag}.json"
        p.write_text(json.dumps(mutated), encoding="utf-8")
        assert _assert_err_refusal(load_fn(p), (expected_code,)) == expected_code


@pytest.mark.tier2
@pytest.mark.f5
def test_p_f3_t2_02_regge_4d_manufactured_bound_rejects_and_non_so4_refusal(
    live_regge_4d: Regge4DReceipt,
) -> None:
    """Check Rust's manufactured bound and the non-SO(4) controls in its word check."""
    assert live_regge_4d.manufactured_bound_rejects is True
    assert live_regge_4d.classical_regge_action == "not_evaluated_transcendental_deficit"
    # Rust's holonomy_identity checks both the inverse word and transition refusals.
    assert live_regge_4d.holonomy_identity is True


@pytest.mark.tier2
@pytest.mark.f5
def test_p_f3_t2_03_spin_lift_max_cells_16_and_curved_face_refusals() -> None:
    """Check the parity entry point's cell cap, curved face, and determinant refusals."""
    verify = verify_spin_structure_obstruction_parity
    oversized = verify(vertex_count=17, edges=[], faces=[], rotations=[])
    assert _assert_err_refusal(oversized) == "SPIN_COMPLEX_TOO_LARGE"
    rotation = [[1, 0, 0], [0, -1, 0], [0, 0, -1]]
    curved = verify(
        vertex_count=1, edges=[(0, 0)], faces=[[(0, True)]], rotations=[rotation]
    )
    assert _assert_err_refusal(curved) == "CURVED_FACE"
    reflection = [[1, 0, 0], [0, 1, 0], [0, 0, -1]]
    improper = verify(vertex_count=2, edges=[(0, 1)], faces=[], rotations=[reflection])
    assert _assert_err_refusal(improper) == "IMPROPER_SO3_DET"


@pytest.mark.tier2
@pytest.mark.f5
def test_p_f3_t2_04_regge_deficit_holonomy_bad_turn_range_refusal() -> None:
    """Check that values at either end of the open turn interval are refused."""
    for bad_turn in (Fraction(0), Fraction(1, 2)):
        res = verify_regge_deficit_holonomy_and_simplicial_parity(
            dihedral_turns=(bad_turn, Fraction(1, 4), Fraction(1, 4))
        )
        assert _assert_err_refusal(res) == "INVALID_DIHEDRAL_TURNS"


@pytest.mark.tier2
@pytest.mark.f5
def test_p_f3_t2_05_lorentz_boost_superluminal_and_bool_refusal() -> None:
    """Reject the null-frame scale for a superluminal parameter and non-exact values."""
    beta = Fraction(5, 4)
    t = (1 + beta) / (1 - beta)
    assert _assert_err_refusal(lorentz_boost_matrix(t)) == "NONPOSITIVE_BOOST"
    assert _assert_err_refusal(lorentz_boost_matrix(0)) == "NONPOSITIVE_BOOST"
    assert _assert_err_refusal(lorentz_boost_matrix(True)) == "BOOL_NOT_ALLOWED"
    assert _assert_err_refusal(lorentz_boost_matrix(0.5)) == "FLOAT_NOT_ALLOWED"


@pytest.mark.tier2
@pytest.mark.f5
def test_p_f4_t2_01_b2_matrix_singular_diagonal_zero_and_float_bool_refusal(e2e: Any) -> None:
    """``B2Matrix.try_new`` refuses diagonal ``0``, ``bool``, and ``float`` entries via ROP."""
    b2_cls = e2e.require_public_api("gr_l1.domain.cochain.nonabelian_dfm", ["B2Matrix"])
    expected = (
        ((0, 1, 1), "SINGULAR_BOREL"),
        ((1, 1, 0), "SINGULAR_BOREL"),
        ((True, 0, 1), "INVALID_SCALAR"),
        ((0.5, 0, 1), "FLOAT_FORBIDDEN"),
    )
    for bad, exp_code in expected:
        assert _assert_err_refusal(b2_cls.try_new(*bad), (exp_code,)) == exp_code


@pytest.mark.tier2
@pytest.mark.f5
def test_p_f4_t2_02_p5_dga_path_dependent_global_red_obstruction(e2e: Any) -> None:
    """Non-flat ``P_5`` covers trigger ``Err(PATH_DEPENDENT_COVER)`` disagreeing on ``(0, 3)``."""
    b2_cls = e2e.require_public_api("gr_l1.domain.cochain.nonabelian_dfm", ["B2Matrix"])
    ext_fn = e2e.require_public_api(
        "gr_l1.domain.cochain.nonabelian_dfm", ["flat_cover_extension_p5"]
    )
    bad_covers = {
        (0, 1): _make_b2(b2_cls, 2, 1, 1),
        (1, 3): _make_b2(b2_cls, 1, 3, 2),
        (0, 2): _make_b2(b2_cls, 1, 1, 1),
        (2, 3): _make_b2(b2_cls, 2, 1, 2),
        (3, 4): _make_b2(b2_cls, 1, -1, 1),
    }
    out = ext_fn(bad_covers)
    assert _assert_err_refusal(out, ("PATH_DEPENDENT_COVER",)) == "PATH_DEPENDENT_COVER"
    assert "(0, 3)" in out.error.message


@pytest.mark.tier2
@pytest.mark.f5
def test_p_f4_t2_03_dfm_tfq_1137_scope_fence_no_4d_spin_overclaim(e2e: Any) -> None:
    """``nonabelian_dfm`` ledger retains open imports (no TFQ-1137 overclaim)."""
    ledger_fn = e2e.require_public_api(
        "gr_l1.domain.cochain.nonabelian_dfm", ["build_residual_import_ledger"]
    )
    entries = ledger_fn()
    assert isinstance(entries, tuple)
    assert len(entries) == 5
    for entry in entries:
        comp_status = entry.completion_status.lower()
        res_imp = entry.residual_import.lower()
        assert comp_status and res_imp
        assert "spin^+(1,3" not in res_imp
        assert entry.authority_effect == "None"


@pytest.mark.tier2
@pytest.mark.f4
def test_p_f4_t2_04_exact_lp_refusals_on_invalid_inputs(e2e: Any) -> None:
    """``solve_exact_l1_quotient_checked`` refuses bool, NaN, ragged d0, <=0 weights, bad bound."""
    solve_checked = e2e.require_public_api(
        "gr_l1.domain.solvers.exact_lp", ["solve_exact_l1_quotient_checked"]
    )
    c1 = _assert_err_refusal(
        solve_checked([True, 0, 0], [[1, 0], [0, 1], [1, 1]]), ("INVALID_SCALAR",)
    )
    c2 = _assert_err_refusal(
        solve_checked([float("nan"), 0, 0], [[1, 0], [0, 1], [1, 1]]), ("INVALID_SCALAR",)
    )
    c3 = _assert_err_refusal(solve_checked([1, 0], [[1, 0], [0]]), ("RAGGED_MATRIX",))
    c4 = _assert_err_refusal(
        solve_checked([1, 0], [[1, 0], [0, 1]], weights=[0, 1]), ("NON_POSITIVE_WEIGHTS",)
    )
    c5 = _assert_err_refusal(
        solve_checked([1, 0], [[1, 0], [0, 1]], max_iterations=True), ("INVALID_BOUND",)
    )
    assert (c1, c2, c3, c4, c5) == (
        "INVALID_SCALAR",
        "INVALID_SCALAR",
        "RAGGED_MATRIX",
        "NON_POSITIVE_WEIGHTS",
        "INVALID_BOUND",
    )


@pytest.mark.tier2
@pytest.mark.f5
def test_p_f4_t2_05_second_kind_tree_change_preserves_cycle_trace_and_det(e2e: Any) -> None:
    """Spanning-tree change ``T_1 -> T_2`` preserves loop trace and determinant."""
    b2_cls = e2e.require_public_api("gr_l1.domain.cochain.nonabelian_dfm", ["B2Matrix"])
    dress_fn = e2e.require_public_api(
        "gr_l1.domain.cochain.nonabelian_dfm", ["two_stage_borel_dress"]
    )
    conn = [
        _make_b2(b2_cls, 2, 3, Fraction(1, 2)),
        _make_b2(b2_cls, 3, -1, 2),
        _make_b2(b2_cls, Fraction(1, 2), 4, 3),
        _make_b2(b2_cls, 4, 2, Fraction(1, 3)),
        _make_b2(b2_cls, Fraction(5, 2), -3, Fraction(2, 5)),
    ]
    out = _unwrap_ok(dress_fn(conn, tree_edges=(0, 2, 3), alt_tree_edges=(0, 1, 4)))
    assert out.intertwiner_exact is True
    assert out.cycle_traces_dets_invariant is True
    assert out.intertwiner_c is not None and len(out.intertwiner_c) == 4
    assert out.alt_residual is not None and len(out.alt_residual) == 5


@pytest.mark.tier2
@pytest.mark.f6
def test_p_f5_t2_01_hadamard_no_integer_inverse_and_mass_keeping_non_injective(
    e2e: Any, gr_lean4_dir: Path
) -> None:
    """Hadamard has no integer inverse, and horizon/mass-keeping reports merge states."""
    had_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_report_fibre",
        ["hadamard_integer_inverse_obstruction"],
    )
    hr_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_report_fibre",
        ["check_reversible_readback_invariance"],
    )
    had = _unwrap_ok(had_fn())
    assert had.k_squared_is_twice_identity is True
    assert had.has_integer_inverse is False

    hr = _unwrap_ok(hr_fn((0, 1, 3, 2), (0, 1, 3, 2), (0, 0, 1, 1)))
    assert hr.report_has_readback is False
    assert hr.stepped_has_readback is False
    assert hr.collision_pairs_before == 2

    hr_code = e2e.strip_lean_comments(
        _read_text(gr_lean4_dir / "GR002" / "HorizonReportFibre.lean")
    )
    assert "mass_keeping_not_injective" in hr_code
    assert "merge (1, 0) = merge (0, 1)" in hr_code


@pytest.mark.tier2
@pytest.mark.f6
def test_p_f5_t2_02_observer_strict_refinement_forbids_forward_factor(e2e: Any) -> None:
    """Strict refinement forbids forward factorization ``coarse -> fine`` while allowing reverse."""
    fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_report_fibre",
        ["check_observer_refinement_budget"],
    )
    out = _unwrap_ok(fn(3, ((0, 0, 0), (0, 0, 1), (0, 1, 2))))
    assert out.reverse_factor_exists_all is True
    assert out.forward_factor_blocked_all is True
    assert out.budget_satisfied is True
    assert len(out.step_records) == 2
    assert all(
        rec.reverse_factor_exists and rec.forward_factor_blocked for rec in out.step_records
    )

    bad_ref = fn(3, ((0, 1, 1), (0, 0, 1)))
    assert _assert_err_refusal(bad_ref, ("NOT_A_REFINEMENT",)) == "NOT_A_REFINEMENT"


@pytest.mark.tier2
@pytest.mark.f6
def test_p_f5_t2_03_observer_refinement_budget_invalid_bound_refusal(e2e: Any) -> None:
    """``check_observer_refinement_budget`` refuses invalid carrier, limit, empty & non-strict."""
    fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_report_fibre",
        ["check_observer_refinement_budget"],
    )
    for bad_n in (0, -1, True):
        assert _assert_err_refusal(
            fn(bad_n, ((0, 0), (0, 1))),
            ("INVALID_CARRIER_SIZE", "INVALID_SCALAR"),
        ) in ("INVALID_CARRIER_SIZE", "INVALID_SCALAR")
    for bad_lim in (-1, True):
        assert (
            _assert_err_refusal(
                fn(2, ((0, 0), (0, 1)), prefix_limit=bad_lim),
                ("INVALID_SCALAR",),
            )
            == "INVALID_SCALAR"
        )
    assert _assert_err_refusal(fn(2, ()), ("EMPTY_STAGE_CHAIN",)) == "EMPTY_STAGE_CHAIN"
    assert (
        _assert_err_refusal(fn(3, ((0, 1, 1), (0, 0, 1))), ("NOT_A_REFINEMENT",))
        == "NOT_A_REFINEMENT"
    )
    assert (
        _assert_err_refusal(fn(2, ((0, 0), (0, 1), (0, 1))), ("NOT_STRICT_REFINEMENT",))
        == "NOT_STRICT_REFINEMENT"
    )


@pytest.mark.tier2
@pytest.mark.f4
@pytest.mark.f6
def test_p_f5_t2_04_presheaf_lp_coupling_inconsistent_overlap_positive_mismatch(
    e2e: Any,
) -> None:
    """The incompatible diamond has zero Hasse defects and positive overlap mismatch."""
    qp = _make_diamond_presheaf(e2e, compatible=False)
    report = _unwrap_ok(_call_presheaf_coupler(e2e, qp))
    assert report.mismatch.overlap_receipt.is_compatible is False
    assert report.mismatch.cech_report.zero_coboundary_norm == 0
    assert report.mismatch.overlap_mismatch_sum == Fraction(2, 1)
    assert report.mismatch.compatibility_regime == "HasseGreenOverlapRed"


@pytest.mark.tier2
@pytest.mark.f4
@pytest.mark.f6
def test_p_f5_t2_05_presheaf_lp_coupling_invalid_tolerance_refusal(e2e: Any) -> None:
    """Negative, float, or bool tolerance triggers ``Err(..., refusal=True)`` on coupling."""
    qp = _make_diamond_presheaf(e2e, compatible=True)
    cases = (
        (Fraction(-1, 2), ("INVALID_TOLERANCE",)),
        (0.1, ("FLOAT_FORBIDDEN",)),
        (True, ("INVALID_SCALAR",)),
    )
    for bad_tol, exp_codes in cases:
        res = _call_presheaf_coupler(e2e, qp, tolerance=bad_tol)
        assert _assert_err_refusal(res, exp_codes) in exp_codes


# ---------------------------------------------------------------------------
# Tier 3: Cross-Feature Pairwise Integration Tests (10 tests covering all F1..F5 pairs)
# ---------------------------------------------------------------------------


@pytest.mark.tier3
@pytest.mark.f4
@pytest.mark.f5
def test_p_t3_01_f3_f5_rust_regge_4d_receipt_coupled_to_exact_lp_and_rust_parity(
    e2e: Any, live_regge_4d: Regge4DReceipt,
) -> None:
    """Couple the live Rust receipt and exact Python Regge parity to a certified LP."""
    solve_checked = e2e.require_public_api(
        "gr_l1.domain.solvers.exact_lp", ["solve_exact_l1_quotient_checked"]
    )
    receipt = live_regge_4d
    assert receipt.authority_effect == "None"
    assert receipt.orthogonal_pentatope.volume_squared == Fraction(1, 576)
    parity = _unwrap_ok(verify_regge_4d_domain_parity(receipt))
    assert parity.freudenthal_volume_sum == Fraction(1, 24)
    assert parity.all_hinges_simple and parity.d3_d4_nilpotent
    lp_flat = _unwrap_ok(solve_checked([receipt.flat_einstein_hilbert], [[0]]))
    assert lp_flat.primal_obj == 0 and lp_flat.duality_gap == 0 and lp_flat.is_certified


@pytest.mark.tier3
@pytest.mark.f5
@pytest.mark.f6
def test_p_t3_02_f4_f5_nonabelian_dfm_local_green_global_red_to_lggr_witness(e2e: Any) -> None:
    """F4 <-> F5: ``nonabelian_dfm`` LocalGreen/GlobalRed maps onto ``LGGRWitness``."""
    b2_cls = e2e.require_public_api("gr_l1.domain.cochain.nonabelian_dfm", ["B2Matrix"])
    clf = e2e.require_public_api(
        "gr_l1.domain.cochain.nonabelian_dfm", ["classify_diamond_connection"]
    )
    lggr_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_report_fibre", ["find_lggr_witness"]
    )
    ident = _make_b2(b2_cls, 1, 0, 1)
    chord = _make_b2(b2_cls, 2, 3, Fraction(1, 2))
    v_triv = _unwrap_ok(clf([ident, ident, ident, ident, ident]))
    v_flat = _unwrap_ok(clf([ident, ident, ident, ident, chord]))
    s_triv = v_triv.classification
    s_flat = v_flat.classification
    assert s_triv == "GaugeTrivial" and s_flat == "FlatNontrivial"

    witness = _unwrap_ok(
        lggr_fn(
            (0, 1),
            lambda a, b: True,
            lambda _c: "LocalGreen",
            lambda c: s_triv if c == 0 else s_flat,
        )
    )
    assert witness is not None
    assert (witness.left, witness.right) == (0, 1)
    assert witness.local_value == "LocalGreen"
    assert (witness.global_left, witness.global_right) == ("GaugeTrivial", "FlatNontrivial")


@pytest.mark.tier3
@pytest.mark.f4
@pytest.mark.f6
def test_p_t3_03_f5_horizon_report_fibre_coupled_to_presheaf_lp_coupling(e2e: Any) -> None:
    """F5: Compare the report-fibre check with the independent overlap mismatch."""
    hr_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_report_fibre",
        ["check_reversible_readback_invariance"],
    )
    step = (0, 1, 3, 2)
    hr = _unwrap_ok(hr_fn(step, step, (0, 1, 0, 1)))
    assert dict(hr.original_fibre_sizes) == {0: 2, 1: 2}
    assert hr.fibre_sizes_preserved is True

    ok_rep = _unwrap_ok(_call_presheaf_coupler(e2e, _make_diamond_presheaf(e2e, True)))
    bad_rep = _unwrap_ok(_call_presheaf_coupler(e2e, _make_diamond_presheaf(e2e, False)))
    assert ok_rep.mismatch.overlap_mismatch_sum == 0
    assert bad_rep.mismatch.overlap_mismatch_sum == Fraction(2, 1)


@pytest.mark.tier3
@pytest.mark.f1
@pytest.mark.f3
def test_p_t3_04_f1_f2_lean_gr002_axiom_audit_and_source_triage_errata(
    e2e: Any, exp_root: Path, gr_lean4_dir: Path
) -> None:
    """F1 <-> F2: ``GR002/AxiomAudit.lean`` matches ``SOURCE_TRIAGE_2026-11-28.md`` & quarantine."""
    triage = _read_text(exp_root / "SOURCE_TRIAGE_2026-11-28.md")
    for mod in _NEW_GR002_MODULES:
        assert mod in triage
    assert "ReggeWdwCore.lean" in triage and "Quarantined" in triage
    _, stdout, stderr = _compile_gr002_lean(e2e, gr_lean4_dir)
    assert not e2e.audit_lean_axioms_output(stdout, stderr)
    assert not (gr_lean4_dir / "ReggeWdwCore.lean").exists()


@pytest.mark.tier3
@pytest.mark.f3
@pytest.mark.f5
def test_p_t3_05_f2_f3_f4_tfqm_ravera_dfm_boost_gram_and_lean4_cartan_regge(
    e2e: Any, live_ravera_dfm: RaveraDfmPillar9Receipt, gr_lean4_dir: Path
) -> None:
    """F2 <-> F3 <-> F4: Rust ``tfqm_ravera_dfm`` + Gram excess align with ``Mat2Q`` & Lean."""
    mat2_cls = e2e.require_public_api("gr_l1.domain.cochain.nonabelian_dfm", ["Mat2Q"])


    assert live_ravera_dfm.substantial_hinge_boost_plane_trace == Fraction(10, 3)
    assert live_ravera_dfm.substantial_hinge_holonomy_trace == Fraction(16, 3)
    boost = _unwrap_ok(verify_lorentz_boost_and_gram_excess_parity()).receipt
    assert boost.gram_excess_values[0] == Fraction(64, 9)

    mat_boost = _unwrap_ok(
        mat2_cls.try_new(Fraction(5, 3), Fraction(4, 3), Fraction(4, 3), Fraction(5, 3))
    )
    assert mat_boost.trace() == Fraction(10, 3)
    assert mat_boost.det() == Fraction(1, 1)

    lean_code = e2e.strip_lean_comments(
        _read_text(gr_lean4_dir / "GR002" / "RaveraDfmCartanRegge.lean")
    )
    assert "10 / 3" in lean_code and "5 / 3" in lean_code and "4 / 3" in lean_code
    _compile_gr002_lean(e2e, gr_lean4_dir)


@pytest.mark.tier3
@pytest.mark.f1
@pytest.mark.f5
def test_p_t3_06_f1_f4_residual_import_ledger_and_der12801_controls(
    e2e: Any, exp_root: Path, repo_root: Path
) -> None:
    """F1 <-> F4: 3-layer ``residual_import_ledger`` aligns with triage & ``DER-12801`` 340/40."""
    triage = _read_text(exp_root / "SOURCE_TRIAGE_2026-11-28.md")
    der_path = repo_root / "dag" / "derivations" / "12_black_holes" / "der_12801_happy_mincut.md"
    der_doc = _read_text(der_path)
    ledger_fn = e2e.require_public_api(
        "gr_l1.domain.cochain.nonabelian_dfm", ["build_residual_import_ledger"]
    )
    entries = ledger_fn()
    assert isinstance(entries, tuple) and len(entries) == 5
    assert tuple(e.import_id for e in entries) == (
        "QM-207",
        "QM-208",
        "QM-209",
        "QM-210",
        "QM-211",
    )
    assert "QM-207..211" in triage and "residual_import_ledger" in triage

    pat = re.compile(r"\b(380)\s+contiguous\s+intervals[^\n]*?\b(340)\b[^\n]*?\b(40)\b")
    m_triage = pat.search(triage)
    m_der = pat.search(der_doc)
    assert m_triage is not None, "Missing DER-12801 380/340/40 counts in SOURCE_TRIAGE"
    assert m_der is not None, "Missing DER-12801 380/340/40 counts in der_12801_happy_mincut.md"
    t_counts = tuple(int(x) for x in m_triage.groups())
    d_counts = tuple(int(x) for x in m_der.groups())
    assert t_counts == d_counts
    assert t_counts[1] + t_counts[2] == t_counts[0]


@pytest.mark.tier3
@pytest.mark.f1
@pytest.mark.f5
def test_p_t3_07_f1_f3_triage_provenance_matches_live_regge_4d_and_spin_crates(
    e2e: Any, exp_root: Path, repo_root: Path
) -> None:
    """F1 <-> F3: ``SOURCE_TRIAGE_2026-11-28.md`` parameters match live ``regge_4d`` & spin."""
    triage = _read_text(exp_root / "SOURCE_TRIAGE_2026-11-28.md")
    load_fn = e2e.require_public_api(
        "gr_l1.infrastructure.rust_bridge.regge_4d_receipt",
        ["load_and_verify_regge_4d_receipt"],
    )
    receipt = _unwrap_ok(load_fn())
    assert str(receipt.closed_s4_vertices) in triage and str(receipt.closed_s4_pentatopes) in triage
    assert "MAX_CELLS = 16" in triage
    assert "64/9" in triage or "(4*beta / (1 - beta^2))^2" in triage
    assert e2e.load_regge_4d_fixture(repo_root)["closed_s4"]["pentatopes"] == 240


@pytest.mark.tier3
@pytest.mark.f3
@pytest.mark.f4
def test_p_t3_08_f2_f5_regge_finite_action_zero_sum_and_exact_lp_vs_witten(
    e2e: Any, gr_lean4_dir: Path
) -> None:
    """F2 <-> F5: Lean zero-action ``[1, -1]`` vs ``exact_lp`` ``||[1,-1]||_1=2`` & Witten."""
    solve_checked = e2e.require_public_api(
        "gr_l1.domain.solvers.exact_lp", ["solve_exact_l1_quotient_checked"]
    )
    lp_res = _unwrap_ok(solve_checked([1, -1], [[0], [0]]))
    assert lp_res.primal_obj == Fraction(2) and lp_res.duality_gap == 0
    assert sum([1, -1]) == 0
    rfa_code = e2e.strip_lean_comments(
        _read_text(gr_lean4_dir / "GR002" / "ReggeFiniteAction.lean")
    )
    witten_code = e2e.strip_lean_comments(
        _read_text(gr_lean4_dir / "GR002" / "WittenSpectralPairing.lean")
    )
    assert "zero_action_does_not_imply_flat" in rfa_code
    assert "zero_index_with_ground_modes" in witten_code
    _compile_gr002_lean(e2e, gr_lean4_dir)


@pytest.mark.tier3
@pytest.mark.f3
@pytest.mark.f5
def test_p_t3_09_f2_f4_lean_cartan_regge_and_nonabelian_dfm_triangle(
    e2e: Any, gr_lean4_dir: Path
) -> None:
    """F2 <-> F4: Lean ``TFQ-1100`` triangle pairs with ``spanning_tree_gauge_fix``."""
    lean_code = e2e.strip_lean_comments(
        _read_text(gr_lean4_dir / "GR002" / "RaveraDfmCartanRegge.lean")
    )
    assert "spanning_tree_nonabelian_mat2_factorization" in lean_code
    assert "scopeFence_tfq1137_open" in lean_code
    _compile_gr002_lean(e2e, gr_lean4_dir)

    mat2_cls = e2e.require_public_api("gr_l1.domain.cochain.nonabelian_dfm", ["Mat2Q"])
    gauge_fix = e2e.require_public_api(
        "gr_l1.domain.cochain.nonabelian_dfm", ["spanning_tree_gauge_fix"]
    )
    u01 = _unwrap_ok(mat2_cls.try_new(2, 1, 0, 1))
    u12 = _unwrap_ok(mat2_cls.try_new(1, 3, 1, 4))
    u02 = _unwrap_ok(mat2_cls.try_new(3, 2, 1, 1))
    res = _unwrap_ok(
        gauge_fix(3, ((0, 1), (1, 2), (0, 2)), [u01, u12, u02], tree_edges=(0, 1), root=0)
    )
    expected_chord = _b2_inv(u01).mul(_b2_inv(u12)).mul(u02)
    cyclic_chord = u02.mul(_b2_inv(u01).mul(_b2_inv(u12)))
    assert res.tree_edges_trivial is True
    assert res.residual_edges[0] == mat2_cls.identity()
    assert res.residual_edges[1] == mat2_cls.identity()
    assert res.residual_edges[2] == expected_chord
    assert expected_chord.trace() == cyclic_chord.trace()
    assert expected_chord.det() == cyclic_chord.det()
    assert expected_chord.det() == u02.det() / (u12.det() * u01.det())


@pytest.mark.tier3
@pytest.mark.f1
@pytest.mark.f4
@pytest.mark.f6
def test_p_t3_10_f1_f5_triage_horizon_lggr_scope_and_presheaf_lp(
    e2e: Any, exp_root: Path
) -> None:
    """F1 <-> F5: Triage scope fences align with ``check_observer_refinement_budget`` & LP."""
    triage = _read_text(exp_root / "SOURCE_TRIAGE_2026-11-28.md")
    for tok in ("DER-12800", "12802", "WorldLGGRWitness", "ScopeFence"):
        assert tok in triage, f"Missing {tok!r} in SOURCE_TRIAGE_2026-11-28.md"

    budget_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_report_fibre",
        ["check_observer_refinement_budget"],
    )
    run_3d = e2e.require_public_api(
        "gr_l1.application.pipelines.presheaf_lp_coupling",
        ["run_3d_s3_presheaf_lp_coupling"],
    )
    budget = _unwrap_ok(budget_fn(3, ((0, 0, 0), (0, 0, 1), (0, 1, 2))))
    assert budget.budget_satisfied is True
    assert budget.scope_fence.frozen_directed_colimit_claimed is False
    assert budget.scope_fence.topology_or_physics_claimed is False
    assert budget.scope_fence.authority_effect == "None"

    rep = _unwrap_ok(run_3d(compatible=False))
    assert rep.mismatch.compatibility_regime == "HasseGreenOverlapRed"
    assert rep.mismatch.overlap_receipt.is_compatible is False


# ---------------------------------------------------------------------------
# Tier 4: Real-World Application Scenarios (5 end-to-end workflows)
# ---------------------------------------------------------------------------


@pytest.mark.tier4
@pytest.mark.f3
@pytest.mark.f4
@pytest.mark.f5
def test_p_t4_01_s4_regge_freudenthal_refinement_lean_zero_action_and_exact_lp(
    e2e: Any, live_regge_4d: Regge4DReceipt, gr_lean4_dir: Path
) -> None:
    """T4-1: Live ``S^4`` Regge + 1-to-16 refinement + ``ReggeFiniteAction`` + ``exact_lp``."""
    solve_checked = e2e.require_public_api(
        "gr_l1.domain.solvers.exact_lp", ["solve_exact_l1_quotient_checked"]
    )
    receipt = live_regge_4d
    assert receipt.closed_s4_vertices == 32 and receipt.closed_s4_pentatopes == 240
    assert receipt.refinement_children == 16 and receipt.refinement_volume_conserved is True

    _compile_gr002_lean(e2e, gr_lean4_dir)
    lp_res = _unwrap_ok(solve_checked([1, -1], [[0], [0]]))
    assert lp_res.primal_obj == Fraction(2) and lp_res.duality_gap == 0
    assert lp_res.is_certified is True


@pytest.mark.tier4
@pytest.mark.f4
@pytest.mark.f5
def test_p_t4_02_cartan_regge_dfm_b2_borel_p5_bianchi_and_fingerprinted_pipeline(
    e2e: Any, live_ravera_dfm: RaveraDfmPillar9Receipt
) -> None:
    """T4-2: Cartan-Regge ``16/3`` + Borel ``B_2(Q)`` + ``P_5`` Bianchi + ``Pipeline``."""
    b2_cls = e2e.require_public_api("gr_l1.domain.cochain.nonabelian_dfm", ["B2Matrix"])
    mat2_cls = e2e.require_public_api("gr_l1.domain.cochain.nonabelian_dfm", ["Mat2Q"])
    chains_fn = e2e.require_public_api("gr_l1.domain.cochain.nonabelian_dfm", ["poset_p5_chains"])
    dress_fn = e2e.require_public_api(
        "gr_l1.domain.cochain.nonabelian_dfm", ["two_stage_borel_dress"]
    )
    p5_fn = e2e.require_public_api(
        "gr_l1.domain.cochain.nonabelian_dfm", ["p5_dga_bianchi_residual"]
    )
    bag_cls = e2e.require_public_api("gr_l1.application.pipelines.certified", ["FingerprintedBag"])
    step_cls = e2e.require_public_api("gr_l1.application.pipelines.certified", ["Step"])
    pipe_cls = e2e.require_public_api("gr_l1.application.pipelines.certified", ["Pipeline"])

    tr4 = live_ravera_dfm.substantial_hinge_holonomy_trace
    assert tr4 == Fraction(16, 3)

    conn = [
        _make_b2(b2_cls, 2, 3, Fraction(1, 2)),
        _make_b2(b2_cls, 3, -1, 2),
        _make_b2(b2_cls, Fraction(1, 2), 4, 3),
        _make_b2(b2_cls, 4, 2, Fraction(1, 3)),
        _make_b2(b2_cls, Fraction(5, 2), -3, Fraction(2, 5)),
    ]
    dress_out = _unwrap_ok(dress_fn(conn, tree_edges=(0, 2, 3), alt_tree_edges=(0, 1, 4)))
    assert dress_out.factorization_matches_full_dressing is True
    assert dress_out.intertwiner_exact is True
    assert dress_out.cycle_traces_dets_invariant is True

    a_cochain, gauge_u = _make_p5_cochain_and_gauge(mat2_cls, b2_cls, chains_fn(1))
    p5_out = _unwrap_ok(p5_fn(a_cochain, vertex_gauge=gauge_u))
    assert p5_out.bianchi_is_zero is True
    assert p5_out.gauged_covariance_exact is True
    assert p5_out.gauged_bianchi_is_zero is True

    bag0 = bag_cls(
        name="dfm_cert",
        entries=(
            ("tr4", str(tr4)),
            ("intertwiner_exact", str(dress_out.intertwiner_exact).lower()),
        ),
    )
    pipe = pipe_cls(
        name="dfm_pipeline",
        steps=[
            step_cls(
                name="record_bianchi",
                transform=lambda b: bag_cls(
                    name=b.name,
                    entries=b.entries + (("p5_bianchi_zero", str(p5_out.bianchi_is_zero).lower()),),
                ),
            )
        ],
    )
    final_bag, certs = _unwrap_ok(pipe.run_checked(bag0))
    assert len(certs) == 1 and certs[0].verify_against(bag0, final_bag) is True


@pytest.mark.tier4
@pytest.mark.f3
@pytest.mark.f4
@pytest.mark.f6
def test_p_t4_03_horizon_report_fibre_quantum_presheaf_and_presheaf_lp_coupling(
    e2e: Any, gr_lean4_dir: Path
) -> None:
    """T4-3: Horizon fibre + Hadamard obstruction + ``QuantumPresheaf`` + LP coupling."""
    hr_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_report_fibre",
        ["check_reversible_readback_invariance"],
    )
    had_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_report_fibre",
        ["hadamard_integer_inverse_obstruction"],
    )

    step = (0, 1, 3, 2)
    hr = _unwrap_ok(hr_fn(step, step, (0, 1, 0, 1)))
    assert dict(hr.original_fibre_sizes) == {0: 2, 1: 2}
    assert hr.fibre_sizes_preserved is True
    had = _unwrap_ok(had_fn())
    assert had.k_squared_is_twice_identity is True and had.has_integer_inverse is False

    qp = _make_diamond_presheaf(e2e, compatible=False)
    rep_bad = _unwrap_ok(_call_presheaf_coupler(e2e, qp))
    assert rep_bad.mismatch.overlap_receipt.is_compatible is False
    assert rep_bad.mismatch.cech_report.zero_coboundary_norm == 0
    assert rep_bad.mismatch.overlap_mismatch_sum == Fraction(2, 1)
    _compile_gr002_lean(e2e, gr_lean4_dir)


@pytest.mark.tier4
@pytest.mark.f3
@pytest.mark.f5
@pytest.mark.f6
def test_p_t4_04_lggr_observer_refinement_budget_scope_fence_and_witten_pairing(
    e2e: Any, gr_lean4_dir: Path
) -> None:
    """T4-4: LGGR witness + ``n^2`` observer refinement + ``ScopeFence`` + Witten pairing."""
    lggr_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_report_fibre", ["find_lggr_witness"]
    )
    budget_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_report_fibre", ["check_observer_refinement_budget"]
    )
    witness = _unwrap_ok(
        lggr_fn((0, 1, 2, 3), lambda x, y: (x % 2) == (y % 2), lambda x: x % 2, lambda x: x)
    )
    assert witness is not None and witness.global_left != witness.global_right

    budget = _unwrap_ok(budget_fn(4, ((0, 0, 0, 0), (0, 0, 1, 1), (0, 1, 2, 3))))
    assert budget.max_budget == 16
    assert budget.steps == 2
    assert budget.budget_satisfied is True
    assert budget.reverse_factor_exists_all is True
    assert budget.forward_factor_blocked_all is True

    obs_code = e2e.strip_lean_comments(
        _read_text(gr_lean4_dir / "GR002" / "ObserverRefinementAndLGGR.lean")
    )
    wit_code = e2e.strip_lean_comments(
        _read_text(gr_lean4_dir / "GR002" / "WittenSpectralPairing.lean")
    )
    assert "ScopeFence" in obs_code and "zero_index_with_ground_modes" in wit_code
    _compile_gr002_lean(e2e, gr_lean4_dir)


@pytest.mark.tier4
@pytest.mark.f1
@pytest.mark.f3
@pytest.mark.f4
@pytest.mark.f5
@pytest.mark.f6
def test_p_t4_05_full_governance_clean_arch_ruff_mypy_quality_gate_and_provenance(
    e2e: Any, exp_root: Path, repo_root: Path, gr_lean4_dir: Path, source_inventory: Path
) -> None:
    """T4-5: Full Clean-Arch AST, ruff, mypy strict, quality gate, quarantine & provenance."""
    ast_violations = e2e.check_domain_purity_ast(exp_root)
    assert not ast_violations, "Clean Architecture violations:\n" + "\n".join(ast_violations)

    ruff_proc = e2e.run_ruff_check(["src", "code/tests"], cwd=exp_root)
    assert ruff_proc.returncode == 0, f"ruff failed:\n{ruff_proc.stdout}\n{ruff_proc.stderr}"

    mypy_proc = e2e.run_mypy_check(["src/gr_l1/domain", "src/gr_l1/application"], cwd=exp_root)
    assert mypy_proc.returncode == 0, f"mypy failed:\n{mypy_proc.stdout}\n{mypy_proc.stderr}"

    gate_script = (
        repo_root
        / ".agents"
        / "skills"
        / "techne-code-python-tester"
        / "scripts"
        / "test_quality_gate.py"
    )
    gate_proc = subprocess.run(
        [*e2e.py312_command(), str(gate_script), "code/tests"],
        cwd=str(exp_root),
        env=e2e.build_clean_env(),
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=120.0,
        check=False,
    )
    assert gate_proc.returncode == 0, (
        f"test_quality_gate.py failed:\n{gate_proc.stdout}\n{gate_proc.stderr}"
    )

    assert not (gr_lean4_dir / "ReggeWdwCore.lean").exists()
    assert not (exp_root / "archive").exists()
    assert not (exp_root / "GR_review_and_experiments_2026-11-26.zip").exists()
    rows, backslashes = _parse_inventory_section3(_read_text(source_inventory))
    assert len(rows) == 733 and backslashes == 0
