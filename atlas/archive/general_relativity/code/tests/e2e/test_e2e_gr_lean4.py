"""Opaque-box E2E tests for Feature Area F3: GR ``lean4/`` Core Lean 4.33.0 formalizations.

Derived from ``GR_REVIEW_2026-11-26.md`` §§3.3–3.4, §§5.1–5.5 and ``PROJECT.md`` Feature 10.
AuthorityEffect: None.
"""

from __future__ import annotations

import re
from pathlib import Path
from typing import Any

import pytest


def _all_lean_files(gr_lean4_dir: Path) -> list[Path]:
    files = [
        p
        for p in sorted(gr_lean4_dir.rglob("*.lean"))
        if ".lake" not in p.parts and p.name != "lakefile.lean"
    ]
    if not files:
        raise AssertionError(f"No .lean files found under {gr_lean4_dir}")
    return files


def _find_module(gr_lean4_dir: Path, stem: str) -> Path:
    candidates = [
        gr_lean4_dir / "GR002" / f"{stem}.lean",
        gr_lean4_dir / f"{stem}.lean",
    ]
    for cand in candidates:
        if cand.is_file():
            return cand
    matches = [p for p in _all_lean_files(gr_lean4_dir) if p.stem == stem]
    if matches:
        return matches[0]
    raise AssertionError(f"Missing Lean module {stem}.lean under {gr_lean4_dir}")


_LAKE_CACHE: dict[Path, list[tuple[Path, str, str]]] = {}


def _has_lakefile(gr_lean4_dir: Path) -> bool:
    return (gr_lean4_dir / "lakefile.toml").is_file() or (
        gr_lean4_dir / "lakefile.lean"
    ).is_file()


def _local_lean_paths(gr_lean4_dir: Path) -> list[Path]:
    lake_lib = gr_lean4_dir / ".lake" / "build" / "lib" / "lean"
    if lake_lib.is_dir():
        return [lake_lib, gr_lean4_dir]
    return [gr_lean4_dir]


def _compile_all_lean(e2e: Any, gr_lean4_dir: Path) -> list[tuple[Path, str, str]]:
    """Build all targets via Lake (if configured) and run AxiomAudit/Lean once per session."""
    if gr_lean4_dir in _LAKE_CACHE:
        return _LAKE_CACHE[gr_lean4_dir]
    if _has_lakefile(gr_lean4_dir):
        lake_proc = e2e.run_lake_build(gr_lean4_dir)
        assert lake_proc.returncode == 0, (
            f"lake build failed in {gr_lean4_dir}:\n{lake_proc.stdout}\n{lake_proc.stderr}"
        )
        audit_target = gr_lean4_dir / "GR002" / "AxiomAudit.lean"
        if not audit_target.is_file():
            audit_target = _find_module(gr_lean4_dir, "GR002")
        audit_proc = e2e.run_lake_env_lean(audit_target, project_dir=gr_lean4_dir)
        assert audit_proc.returncode == 0, (
            f"lake env lean {audit_target.name} failed:\n"
            f"{audit_proc.stdout}\n{audit_proc.stderr}"
        )
        outputs = [(audit_target, audit_proc.stdout, audit_proc.stderr)]
        _LAKE_CACHE[gr_lean4_dir] = outputs
        return outputs
    lean_paths = _local_lean_paths(gr_lean4_dir)
    outputs = []
    for lean_file in _all_lean_files(gr_lean4_dir):
        proc = e2e.run_lean(lean_file, cwd=gr_lean4_dir, extra_lean_path=lean_paths)
        assert proc.returncode == 0, (
            f"lean {lean_file.relative_to(gr_lean4_dir)} failed:\n{proc.stdout}\n{proc.stderr}"
        )
        outputs.append((lean_file, proc.stdout, proc.stderr))
    _LAKE_CACHE[gr_lean4_dir] = outputs
    return outputs


# ---------------------------------------------------------------------------
# Tier 1: Isolated Happy-Path Tests (7)
# ---------------------------------------------------------------------------


@pytest.mark.tier1
@pytest.mark.f3
def test_f3_t1_lean_toolchain_4_33_0_and_all_modules_compile(
    e2e: Any, gr_lean4_dir: Path, repo_root: Path
) -> None:
    """Root ``lean-toolchain`` is v4.33.0 and all ``lean4/`` modules compile cleanly."""
    toolchain = (repo_root / "lean-toolchain").read_text(encoding="utf-8").strip()
    assert "4.33.0" in toolchain, f"Expected Lean 4.33.0 toolchain, got {toolchain!r}"
    lean_files = _all_lean_files(gr_lean4_dir)
    assert len(lean_files) >= 7, f"Expected at least 7 Lean modules, found {len(lean_files)}"
    _compile_all_lean(e2e, gr_lean4_dir)


@pytest.mark.tier1
@pytest.mark.f3
def test_f3_t1_zero_mathlib_zero_sorry_standard_axioms_only(
    e2e: Any, gr_lean4_dir: Path
) -> None:
    """All ``lean4/`` modules use Core Lean 4 only, zero sorry/custom axioms."""
    for lean_file in _all_lean_files(gr_lean4_dir):
        src_issues = e2e.audit_lean_file_source(lean_file)
        assert not src_issues, "Source audit failed: " + "; ".join(src_issues)
    for lean_file, stdout, stderr in _compile_all_lean(e2e, gr_lean4_dir):
        ax_issues = e2e.audit_lean_axioms_output(stdout, stderr)
        assert not ax_issues, f"{lean_file.name}: " + "; ".join(ax_issues)


@pytest.mark.tier1
@pytest.mark.f3
def test_f3_t1_regge_deficit_boundary_turning_2pi(e2e: Any, gr_lean4_dir: Path) -> None:
    """``ReggeDeficit.lean`` proves 2*pi boundary-turning total independent of R."""
    regge_file = _find_module(gr_lean4_dir, "ReggeDeficit")
    text = regge_file.read_text(encoding="utf-8")
    code = e2e.strip_lean_comments(text)
    assert not e2e.audit_lean_file_source(regge_file)
    assert re.search(r"(?m)^\s*theorem\s+\w*(?:turning|total_turning)\w*\b", code), (
        "ReggeDeficit.lean must declare a theorem proving 2*pi boundary-turning total"
    )
    _compile_all_lean(e2e, gr_lean4_dir)


@pytest.mark.tier1
@pytest.mark.f3
def test_f3_t1_linear_energy_c0_flat_ray_and_convexity(e2e: Any, gr_lean4_dir: Path) -> None:
    """``LinearEnergy.lean`` proves c>0 origin min, c=0 flat ray, and convexity scope."""
    le_file = _find_module(gr_lean4_dir, "LinearEnergy")
    code = e2e.strip_lean_comments(le_file.read_text(encoding="utf-8"))
    assert "linear_energy_has_origin_minimum" in code
    assert "fixed_carrier_quotient_homogeneity" in code
    assert any(
        tok in code.lower() for tok in ("flat_ray", "c_zero", "phi_zero", "zero_ray", "= 0")
    ) and ("convex" in le_file.read_text(encoding="utf-8").lower()), (
        "LinearEnergy.lean must include explicit Phi_omega = 0 flat-ray theorem and convexity note"
    )
    _compile_all_lean(e2e, gr_lean4_dir)


@pytest.mark.tier1
@pytest.mark.f3
def test_f3_t1_existing_algebraic_theorems_preserved(e2e: Any, gr_lean4_dir: Path) -> None:
    """Core Lean 4 versions of HodgeDiracSUSY, HodgeSplitC3, PonzanoRegge6j, TopDim compile."""
    expected = {
        "HodgeDiracSUSY": ("d1_d0_nilpotent", "delta1_is_3_identity"),
        "HodgeSplitC3": ("e0_split_inflation", "e1_split_inflation", "e2_split_inflation"),
        "PonzanoRegge6j": ("racah_sum_is_96", "regular_fixture_arithmetic_equals_one_sixth"),
        "TopDimensionVanishing": (
            "cochain_dim_zero_above_top",
            "dim_3_cochains_vanish_on_2_complex",
        ),
    }
    for mod_name, thms in expected.items():
        mod_path = _find_module(gr_lean4_dir, mod_name)
        code = e2e.strip_lean_comments(mod_path.read_text(encoding="utf-8"))
        for thm in thms:
            assert re.search(rf"(?m)^\s*theorem\s+{re.escape(thm)}\b", code), (
                f"{mod_path.name} missing preserved theorem {thm!r}"
            )
    _compile_all_lean(e2e, gr_lean4_dir)


@pytest.mark.tier1
@pytest.mark.f3
def test_f3_t1_new_core_lean4_restriction_loss_and_nonlinear_lemmas(
    e2e: Any, gr_lean4_dir: Path
) -> None:
    """``lean4/`` adds Core Lean 4 theorems for restriction contractivity, loss, and l1 bound."""
    combined = "\n".join(
        e2e.strip_lean_comments(p.read_text(encoding="utf-8"))
        for p in _all_lean_files(gr_lean4_dir)
    )
    assert re.search(r"(?im)^\s*theorem\s+\w*(?:restriction|contractiv)\w*\b", combined), (
        "Missing Core Lean 4 theorem for restriction contractivity Phi_K(i* w') <= Phi_{K'}(w')"
    )
    assert re.search(r"(?im)^\s*theorem\s+\w*(?:cocycle|loss)\w*\b", combined), (
        "Missing Core Lean 4 theorem for compositional loss cocycle L_{G o F}"
    )
    assert re.search(
        r"(?im)^\s*theorem\s+\w*(?:conditional|lower_bound|no_root)\w*\b", combined
    ), "Missing Core Lean 4 theorem for conditional nonlinear l1 lower bound"
    _compile_all_lean(e2e, gr_lean4_dir)


@pytest.mark.tier1
@pytest.mark.f3
def test_f3_t1_new_core_lean4_lorentz_gram_bianchi_schlafli_lemmas(
    e2e: Any, gr_lean4_dir: Path
) -> None:
    """``lean4/`` adds Core Lean 4 Lorentz obstruction, Gram/Schur, and Bianchi/PR lemmas."""
    combined = "\n".join(
        e2e.strip_lean_comments(p.read_text(encoding="utf-8"))
        for p in _all_lean_files(gr_lean4_dir)
    )
    assert re.search(r"(?im)^\s*theorem\s+\w*(?:lorentz|conj_invariant)\w*\b", combined), (
        "Missing Core Lean 4 Lorentz-norm obstruction theorem (BNB^{-1} = 2N)"
    )
    assert re.search(r"(?im)^\s*theorem\s+\w*(?:schur|gram)\w*\b", combined), (
        "Missing Core Lean 4 Gram/Schur completeness theorem"
    )
    assert re.search(
        r"(?im)^\s*theorem\s+\w*(?:roberts_exterior|discrete_path|monotone|bianchi|phase_closure)\w*\b",
        combined,
    ), "Missing Core Lean 4 finite Bianchi/Schlafli/Ponzano-Regge/phase-closure theorem"
    _compile_all_lean(e2e, gr_lean4_dir)


# ---------------------------------------------------------------------------
# Tier 2: Boundary, Corner & Negative-Control Tests (6)
# ---------------------------------------------------------------------------


@pytest.mark.tier2
@pytest.mark.f3
def test_f3_t2_regge_deficit_2pi_plus_6piR_not_true_deficit(
    e2e: Any, gr_lean4_dir: Path
) -> None:
    """Negative control: ``ReggeDeficit.lean`` does not label 2pi+6piR as true total deficit."""
    regge_file = _find_module(gr_lean4_dir, "ReggeDeficit")
    text = regge_file.read_text(encoding="utf-8")
    code = e2e.strip_lean_comments(text)
    if re.search(r"theorem\s+total_deficit_formula\b", code):
        match = re.search(r"theorem\s+total_deficit_formula[\s\S]*?:=", code)
        sig = match.group(0) if match else ""
        assert "6 * Real.pi * (R" not in sig and "6 * pi * R" not in sig, (
            "total_deficit_formula still equates true deficit to 2*pi + 6*pi*R"
        )
    if "6 + 18 * R" in code or "18 * R" in code:
        assert "artifact" in text.lower() or "naive" in text.lower(), (
            "Any retained 6 + 18*R formula must be explicitly named/documented as naive artifact"
        )


@pytest.mark.tier2
@pytest.mark.f3
def test_f3_t2_linear_energy_c0_non_uniqueness_boundary(
    e2e: Any, gr_lean4_dir: Path, tmp_path: Path
) -> None:
    """Boundary probe imports ``GR002.LinearEnergy`` and verifies c=0 non-uniqueness in Lean 4."""
    le_file = _find_module(gr_lean4_dir, "LinearEnergy")
    le_code = e2e.strip_lean_comments(le_file.read_text(encoding="utf-8"))
    assert not e2e.audit_lean_file_source(le_file)
    assert re.search(r"(?m)^\s*theorem\s+flat_ray_zero_everywhere\b", le_code), (
        "LinearEnergy.lean missing theorem flat_ray_zero_everywhere"
    )
    assert re.search(r"(?m)^\s*theorem\s+flat_ray_all_minimizers\b", le_code), (
        "LinearEnergy.lean missing theorem flat_ray_all_minimizers"
    )
    _compile_all_lean(e2e, gr_lean4_dir)

    probe = tmp_path / "probe_c0_boundary.lean"
    probe.write_text(
        "import GR002.LinearEnergy\n\n"
        "theorem c0_non_unique_via_lib :\n"
        "    Rat.abs (1 : Rat) * (0 : Rat) = 0 ∧\n"
        "      (∀ s : Rat, Rat.abs (1 : Rat) * (0 : Rat) ≤ Rat.abs s * (0 : Rat)) ∧\n"
        "      ((1 : Rat) ≠ 0) :=\n"
        "  ⟨GR002.LinearEnergy.flat_ray_zero_everywhere 1 0 rfl,\n"
        "   fun s => GR002.LinearEnergy.flat_ray_all_minimizers 0 rfl 1 s,\n"
        "   by decide⟩\n\n"
        "#print axioms c0_non_unique_via_lib\n",
        encoding="utf-8",
    )
    if _has_lakefile(gr_lean4_dir):
        proc = e2e.run_lake_env_lean(probe, project_dir=gr_lean4_dir)
    else:
        proc = e2e.run_lean(
            probe, cwd=gr_lean4_dir, extra_lean_path=_local_lean_paths(gr_lean4_dir)
        )
    assert proc.returncode == 0, f"Core Lean 4 c=0 probe failed:\n{proc.stdout}\n{proc.stderr}"
    ax_issues = e2e.audit_lean_axioms_output(proc.stdout, proc.stderr)
    assert not ax_issues, "c=0 probe axiom issues: " + "; ".join(ax_issues)


@pytest.mark.tier2
@pytest.mark.f3
def test_f3_t2_core_only_isolation_without_mathlib(e2e: Any, gr_lean4_dir: Path) -> None:
    """``lean4/`` compiles with ``LEAN_PATH`` restricted to local Core libs (zero Mathlib)."""
    _compile_all_lean(e2e, gr_lean4_dir)
    manifest = gr_lean4_dir / "lake-manifest.json"
    if manifest.is_file():
        assert "mathlib" not in manifest.read_text(encoding="utf-8").lower()
    lean_paths = _local_lean_paths(gr_lean4_dir)
    root_mod = _find_module(gr_lean4_dir, "GR002")
    proc = e2e.run_lean(root_mod, cwd=gr_lean4_dir, extra_lean_path=lean_paths)
    assert proc.returncode == 0, (
        f"GR002.lean failed under Core-only LEAN_PATH:\n{proc.stdout}\n{proc.stderr}"
    )


@pytest.mark.tier2
@pytest.mark.f3
def test_f3_t2_negative_control_rejects_sorry_and_custom_axiom_snippets(
    e2e: Any, tmp_path: Path
) -> None:
    """Negative control: Lean audit helpers catch and reject ``sorry`` and custom ``axiom``."""
    sorry_file = tmp_path / "bad_sorry.lean"
    sorry_file.write_text("theorem bad : 1 = 2 := by sorry\n", encoding="utf-8")
    axiom_file = tmp_path / "bad_axiom.lean"
    axiom_file.write_text(
        "axiom fake : False\ntheorem bad : False := fake\n#print axioms bad\n",
        encoding="utf-8",
    )
    assert e2e.audit_lean_file_source(sorry_file), "Source audit failed to flag sorry"
    assert e2e.audit_lean_file_source(axiom_file), "Source audit failed to flag custom axiom"

    proc_sorry = e2e.run_lean(sorry_file, cwd=tmp_path)
    assert e2e.audit_lean_axioms_output(proc_sorry.stdout, proc_sorry.stderr), (
        "Compiler audit failed to flag sorry"
    )
    proc_axiom = e2e.run_lean(axiom_file, cwd=tmp_path)
    assert e2e.audit_lean_axioms_output(proc_axiom.stdout, proc_axiom.stderr), (
        "Compiler audit failed to flag custom axiom 'fake'"
    )


@pytest.mark.tier2
@pytest.mark.f3
def test_f3_t2_top_dimension_vanishing_boundary_k_eq_D_vs_k_gt_D(
    e2e: Any, gr_lean4_dir: Path
) -> None:
    """``TopDimensionVanishing.lean`` keeps k=D non-vanishing (1) vs k=D+1 vanishing (0)."""
    top_file = _find_module(gr_lean4_dir, "TopDimensionVanishing")
    code = e2e.strip_lean_comments(top_file.read_text(encoding="utf-8"))
    assert "num_k_simplices" in code
    assert "top_cell_exists" in code or "= 1" in code or "1 else 0" in code
    _compile_all_lean(e2e, gr_lean4_dir)


@pytest.mark.tier2
@pytest.mark.f3
def test_f3_t2_gr002_root_aggregator_imports_all_modules(
    e2e: Any, gr_lean4_dir: Path
) -> None:
    """``GR002.lean`` imports every sibling GR002 module and compiles cleanly."""
    root_mod = _find_module(gr_lean4_dir, "GR002")
    root_code = e2e.strip_lean_comments(root_mod.read_text(encoding="utf-8"))
    imported = set(re.findall(r"(?m)^\s*import\s+([A-Za-z0-9_.]+)", root_code))
    assert len(imported) >= 6, f"GR002.lean must import >= 6 modules, found {sorted(imported)}"
    _compile_all_lean(e2e, gr_lean4_dir)
