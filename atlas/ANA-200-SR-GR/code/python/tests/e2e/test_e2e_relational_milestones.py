"""Opaque-box 4-tier E2E test suite for Milestones M1-M3 (Features F1-F9).

Derived strictly from ``PROJECT.md`` Interface Contracts, ``ORIGINAL_REQUEST.md``,
and Spec Miner / Explorer specifications without reading M1-M3 internals.
AuthorityEffect: None.
"""

from __future__ import annotations

import ast
import json
import re
from collections.abc import Mapping, Sequence
from fractions import Fraction
from pathlib import Path
from typing import Any

import pytest

# ---------------------------------------------------------------------------
# Generic Contract & Result Helpers (McCabe complexity <= 10, zero B009)
# ---------------------------------------------------------------------------


def _unwrap_ok(res: Any) -> Any:
    """Assert ROP ``Ok`` when ``Result`` is returned, else return direct value."""
    if hasattr(res, "is_ok") and hasattr(res, "is_err"):
        assert res.is_ok(), f"Expected Ok result, got Err({getattr(res, 'error', res)!r})"
        return res.value
    return res


def _assert_refusal(fn: Any, *args: Any, **kwargs: Any) -> Any:
    """Verify invalid input is refused via ``Err`` or ``ValueError``/``TypeError``."""
    try:
        res = fn(*args, **kwargs)
    except (ValueError, TypeError) as exc:
        return exc
    assert hasattr(res, "is_err") and res.is_err(), (
        f"Expected refusal (Err or ValueError/TypeError), got {res!r}"
    )
    return res


def _get_field(obj: Any, candidates: Sequence[str]) -> Any:
    """Read first matching key/attribute from mapping or dataclass without B009."""
    for name in candidates:
        if isinstance(obj, Mapping) and name in obj:
            return obj[name]
        if hasattr(obj, name):
            return getattr(obj, name)
    raise AssertionError(f"Missing fields {list(candidates)} on {obj!r}")


def _as_fraction(val: Any, label: str = "value") -> Fraction:
    """Convert exact int/Fraction/str to Fraction while rejecting float and bool."""
    assert type(val) is not float, f"{label} leaked float: {val!r}"
    assert type(val) is not bool, f"{label} leaked bool: {val!r}"
    if type(val) is Fraction:
        return val
    if isinstance(val, (int, str)):
        return Fraction(val)
    raise AssertionError(f"{label} is not an exact rational scalar: {val!r}")


def _call_first_method(obj: Any, method_names: Sequence[str], *args: Any) -> Any:
    """Invoke first matching method (or read property) on object."""
    for name in method_names:
        if hasattr(obj, name):
            attr = getattr(obj, name)
            return attr(*args) if callable(attr) else attr
    raise AssertionError(f"None of methods {list(method_names)} found on {obj!r}")


def _require_complex_factory(e2e: Any) -> Any:
    """Resolve M1 intrinsic 4D Regge complex factory from ``lorentzian_regge``."""
    return e2e.require_public_api(
        "gr_l1.domain.regge.lorentzian_regge", ["IntrinsicLorentzian4Complex"]
    )


def _construct_intrinsic_4complex(
    e2e: Any,
    edge_squares: dict[tuple[int, int], Fraction],
    four_simplices: list[tuple[int, int, int, int, int]],
) -> Any:
    """Construct intrinsic 4D complex from edge_squares (no ambient coords)."""
    cls = e2e.require_public_api(
        "gr_l1.domain.regge.lorentzian_regge", ["IntrinsicLorentzian4Complex"]
    )
    return cls.from_edge_squares(edge_squares=edge_squares, four_simplices=four_simplices)


def _construct_cauchy_sandwich(
    e2e: Any,
    edge_squares: dict[tuple[int, int], Fraction],
    slice_tetrahedra: list[tuple[int, int, int, int]],
    *,
    top_vertex_map: Mapping[int, int] | None = None,
    validate_signature: bool = True,
) -> Any:
    """Construct intrinsic Cauchy sandwich purely from edge squares."""
    cls = e2e.require_public_api(
        "gr_l1.domain.regge.cauchy_sandwich", ["IntrinsicCauchySandwich4Complex"]
    )
    return cls.from_edge_squares(
        spatial_tetrahedra=slice_tetrahedra,
        edge_squares=edge_squares,
        top_vertex_map=top_vertex_map,
        validate_signature=validate_signature,
    )


def _canonical_lorentz_4simplex_squares() -> dict[tuple[int, int], Fraction]:
    """Return exact (1,3) orthochronous 4-simplex edge squares: det(G)=-1, det(cmMat)=16."""
    return {
        (0, 1): Fraction(-1),
        (0, 2): Fraction(1),
        (0, 3): Fraction(1),
        (0, 4): Fraction(1),
        (1, 2): Fraction(0),
        (1, 3): Fraction(0),
        (1, 4): Fraction(0),
        (2, 3): Fraction(2),
        (2, 4): Fraction(2),
        (3, 4): Fraction(2),
    }


def _tilted_lorentz_4simplex_squares() -> dict[tuple[int, int], Fraction]:
    """Return exact tilted (1,3) 4-simplex edge squares: det(G)=-4, det(cmMat)=64."""
    return {
        (0, 1): Fraction(-3),
        (0, 2): Fraction(1),
        (0, 3): Fraction(1),
        (0, 4): Fraction(1),
        (1, 2): Fraction(-4),
        (1, 3): Fraction(-2),
        (1, 4): Fraction(-2),
        (2, 3): Fraction(2),
        (2, 4): Fraction(2),
        (3, 4): Fraction(2),
    }


def _two_simplex_gluing_squares(tilted: bool) -> dict[tuple[int, int], Fraction]:
    """Build two glued 4-simplices (0,1,2,3,4) & (1,2,3,4,5) over spacelike tet (1,2,3,4)."""
    edges: dict[tuple[int, int], Fraction] = {
        (1, 2): Fraction(2),
        (1, 3): Fraction(2),
        (1, 4): Fraction(2),
        (2, 3): Fraction(2),
        (2, 4): Fraction(2),
        (3, 4): Fraction(2),
        (0, 1): Fraction(-1),
        (0, 2): Fraction(1),
        (0, 3): Fraction(1),
        (0, 4): Fraction(1),
        (1, 5): Fraction(-3 if tilted else -1),
        (2, 5): Fraction(1),
        (3, 5): Fraction(1),
        (4, 5): Fraction(1),
    }
    return edges


def _n4_matrix() -> list[list[Fraction]]:
    """Return canonical 4x4 null-boost witness N4 in so(3,1)."""
    return [
        [Fraction(0), Fraction(-1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
    ]


def _zero_4x4() -> list[list[Fraction]]:
    return [[Fraction(0) for _ in range(4)] for _ in range(4)]


def _so3_a_matrix() -> list[list[Fraction]]:
    return [
        [Fraction(0), Fraction(-1), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0)],
    ]


def _so3_q_matrix() -> list[list[Fraction]]:
    return [
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(3, 5), Fraction(-4, 5)],
        [Fraction(0), Fraction(4, 5), Fraction(3, 5)],
    ]


def _construct_observer_frame(e2e: Any, dim: int = 4) -> Any:
    """Construct canonical ObserverFrameTerm for 4D Lorentz or 3D SO(3)."""
    cls = e2e.require_public_api("gr_l1.domain.regge.lorentz_norm", ["ObserverFrameTerm"])
    return _unwrap_ok(cls.identity(dimension=dim))


def _extract_lean_namespace(stripped_code: str, fallback: str) -> str:
    m = re.search(r"(?m)^\s*namespace\s+([A-Za-z0-9_.]+)", stripped_code)
    return m.group(1) if m else fallback


def _unwrap_transport(res: Any) -> tuple[Any, Any]:
    """Unpack JointBoostTransportResult or 2-tuple into (X', O')."""
    if isinstance(res, tuple) and len(res) == 2:
        return res[0], res[1]
    x_p = _get_field(res, ["transformed_x", "transported_x", "x_transported", "x", "matrix"])
    o_p = _get_field(
        res,
        [
            "transported_frame",
            "transported_observer",
            "observer_transported",
            "observer_frame",
            "observer",
            "frame",
        ],
    )
    return x_p, o_p


def _normalize_kasner_report(rep: Any) -> dict[str, Any]:
    """Normalize KasnerPinchReport or flat dict into contract keys."""
    if not hasattr(rep, "steps"):
        return {
            "conformal_descends": _get_field(rep, ["conformal_descends", "ratios_descend"]),
            "metric_active_obstruction": _get_field(
                rep, ["metric_active_obstruction", "active_obstruction"]
            ),
            "min_scale_terms_count": _get_field(
                rep, ["min_scale_terms_count", "minimal_scale_terms_count"]
            ),
            "kretschmann_pairs": [],
        }
    steps = list(rep.steps)
    assert steps, f"KasnerPinchReport has no steps: {rep!r}"
    conf_ok = all(
        _find_descent_entry(s.descent_report, "weyl_anisotropy_ratio")["descends"]
        and _find_descent_entry(s.descent_report, "causal_cone_order")["descends"]
        for s in steps
    )
    k_obstructed = any(
        _find_descent_entry(s.descent_report, "kretschmann_scalar")["active_obstruction"]
        for s in steps
    )
    first_rep = steps[0].descent_report
    deficit = _get_field(first_rep, ["overall_rank_deficit"])
    k_pairs = [(Fraction(s.proper_time_t), Fraction(s.kretschmann_scalar)) for s in steps]
    return {
        "conformal_descends": conf_ok,
        "metric_active_obstruction": k_obstructed,
        "min_scale_terms_count": deficit,
        "metric_rank_deficit": rep.metric_rank_deficit,
        "lmt_rank_deficit": rep.lmt_rank_deficit,
        "kretschmann_pairs": k_pairs,
    }


def _so3_embedded_4x4(mat3: Sequence[Sequence[Fraction]], diag33: Fraction) -> list[list[Fraction]]:
    """Embed 3x3 matrix into upper-left block of 4x4 matrix with bottom-right scalar."""
    rows = [[mat3[i][j] for j in range(3)] + [Fraction(0)] for i in range(3)]
    rows.append([Fraction(0), Fraction(0), Fraction(0), diag33])
    return rows


def _extract_c12_receipt(witness: Any, prefer_complete: bool = False) -> Any:
    """Extract c2_completed_receipt or c2_incomplete_receipt from C12DescentDeficitWitness."""
    if prefer_complete:
        cand = _get_field(witness, ["c2_completed_receipt", "completed_receipt"])
        assert cand is not None, f"Expected non-None c2_completed_receipt on {witness!r}"
        return cand
    return _get_field(witness, ["c2_incomplete_receipt", "incomplete_receipt"])


_LEAN_AUDIT_CACHE: dict[Path, set[str]] = {}


def _audit_lean_module(
    e2e: Any,
    gr_lean4_dir: Path,
    stem: str,
    required_decls: Sequence[str],
    tmp_path: Path,
) -> Path:
    """Audit Lean 4 source, Std/Mathlib absence, declarations, elaboration & axioms."""
    lean_file = gr_lean4_dir / "GR002" / f"{stem}.lean"
    checked = _LEAN_AUDIT_CACHE.get(lean_file)
    needed = tuple(required_decls)
    if checked is not None and all(d in checked for d in needed):
        return lean_file
    assert lean_file.is_file(), f"Missing Lean 4 module: {lean_file}"
    src_issues = e2e.audit_lean_file_source(lean_file)
    assert not src_issues, f"{lean_file.name} source issues: {'; '.join(src_issues)}"
    raw = lean_file.read_text(encoding="utf-8")
    stripped = e2e.strip_lean_comments(raw)
    assert not re.search(r"(?m)^\s*import\s+Std\b", stripped), (
        f"{lean_file.name} contains forbidden `import Std`"
    )
    for decl in needed:
        assert decl in stripped, f"{lean_file.name} missing contracted declaration {decl!r}"
    if needed:
        ns = _extract_lean_namespace(stripped, f"GR002.{stem}")
        probe = tmp_path / f"probe_{stem}.lean"
        checks = "\n".join(
            f"#check _root_.{ns}.{d}\n#print axioms _root_.{ns}.{d}" for d in needed
        )
        probe.write_text(f"{raw}\n{checks}\n", encoding="utf-8")
        p_out = e2e.run_lake_env_lean(probe, project_dir=gr_lean4_dir)
        assert p_out.returncode == 0, (
            f"Axiom probe failed for {stem}:\n{p_out.stdout}\n{p_out.stderr}"
        )
        ax_issues = e2e.audit_lean_axioms_output(p_out.stdout, p_out.stderr)
        assert not ax_issues, f"{stem} axiom issues: {'; '.join(ax_issues)}"
    else:
        proc = e2e.run_lake_env_lean(lean_file, project_dir=gr_lean4_dir)
        assert proc.returncode == 0, (
            f"lake env lean {lean_file.name} failed:\n{proc.stdout}\n{proc.stderr}"
        )
    _LEAN_AUDIT_CACHE.setdefault(lean_file, set()).update(needed)
    return lean_file


def _run_lean_module_probe(
    e2e: Any,
    gr_lean4_dir: Path,
    tmp_path: Path,
    stem: str,
    probe_name: str,
    extra_code: str,
) -> tuple[str, str]:
    """Elaborate an isolated temp copy of ``GR002/<stem>.lean`` + ``extra_code``."""
    lean_file = gr_lean4_dir / "GR002" / f"{stem}.lean"
    assert lean_file.is_file(), f"Missing Lean 4 module: {lean_file}"
    raw = lean_file.read_text(encoding="utf-8")
    probe = tmp_path / f"{probe_name}.lean"
    probe.write_text(f"{raw}\n{extra_code}\n", encoding="utf-8")
    proc = e2e.run_lake_env_lean(probe, project_dir=gr_lean4_dir)
    assert proc.returncode == 0, (
        f"Lean module probe {probe_name} ({stem}) failed:\n{proc.stdout}\n{proc.stderr}"
    )
    ax_issues = e2e.audit_lean_axioms_output(proc.stdout, proc.stderr)
    assert not ax_issues, f"Lean module probe {probe_name} axiom issues: {'; '.join(ax_issues)}"
    return proc.stdout, proc.stderr


def _make_density_pure_0(e2e: Any) -> Any:
    gr = e2e.require_public_api("gr_l1.domain.presheaf.basic_matrix", ["GaussianRational"])
    dm = e2e.require_public_api("gr_l1.domain.presheaf.density", ["DensityMatrix"])
    return dm.from_raw(2, [gr.one(), gr.zero(), gr.zero(), gr.zero()])


def _make_density_pure_1(e2e: Any) -> Any:
    gr = e2e.require_public_api("gr_l1.domain.presheaf.basic_matrix", ["GaussianRational"])
    dm = e2e.require_public_api("gr_l1.domain.presheaf.density", ["DensityMatrix"])
    return dm.from_raw(2, [gr.zero(), gr.zero(), gr.zero(), gr.one()])


def _make_density_plus(e2e: Any) -> Any:
    gr = e2e.require_public_api("gr_l1.domain.presheaf.basic_matrix", ["GaussianRational"])
    dm = e2e.require_public_api("gr_l1.domain.presheaf.density", ["DensityMatrix"])
    half = gr.new(Fraction(1, 2), 0)
    return dm.from_raw(2, [half, half, half, half])


def _make_density_mixed_2(e2e: Any) -> Any:
    dm = e2e.require_public_api("gr_l1.domain.presheaf.density", ["DensityMatrix"])
    return dm.maximally_mixed(2)


def _make_bell_density_4(e2e: Any) -> Any:
    gr = e2e.require_public_api("gr_l1.domain.presheaf.basic_matrix", ["GaussianRational"])
    dm = e2e.require_public_api("gr_l1.domain.presheaf.density", ["DensityMatrix"])
    half = gr.new(Fraction(1, 2), 0)
    z = gr.zero()
    return dm.from_raw(
        4,
        [half, z, z, half, z, z, z, z, z, z, z, z, half, z, z, half],
    )


def _make_pauli_z_matrix(e2e: Any) -> Any:
    gr = e2e.require_public_api("gr_l1.domain.presheaf.basic_matrix", ["GaussianRational"])
    bm = e2e.require_public_api("gr_l1.domain.presheaf.basic_matrix", ["BasicMatrix"])
    return _unwrap_ok(bm.from_row_major(2, 2, [gr.one(), gr.zero(), gr.zero(), -gr.one()]))


def _make_ghz3_density_8(e2e: Any) -> Any:
    gr = e2e.require_public_api("gr_l1.domain.presheaf.basic_matrix", ["GaussianRational"])
    dm = e2e.require_public_api("gr_l1.domain.presheaf.density", ["DensityMatrix"])
    half = gr.new(Fraction(1, 2), 0)
    z = gr.zero()
    entries = [z] * 64
    entries[0] = half
    entries[7] = half
    entries[56] = half
    entries[63] = half
    return dm.from_raw(8, entries)


def _make_patch(
    e2e: Any,
    patch_id: str,
    state: Any,
    event_label: int | Sequence[int] = 0,
    boundary_terms: Any = (),
    holds_on: Sequence[str] = (),
) -> Any:
    cls = e2e.require_public_api("gr_l1.domain.presheaf.horizon_gluing", ["CausalDiamondPatch"])
    labels = (event_label,) if isinstance(event_label, int) else tuple(event_label)
    return _unwrap_ok(
        cls.try_create(
            patch_id=patch_id,
            event_labels=labels,
            local_state=state,
            boundary_terms=tuple(boundary_terms),
            holds_on=tuple(holds_on),
        )
    )


def _compute_overlap(
    e2e: Any,
    patch_a: Any,
    patch_b: Any,
    shared_effects: Mapping[str, Any] | None = None,
) -> Any:
    fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_gluing", ["compute_overlap_terms"]
    )
    return _unwrap_ok(fn(patch_a, patch_b, shared_effects=shared_effects))


def _build_patch_network(
    e2e: Any,
    patches: Sequence[Any],
    shared_effects: Mapping[str, Any] | None = None,
    supplied_terms: Sequence[str] = (),
) -> Any:
    cls = e2e.require_public_api("gr_l1.domain.presheaf.horizon_gluing", ["PatchNetwork"])
    return _unwrap_ok(
        cls.try_from_patches(
            patches, shared_effects=shared_effects, supplied_terms=supplied_terms
        )
    )


def _make_compatible_2patch_network(
    e2e: Any,
    supplied_terms: Sequence[str] = (),
) -> Any:
    bell = _make_bell_density_4(e2e)
    p0 = _make_patch(e2e, "D0", bell, (0, 1), holds_on=("overlap_01",))
    p1 = _make_patch(e2e, "D1", bell, (1, 2), holds_on=("overlap_01",))
    return _build_patch_network(e2e, [p0, p1], supplied_terms=supplied_terms)


def _make_specker_3cycle_network(e2e: Any) -> Any:
    gr = e2e.require_public_api("gr_l1.domain.presheaf.basic_matrix", ["GaussianRational"])
    dm = e2e.require_public_api("gr_l1.domain.presheaf.density", ["DensityMatrix"])
    half = gr.new(Fraction(1, 2), 0)
    z = gr.zero()
    anti = dm.from_raw(4, [z, z, z, z, z, half, z, z, z, z, half, z, z, z, z, z])
    p01 = _make_patch(e2e, "P01", anti, (0, 1), holds_on=("pair_01",))
    p12 = _make_patch(e2e, "P12", anti, (1, 2), holds_on=("pair_12",))
    p02 = _make_patch(e2e, "P02", anti, (0, 2), holds_on=("pair_02",))
    return _build_patch_network(e2e, [p01, p12, p02])


def _make_conformal_table(
    e2e: Any,
    edges: Mapping[tuple[int, int], Any],
    four_simplices: Sequence[Sequence[int]] = (),
) -> Any:
    cls = e2e.require_public_api("gr_l1.domain.regge.conformal_descent", ["ConformalEdgeTable"])
    return _unwrap_ok(cls.from_edge_squares(dict(edges), four_simplices=four_simplices))


def _make_scale_terms(
    e2e: Any,
    clock: Any = Fraction(1, 2),
    mass: Any = Fraction(3, 1),
    anchor_edge: tuple[int, int] | None = (0, 1),
    anchor_interval_sq: Fraction | None = Fraction(-1),
) -> Any:
    cls = e2e.require_public_api("gr_l1.domain.regge.conformal_descent", ["ExternalScaleTerms"])
    return _unwrap_ok(
        cls.create(
            length_scale=clock,
            time_scale=clock,
            mass_scale=mass,
            anchor_edge=anchor_edge if clock is not None else None,
            anchor_interval_sq=anchor_interval_sq if clock is not None else None,
        )
    )


_OBS_ALIASES: dict[str, tuple[str, ...]] = {
    "dihedral_angle_ratio": ("dihedral_boost_ratio", "dihedral_angle_ratio"),
    "causal_cone_order": ("causal_cone", "causal_cone_order"),
    "weyl_anisotropy_ratio": ("weyl_anisotropy_ratio",),
    "null_focusing_sign": ("null_focusing_sign",),
    "simplex_volume_sq": ("proper_volume_sq", "simplex_volume_sq"),
    "kretschmann_scalar": ("kretschmann_scalar",),
    "mass_action": ("planck_action_hbar", "mass_action"),
}

_CANONICAL_OBS: dict[str, str] = {
    "dihedral_angle_ratio": "dihedral_boost_ratio",
    "causal_cone_order": "causal_cone",
    "simplex_volume_sq": "proper_volume_sq",
    "mass_action": "planck_action_hbar",
}


def _find_descent_entry(report: Any, observable: str) -> Any:
    """Resolve matching ObservableDescentEntry from GravitationalDescentReport."""
    entries = _get_field(report, ["entries"])
    targets = _OBS_ALIASES.get(observable, (observable,))
    for entry in entries:
        kind = _get_field(entry, ["observable_kind"])
        name = str(getattr(kind, "value", kind))
        if name in targets:
            obs = _get_field(entry, ["obstruction"])
            return {
                "descends": _get_field(entry, ["descends"]),
                "active_obstruction": obs is not None,
                "zero_rel": _get_field(obs, ["zero_rel"]) if obs is not None else False,
                "is_resolved": _get_field(entry, ["descends"]),
                "entry": entry,
            }
    raise AssertionError(f"Observable {observable!r} not found in {report!r}")


def _classify_obs(
    e2e: Any,
    table: Any,
    observable: str,
    scale_terms: Any = None,
    probe_scale_factor: Fraction = Fraction(2),
    reference_edge: tuple[int, int] | None = None,
    kretschmann_numerator: Fraction | None = None,
) -> Any:
    obs_name = _CANONICAL_OBS.get(observable, observable)
    fn = e2e.require_public_api(
        "gr_l1.domain.regge.conformal_descent", ["classify_observable_descent"]
    )
    report = _unwrap_ok(
        fn(
            table,
            observables=[obs_name],
            scale_terms=scale_terms,
            reference_edge=reference_edge,
            probe_scale_factor=probe_scale_factor,
            kretschmann_numerator=kretschmann_numerator,
        )
    )
    return _find_descent_entry(report, observable)


def _canonical_conformal_lorentz_edges(
    scale: Fraction = Fraction(1),
) -> dict[tuple[int, int], Fraction]:
    return {k: scale * v for k, v in _canonical_lorentz_4simplex_squares().items()}


# ---------------------------------------------------------------------------
# Tier 1 — Feature Coverage (45 Tests: 5 per Feature F1-F9)
# ---------------------------------------------------------------------------


@pytest.mark.tier1
def test_f1_t1_intrinsic_orthochronous_lorentzian_4simplex_from_edge_squares(e2e: Any) -> None:
    """T1-F1-01: Intrinsic (1,3) 4-simplex from edge squares gives det(G)=-1, det(cm)=16."""
    cpx = _unwrap_ok(
        _construct_intrinsic_4complex(e2e, _canonical_lorentz_4simplex_squares(), [(0, 1, 2, 3, 4)])
    )
    cm_det = _as_fraction(
        _unwrap_ok(
            _call_first_method(
                cpx, ["cayley_menger_det", "simplex_cayley_menger_det"], (0, 1, 2, 3, 4)
            )
        ),
        "cayley_menger_det",
    )
    assert cm_det == Fraction(16, 1)
    sig_rep = _unwrap_ok(cpx.classify_simplex((0, 1, 2, 3, 4)))
    assert sig_rep.is_lorentzian_1_3 is True
    assert sig_rep.inertia == (1, 3, 0)
    assert sig_rep.gram_determinant == Fraction(-1, 1)


@pytest.mark.tier1
def test_f1_t1_tilted_intrinsic_lorentzian_4simplex_minors_and_causal_character(e2e: Any) -> None:
    """T1-F1-02: Tilted (1,3) 4-simplex gives det(cm)=64 and classifies timelike/spacelike/null."""
    squares = _tilted_lorentz_4simplex_squares()
    cpx = _unwrap_ok(_construct_intrinsic_4complex(e2e, squares, [(0, 1, 2, 3, 4)]))
    cm_det = _as_fraction(
        _unwrap_ok(
            _call_first_method(
                cpx, ["cayley_menger_det", "simplex_cayley_menger_det"], (0, 1, 2, 3, 4)
            )
        ),
        "cayley_menger_det",
    )
    assert cm_det == Fraction(64, 1)
    t_sig = _unwrap_ok(cpx.classify_simplex((0, 1)))
    s_sig = _unwrap_ok(cpx.classify_simplex((0, 2)))
    assert t_sig.inertia == (1, 0, 0) and t_sig.gram_determinant < Fraction(0)
    assert s_sig.inertia == (0, 1, 0) and s_sig.gram_determinant > Fraction(0)
    null_cpx = _unwrap_ok(
        _construct_intrinsic_4complex(e2e, _canonical_lorentz_4simplex_squares(), [(0, 1, 2, 3, 4)])
    )
    n_sig = _unwrap_ok(null_cpx.classify_simplex((1, 2)))
    assert n_sig.inertia == (0, 0, 1) and n_sig.gram_determinant == Fraction(0)


@pytest.mark.tier1
def test_f1_t1_glued_two_4simplices_intrinsic_hinge_boost_holonomy(e2e: Any) -> None:
    """T1-F1-03: Glued 4-simplices give zero holonomy when flat and nonzero when tilted."""
    simplices = [(0, 1, 2, 3, 4), (1, 2, 3, 4, 5)]
    flat_cpx = _unwrap_ok(
        _construct_intrinsic_4complex(e2e, _two_simplex_gluing_squares(False), simplices)
    )
    tilted_cpx = _unwrap_ok(
        _construct_intrinsic_4complex(e2e, _two_simplex_gluing_squares(True), simplices)
    )
    flat_rep = _unwrap_ok(
        _call_first_method(flat_cpx, ["hinge_boost_holonomy", "deficit_angle"], (2, 3, 4))
    )
    tilted_rep = _unwrap_ok(
        _call_first_method(tilted_cpx, ["hinge_boost_holonomy", "deficit_angle"], (2, 3, 4))
    )
    if hasattr(flat_rep, "sector_invariants"):
        flat_val = (
            flat_rep.sector_invariants[0].metric_ratio_sq
            - flat_rep.sector_invariants[1].metric_ratio_sq
        )
        tilted_val = (
            tilted_rep.sector_invariants[0].metric_ratio_sq
            - tilted_rep.sector_invariants[1].metric_ratio_sq
        )
    else:
        flat_val = _as_fraction(flat_rep, "flat_holonomy")
        tilted_val = _as_fraction(tilted_rep, "tilted_holonomy")
    assert flat_val == Fraction(0)
    assert tilted_val != Fraction(0)


@pytest.mark.tier1
def test_f1_t1_intrinsic_cauchy_sandwich_from_edge_squares_no_ambient_coords(e2e: Any) -> None:
    """T1-F1-04: Intrinsic 1+3 Cauchy sandwich validates spacelike (3,0) slice & (1,3) bulk."""
    cls = e2e.require_public_api(
        "gr_l1.domain.regge.cauchy_sandwich", ["IntrinsicCauchySandwich4Complex"]
    )
    spatial_edges = {
        (1, 2): Fraction(2),
        (1, 3): Fraction(2),
        (1, 4): Fraction(2),
        (2, 3): Fraction(2),
        (2, 4): Fraction(2),
        (3, 4): Fraction(2),
    }
    sw = _unwrap_ok(cls.from_foliation_data([(1, 2, 3, 4)], spatial_edges, dt=Fraction(1)))
    assert sw.is_spacelike_slice(0) and sw.is_spacelike_slice(1)
    assert sw.has_timelike_tracks()
    bulk_c4 = sw.lorentzian_complex
    cm_det = _as_fraction(
        _unwrap_ok(bulk_c4.cayley_menger_det(bulk_c4.cells[4][0])),
        "sandwich_cm_det",
    )
    assert cm_det > Fraction(0)
    sw_es = _unwrap_ok(_construct_cauchy_sandwich(e2e, sw.edge_squares, [(1, 2, 3, 4)]))
    assert sw_es.edge_squares == sw.edge_squares
    assert sw_es.is_spacelike_slice(0) and sw_es.is_spacelike_slice(1)
    assert sw_es.has_timelike_tracks()
    cm_det_es = _as_fraction(
        _unwrap_ok(
            sw_es.lorentzian_complex.cayley_menger_det(sw_es.lorentzian_complex.cells[4][0])
        ),
        "sandwich_edge_squares_cm_det",
    )
    assert cm_det_es == cm_det > Fraction(0)


@pytest.mark.tier1
def test_f1_t1_lean4_intrinsic_lorentzian_regge_compiles_core_only(
    e2e: Any, gr_lean4_dir: Path, tmp_path: Path
) -> None:
    """T1-F1-05: ``GR002/IntrinsicLorentzianRegge.lean`` compiles in Core Lean 4 only."""
    audited = _audit_lean_module(
        e2e, gr_lean4_dir, "IntrinsicLorentzianRegge", ["SqTable", "cmMat", "gramMat"], tmp_path
    )
    assert audited == gr_lean4_dir / "GR002" / "IntrinsicLorentzianRegge.lean"


@pytest.mark.tier1
def test_f2_t1_strong_lp_duality_lean_compiles_and_exposes_core_theorems(
    e2e: Any, gr_lean4_dir: Path, tmp_path: Path
) -> None:
    """T1-F2-01: ``GR002/StrongLPDuality.lean`` compiles and exposes all 4 strong LP theorems."""
    audited = _audit_lean_module(
        e2e,
        gr_lean4_dir,
        "StrongLPDuality",
        [
            "fm_feasibility_of_eliminated",
            "farkas_core",
            "lp_strong_duality_exists",
            "weighted_l1_strong_duality_exists",
        ],
        tmp_path,
    )
    assert audited == gr_lean4_dir / "GR002" / "StrongLPDuality.lean"


@pytest.mark.tier1
def test_f2_t1_strong_lp_duality_lean_zero_mathlib_zero_sorry(e2e: Any, gr_lean4_dir: Path) -> None:
    """T1-F2-02: ``StrongLPDuality.lean`` has zero Mathlib, Std, sorry, admit, native_decide."""
    lean_file = gr_lean4_dir / "GR002" / "StrongLPDuality.lean"
    assert lean_file.is_file(), f"Missing {lean_file}"
    assert not e2e.audit_lean_file_source(lean_file)
    stripped = e2e.strip_lean_comments(lean_file.read_text(encoding="utf-8"))
    assert not re.search(r"(?m)^\s*import\s+Std\b", stripped)


@pytest.mark.tier1
def test_f2_t1_strong_lp_duality_axioms_standard_only(
    e2e: Any, gr_lean4_dir: Path, tmp_path: Path
) -> None:
    """T1-F2-03: All 4 strong LP theorems use only {propext, Classical.choice, Quot.sound}."""
    audited = _audit_lean_module(
        e2e,
        gr_lean4_dir,
        "StrongLPDuality",
        [
            "fm_feasibility_of_eliminated",
            "farkas_core",
            "lp_strong_duality_exists",
            "weighted_l1_strong_duality_exists",
        ],
        tmp_path,
    )
    assert audited == gr_lean4_dir / "GR002" / "StrongLPDuality.lean"


@pytest.mark.tier1
def test_f2_t1_strong_lp_duality_rational_nonintegral_witness_zero_gap(
    e2e: Any, gr_lean4_dir: Path, tmp_path: Path
) -> None:
    """T1-F2-04: D=[[1],[2]], omega=[1,0] attains gap=0 via y=[1,-1/2] in Lean & Python."""
    _audit_lean_module(
        e2e, gr_lean4_dir, "StrongLPDuality", ["weighted_l1_strong_duality_exists"], tmp_path
    )
    _run_lean_module_probe(
        e2e,
        gr_lean4_dir,
        tmp_path,
        "StrongLPDuality",
        "f2_rational_witness",
        "section E2EProbes\n"
        "open GR002.ExactRat GR002.RestrictionContractivity GR002.StrongLPDuality\n"
        "private def e2eRwD : Mat 2 1 | ⟨0,_⟩,⟨0,_⟩ => 1 | ⟨1,_⟩,⟨0,_⟩ => 2\n"
        "private def e2eRwOm (i : Fin 2) : Q := if i.val = 0 then 1 else 0\n"
        "private def e2eRwW : QVec 2 := fun _ => 1\n"
        "theorem e2e_f2_t1_04_weighted_l1_inst :\n"
        "    ∃ α : QVec 1, ∃ y : QVec 2,\n"
        "      (∀ i : Fin 2, qabs (y i) ≤ e2eRwW i) ∧\n"
        "      mulVec (transpose e2eRwD) y = vzero ∧\n"
        "      repairCost (List.finRange 2) e2eRwW (mulVec e2eRwD) e2eRwOm α ="
        " dotVec y e2eRwOm := by\n"
        "  have hw : ∀ i : Fin 2, 0 ≤ e2eRwW i := by intro _; dsimp [e2eRwW]; decide\n"
        "  rcases weighted_l1_strong_duality_exists e2eRwD e2eRwW e2eRwOm hw with\n"
        "    ⟨α, y, hbox, hann, hgap, _⟩\n"
        "  exact ⟨α, y, hbox, hann, hgap⟩\n"
        "#print axioms e2e_f2_t1_04_weighted_l1_inst\n"
        "end E2EProbes\n",
    )
    solve = e2e.require_public_api(
        "gr_l1.domain.solvers.exact_lp", ["solve_exact_l1_quotient_checked"]
    )
    res = _unwrap_ok(solve([Fraction(1), Fraction(0)], [[Fraction(1)], [Fraction(2)]]))
    assert res.duality_gap == Fraction(0) and res.primal_obj == Fraction(1)
    assert list(res.dual_witness) == [Fraction(1), Fraction(-1, 2)]


@pytest.mark.tier1
def test_f2_t1_strong_lp_duality_three_cycle_unit_weights_zero_gap(
    e2e: Any, gr_lean4_dir: Path, tmp_path: Path
) -> None:
    """T1-F2-05: Oriented 3-cycle cycD, w=[1,1,1], h=[1,0,0] attains cost=1, gap=0."""
    _audit_lean_module(e2e, gr_lean4_dir, "StrongLPDuality", ["lp_strong_duality_exists"], tmp_path)
    _run_lean_module_probe(
        e2e,
        gr_lean4_dir,
        tmp_path,
        "StrongLPDuality",
        "f2_three_cycle",
        "section E2EProbes\n"
        "open GR002.ExactRat GR002.RestrictionContractivity GR002.StrongLPDuality\n"
        "private def e2eCycD : Mat 3 3\n"
        "  | ⟨0,_⟩,⟨0,_⟩ => -1 | ⟨0,_⟩,⟨1,_⟩ => 1  | ⟨0,_⟩,⟨2,_⟩ => 0\n"
        "  | ⟨1,_⟩,⟨0,_⟩ => 0  | ⟨1,_⟩,⟨1,_⟩ => -1 | ⟨1,_⟩,⟨2,_⟩ => 1\n"
        "  | ⟨2,_⟩,⟨0,_⟩ => 1  | ⟨2,_⟩,⟨1,_⟩ => 0  | ⟨2,_⟩,⟨2,_⟩ => -1\n"
        "private def e2eCycH (i : Fin 3) : Q := if i.val = 0 then 1 else 0\n"
        "private def e2eCycY : QVec 3 := fun _ => 1\n"
        "theorem e2e_f2_t1_05_three_cycle_inst :\n"
        "    dotVec e2eCycY e2eCycH = 1 ∧\n"
        "    ∃ α : QVec 3, ∃ y : QVec 3,\n"
        "      linfBound y 1 ∧\n"
        "      mulVec (transpose e2eCycD) y = vzero ∧\n"
        "      l1Norm (vsub e2eCycH (mulVec e2eCycD α)) = dotVec y e2eCycH := by\n"
        "  have hdot : dotVec e2eCycY e2eCycH = 1 := by\n"
        "    dsimp [dotVec, e2eCycY, e2eCycH, sumFin, sumOver]\n"
        "    decide\n"
        "  rcases unit_l1_strong_duality_exists e2eCycD e2eCycH with ⟨α, y, hbox, hann, hgap, _⟩\n"
        "  exact ⟨hdot, α, y, hbox, hann, hgap⟩\n"
        "#print axioms e2e_f2_t1_05_three_cycle_inst\n"
        "end E2EProbes\n",
    )
    solve = e2e.require_public_api(
        "gr_l1.domain.solvers.exact_lp", ["solve_exact_l1_quotient_checked"]
    )
    cyc_d = [[-1, 1, 0], [0, -1, 1], [1, 0, -1]]
    res = _unwrap_ok(solve([1, 0, 0], cyc_d))
    assert res.primal_obj == Fraction(1) and res.duality_gap == Fraction(0)


@pytest.mark.tier1
def test_f3_t1_observer_covariant_pairing_positive_homogeneity_and_separation(e2e: Any) -> None:
    """T1-F3-01: Phi(X; O) satisfies positive homogeneity and zero separation."""
    pair_fn = e2e.require_public_api(
        "gr_l1.domain.regge.lorentz_norm", ["observer_covariant_pairing"]
    )
    obs = _construct_observer_frame(e2e, dim=4)
    n4 = _n4_matrix()
    val1 = _as_fraction(_unwrap_ok(pair_fn(n4, obs)), "phi_n4")
    assert val1 > Fraction(0)
    scaled_n4 = [[Fraction(3, 2) * c for c in row] for row in n4]
    val_scaled = _as_fraction(_unwrap_ok(pair_fn(scaled_n4, obs)), "phi_scaled")
    assert val_scaled == Fraction(3, 2) * val1
    val_zero = _as_fraction(_unwrap_ok(pair_fn(_zero_4x4(), obs)), "phi_zero")
    assert val_zero == Fraction(0)


@pytest.mark.tier1
def test_f3_t1_joint_boost_transport_exact_invariance_over_rationals(e2e: Any) -> None:
    """T1-F3-02: Joint boost transport (X, O) -> (B X B^-1, B*O) preserves Phi identically."""
    pair_fn = e2e.require_public_api(
        "gr_l1.domain.regge.lorentz_norm", ["observer_covariant_pairing"]
    )
    trans_fn = e2e.require_public_api("gr_l1.domain.regge.lorentz_norm", ["joint_boost_transport"])
    obs = _construct_observer_frame(e2e, dim=4)
    n4 = _n4_matrix()
    base = _as_fraction(_unwrap_ok(pair_fn(n4, obs)), "phi_base")
    for t in (Fraction(1, 2), Fraction(2), Fraction(5, 3)):
        x_p, o_p = _unwrap_transport(_unwrap_ok(trans_fn(n4, obs, t)))
        transported = _as_fraction(_unwrap_ok(pair_fn(x_p, o_p)), "phi_transported")
        assert transported == base


@pytest.mark.tier1
def test_f3_t1_so3_rotation_joint_invariance_vs_untransported_2_vs_14_5(e2e: Any) -> None:
    """T1-F3-03: SO(3) joint transport stays 2 while untransported comparison yields 2 vs 14/5."""
    pair_fn = e2e.require_public_api(
        "gr_l1.domain.regge.lorentz_norm", ["observer_covariant_pairing"]
    )
    jft_fn = e2e.require_public_api(
        "gr_l1.domain.regge.lorentz_norm", ["joint_frame_transport"]
    )
    disc_fn = e2e.require_public_api(
        "gr_l1.domain.regge.lorentz_norm", ["missing_terms_discrepancy"]
    )
    base_fn = e2e.require_public_api(
        "gr_l1.domain.regge.lorentz_norm", ["frame_dependence_of_entrywise_l1"]
    )
    witness = base_fn()
    assert Fraction(witness["entrywise_l1_before"]) == Fraction(2)
    assert Fraction(witness["entrywise_l1_after_frame_rotation"]) == Fraction(14, 5)
    obs4 = _construct_observer_frame(e2e, dim=4)
    a4 = _so3_embedded_4x4(_so3_a_matrix(), Fraction(0))
    q4 = _so3_embedded_4x4(_so3_q_matrix(), Fraction(1))
    phi_a4 = _as_fraction(_unwrap_ok(pair_fn(a4, obs4)), "phi_a4")
    assert phi_a4 == Fraction(2)
    jt = _unwrap_ok(jft_fn(a4, obs4, q4))
    assert jt.is_invariant is True
    assert jt.pairing_before == Fraction(2)
    assert jt.pairing_after == Fraction(2)
    assert _as_fraction(_unwrap_ok(pair_fn(jt.transformed_x, jt.transported_frame))) == Fraction(2)
    disc = _unwrap_ok(disc_fn(a4, obs4, q4))
    disc_val = _as_fraction(
        disc
        if not isinstance(disc, Mapping) and not hasattr(disc, "discrepancy")
        else _get_field(disc, ["discrepancy", "residual", "delta", "value"]),
        "so3_discrepancy",
    )
    assert disc_val == Fraction(4, 5)


@pytest.mark.tier1
def test_f3_t1_boost_untransported_discrepancy_scales_with_t(e2e: Any) -> None:
    """T1-F3-04: Untransported boost discrepancy equals |t - 1| * Phi(N4; O)."""
    pair_fn = e2e.require_public_api(
        "gr_l1.domain.regge.lorentz_norm", ["observer_covariant_pairing"]
    )
    disc_fn = e2e.require_public_api(
        "gr_l1.domain.regge.lorentz_norm", ["missing_terms_discrepancy"]
    )
    boost_fn = e2e.require_public_api("gr_l1.domain.regge.lorentz_norm", ["lorentz_boost_matrix"])
    obs = _construct_observer_frame(e2e, dim=4)
    n4 = _n4_matrix()
    base = _as_fraction(_unwrap_ok(pair_fn(n4, obs)), "phi_base")
    for t in (Fraction(2), Fraction(4)):
        b_mat = _unwrap_ok(boost_fn(t, 4))
        res = _unwrap_ok(disc_fn(n4, obs, b_mat))
        val = _as_fraction(
            res
            if not isinstance(res, Mapping) and not hasattr(res, "discrepancy")
            else _get_field(res, ["discrepancy", "residual", "delta", "value"]),
            "boost_discrepancy",
        )
        assert val == abs(t - Fraction(1)) * base


@pytest.mark.tier1
def test_f3_t1_lean4_observer_covariant_pairing_compiles_core_only(
    e2e: Any, gr_lean4_dir: Path, tmp_path: Path
) -> None:
    """T1-F3-05: ``GR002/ObserverCovariantPairing.lean`` compiles in Core Lean 4 only."""
    audited = _audit_lean_module(
        e2e,
        gr_lean4_dir,
        "ObserverCovariantPairing",
        [
            "ObserverTerm",
            "phiObserver",
            "jointBoostAct",
            "phiObserver_joint_invariant",
            "missing_terms_discrepancy_eq",
        ],
        tmp_path,
    )
    assert audited == gr_lean4_dir / "GR002" / "ObserverCovariantPairing.lean"


@pytest.mark.tier1
def test_f4_t1_causal_diamond_patch_and_overlap_terms_exact_qi(e2e: Any) -> None:
    """T1-F4-01: CausalDiamondPatch and OverlapTerms store exact Q(i) data, AuthorityEffect=None."""
    rho_mix = _make_density_mixed_2(e2e)
    p0 = _make_patch(e2e, "D0", rho_mix, (0,))
    p1 = _make_patch(e2e, "D1", rho_mix, (0,))
    ov = _compute_overlap(e2e, p0, p1, shared_effects={"Z": _make_pauli_z_matrix(e2e)})
    assert len(ov.observer_pairings) == 1
    assert ov.observer_pairings[0][0] == "Z"
    assert _get_field(p0, ["authority_effect"]) == "None"
    assert _get_field(p1, ["authority_effect"]) == "None"
    assert _get_field(ov, ["authority_effect"]) == "None"


@pytest.mark.tier1
def test_f4_t1_observer_effect_pairing_pure_algebraic_expectation(e2e: Any) -> None:
    """T1-F4-02: Pauli-Z pairing gives 1 on |0><0| and 0 on |+><+| over GaussianRational."""
    gr = e2e.require_public_api("gr_l1.domain.presheaf.basic_matrix", ["GaussianRational"])
    pair_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.quantum_presheaf", ["try_observer_pairing"]
    )
    z_mat = _make_pauli_z_matrix(e2e)
    res0 = _unwrap_ok(pair_fn(z_mat, _make_density_pure_0(e2e)))
    res_plus = _unwrap_ok(pair_fn(z_mat, _make_density_plus(e2e)))
    assert res0.expectation == gr.new(1, 0) and res0.dim == 2
    assert res_plus.expectation == gr.new(0, 0) and res_plus.dim == 2


@pytest.mark.tier1
def test_f4_t1_consistent_bell_diamond_overlap_compatibility(e2e: Any) -> None:
    """T1-F4-03: 3-event Bell fan {0<1, 0<2} passes Hasse overlap compatibility cleanly."""
    ce = e2e.require_public_api("gr_l1.domain.presheaf.causal_set", ["CausalEvent"])
    cs = e2e.require_public_api("gr_l1.domain.presheaf.causal_set", ["CausalSet"])
    qp_cls = e2e.require_public_api("gr_l1.domain.presheaf.quantum_presheaf", ["QuantumPresheaf"])
    cset = cs.from_relations([ce(0), ce(1), ce(2)], [(0, 1), (0, 2)])
    mix = _make_density_mixed_2(e2e)
    bell = _make_bell_density_4(e2e)
    qp = qp_cls(causal_set=cset, dimensions=((0, 2), (1, 4), (2, 4)))
    qp = _unwrap_ok(qp.try_assign_state(ce(0), mix))
    qp = _unwrap_ok(qp.try_assign_state(ce(1), bell))
    qp = _unwrap_ok(qp.try_assign_state(ce(2), bell))
    receipt = _unwrap_ok(qp.try_overlap_compatibility())
    assert receipt.is_compatible is True
    assert receipt.checked_pairs == 3
    assert receipt.disagreements == ()


@pytest.mark.tier1
def test_f4_t1_overlap_terms_coordinate_relabeling_invariance(e2e: Any) -> None:
    """T1-F4-04: ObserverEffectPairing and OverlapTerms are invariant to coordinate relabeling."""
    ce = e2e.require_public_api("gr_l1.domain.presheaf.causal_set", ["CausalEvent"])
    cs = e2e.require_public_api("gr_l1.domain.presheaf.causal_set", ["CausalSet"])
    qp_cls = e2e.require_public_api("gr_l1.domain.presheaf.quantum_presheaf", ["QuantumPresheaf"])
    z_mat = _make_pauli_z_matrix(e2e)
    mix = _make_density_mixed_2(e2e)
    bell = _make_bell_density_4(e2e)
    r_a = _unwrap_ok(
        qp_cls(causal_set=cs.from_relations([ce(0, (0, 0)), ce(2, (1, 0))], [(0, 2)]))
        .assign_state(ce(0, (0, 0)), mix)
        .assign_state(ce(2, (1, 0)), bell)
        .try_overlap_compatibility()
    )
    r_b = _unwrap_ok(
        qp_cls(causal_set=cs.from_relations([ce(0, (7, 19)), ce(2, (31, 43))], [(0, 2)]))
        .assign_state(ce(0, (7, 19)), mix)
        .assign_state(ce(2, (31, 43)), bell)
        .try_overlap_compatibility()
    )
    assert r_a == r_b
    p_a0 = _make_patch(e2e, "A0", mix, (0,))
    p_a1 = _make_patch(e2e, "A1", mix, (0,))
    p_b0 = _make_patch(e2e, "B0", mix, (7,))
    p_b1 = _make_patch(e2e, "B1", mix, (7,))
    ov_a = _compute_overlap(e2e, p_a0, p_a1, shared_effects={"Z": z_mat})
    ov_b = _compute_overlap(e2e, p_b0, p_b1, shared_effects={"Z": z_mat})
    assert ov_a.observer_pairings == ov_b.observer_pairings
    assert ov_a.marginal_l1_distance == ov_b.marginal_l1_distance == Fraction(0)


@pytest.mark.tier1
def test_f4_t1_patch_network_construction_without_global_hilbert_space(e2e: Any) -> None:
    """T1-F4-05: 3-patch triangle PatchNetwork builds purely from local patches."""
    net = _make_specker_3cycle_network(e2e)
    assert len(_get_field(net, ["patches"])) == 3
    assert len(_get_field(net, ["overlaps"])) == 3


@pytest.mark.tier1
def test_f5_t1_compatible_diamond_network_zero_glue_lp_residual(e2e: Any) -> None:
    """T1-F5-01: Compatible 2-patch network yields exact phi_glue == Fraction(0, 1)."""
    glue_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_gluing", ["compute_glue_lp_residual"]
    )
    net = _make_compatible_2patch_network(e2e)
    receipt = _unwrap_ok(glue_fn(net))
    assert _as_fraction(_get_field(receipt, ["phi_glue", "residual"]), "phi_glue") == Fraction(0)


@pytest.mark.tier1
def test_f5_t1_frustrated_3cycle_compatible_overlaps_positive_glue_residual(e2e: Any) -> None:
    """T1-F5-02: Frustrated 3-cycle passes pairwise overlaps while phi_glue > 0."""
    glue_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_gluing", ["compute_glue_lp_residual"]
    )
    net = _make_specker_3cycle_network(e2e)
    receipt = _unwrap_ok(glue_fn(net))
    assert receipt.pairwise_compatible is True
    assert receipt.cech_h1_betti == 1
    assert receipt.is_globally_compatible is False
    assert _as_fraction(_get_field(receipt, ["phi_glue", "residual"]), "phi_glue") == Fraction(2)


@pytest.mark.tier1
def test_f5_t1_horizon_capacity_deficit_matches_schur_rank_6x6_witness(e2e: Any) -> None:
    """T1-F5-03: 6x6 singular Gram gives rank_product=2, schur_rank=1, min_bits>=1."""
    cap_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_gluing", ["horizon_capacity_deficit"]
    )
    net = _make_compatible_2patch_network(e2e)
    payload = e2e.singular_gram_example_payload()
    receipt = _unwrap_ok(cap_fn(net, payload["gram"], payload["product_count"]))
    assert _get_field(receipt, ["schur_rank", "additional_independent_directions"]) == 1
    assert (
        _get_field(
            receipt,
            ["min_additional_bits", "min_additional_terms_bits", "min_terms_bits", "capacity_bits"],
        )
        >= 1
    )
    assert _get_field(receipt, ["descends", "observable_descends"]) is False


@pytest.mark.tier1
def test_f5_t1_complete_product_basis_zero_deficit_allows_observable_descent(e2e: Any) -> None:
    """T1-F5-04: Complete 4x4 I_4 Gram + compatible network gives zero deficit and descends=True."""
    cap_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_gluing", ["horizon_capacity_deficit"]
    )
    net = _make_compatible_2patch_network(e2e)
    eye4 = [[Fraction(int(i == j)) for j in range(4)] for i in range(4)]
    receipt = _unwrap_ok(cap_fn(net, eye4, 4))
    glue = _get_field(receipt, ["glue_receipt"])
    assert _as_fraction(_get_field(glue, ["phi_glue", "residual"]), "phi_glue") == Fraction(0)
    assert _get_field(receipt, ["schur_rank", "additional_independent_directions"]) == 0
    assert (
        _get_field(
            receipt,
            ["min_additional_bits", "min_additional_terms_bits", "min_terms_bits", "capacity_bits"],
        )
        == 0
    )
    assert _get_field(receipt, ["descends", "observable_descends"]) is True


@pytest.mark.tier1
def test_f5_t1_lean4_patch_gluing_horizon_compiles_core_only(
    e2e: Any, gr_lean4_dir: Path, tmp_path: Path
) -> None:
    """T1-F5-05: ``GR002/PatchGluingHorizon.lean`` compiles over ``GR002.GramSchurCompleteness``."""
    lean_file = _audit_lean_module(e2e, gr_lean4_dir, "PatchGluingHorizon", ["phiGlue"], tmp_path)
    stripped = e2e.strip_lean_comments(lean_file.read_text(encoding="utf-8"))
    assert "GramSchurCompleteness" in stripped


@pytest.mark.tier1
def test_f6_t1_c12b_incomplete_bell_sector_produces_unit_schur_rank(e2e: Any) -> None:
    """T1-F6-01: C12b incomplete sector P={|00>}, C={|11>} gives S=[[1]], rank(S)=1."""
    c12_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_gluing", ["c12_descent_deficit_witness"]
    )
    cap_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_gluing", ["horizon_capacity_deficit"]
    )
    gram_2 = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
    net = _make_compatible_2patch_network(e2e)
    cap_r = _unwrap_ok(cap_fn(net, gram_2, 1))
    assert cap_r.schur_rank == 1
    assert cap_r.gram_report.complete_for_supplied_connected_preparations is False
    w = _unwrap_ok(c12_fn(include_complete_control=False))
    rec = _extract_c12_receipt(w, prefer_complete=False)
    assert _get_field(rec, ["schur_rank", "additional_independent_directions"]) == 1
    gram_rep = _get_field(rec, ["gram_report"])
    assert (
        _get_field(gram_rep, ["complete_for_supplied_connected_preparations", "complete"]) is False
    )


@pytest.mark.tier1
def test_f6_t1_c12b_enlarged_4state_product_basis_closes_deficit(e2e: Any) -> None:
    """T1-F6-02: Enlarging P to 4-state product basis closes C12b Schur deficit to 0."""
    c12_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_gluing", ["c12_descent_deficit_witness"]
    )
    cap_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_gluing", ["horizon_capacity_deficit"]
    )
    vecs = [
        [1, 0, 0, 0],
        [0, 1, 0, 0],
        [0, 0, 1, 0],
        [0, 0, 0, 1],
        [0, 0, 0, 1],
    ]
    gram_5 = [[Fraction(sum(a[k] * b[k] for k in range(4))) for b in vecs] for a in vecs]
    net = _make_compatible_2patch_network(e2e)
    cap_r = _unwrap_ok(cap_fn(net, gram_5, 4))
    assert cap_r.schur_rank == 0
    assert cap_r.gram_report.complete_for_supplied_connected_preparations is True
    w = _unwrap_ok(c12_fn(include_complete_control=True))
    rec = _extract_c12_receipt(w, prefer_complete=True)
    assert _get_field(rec, ["schur_rank", "additional_independent_directions"]) == 0
    gram_rep = _get_field(rec, ["gram_report"])
    assert (
        _get_field(gram_rep, ["complete_for_supplied_connected_preparations", "complete"]) is True
    )


@pytest.mark.tier1
def test_f6_t1_c12_two_boundary_relational_deficit_nonzero_without_bulk_container(e2e: Any) -> None:
    """T1-F6-03: Two-boundary entangled vs product boundary yields positive descent deficit."""
    c12_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_gluing", ["c12_descent_deficit_witness"]
    )
    cap_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_gluing", ["horizon_capacity_deficit"]
    )
    payload = e2e.singular_gram_example_payload()
    net = _make_compatible_2patch_network(e2e)
    cap_r = _unwrap_ok(cap_fn(net, payload["gram"], payload["product_count"]))
    assert cap_r.min_additional_bits >= 1 and cap_r.observable_descends is False
    w = _unwrap_ok(c12_fn(include_complete_control=True))
    rec = _extract_c12_receipt(w, prefer_complete=False)
    bits = _get_field(
        rec, ["min_additional_bits", "min_additional_terms_bits", "min_terms_bits", "capacity_bits"]
    )
    assert bits >= 1
    assert _get_field(rec, ["descends", "observable_descends"]) is False


@pytest.mark.tier1
def test_f6_t1_c12_supplying_boundary_terms_eliminates_descent_deficit(e2e: Any) -> None:
    """T1-F6-04: Supplying required boundary coherence Terms drops deficit to 0 and descends."""
    c12_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_gluing", ["c12_descent_deficit_witness"]
    )
    cap_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_gluing", ["horizon_capacity_deficit"]
    )
    vecs = [[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 1]]
    gram_full = [[Fraction(sum(a[k] * b[k] for k in range(3))) for b in vecs] for a in vecs]
    net_sup = _make_compatible_2patch_network(e2e, supplied_terms=("boundary_coherence",))
    cap_r = _unwrap_ok(cap_fn(net_sup, gram_full, 3))
    assert cap_r.schur_rank == 0 and cap_r.observable_descends is True
    w = _unwrap_ok(c12_fn(include_complete_control=True))
    rec = _extract_c12_receipt(w, prefer_complete=True)
    assert _get_field(rec, ["schur_rank", "additional_independent_directions"]) == 0
    assert _get_field(rec, ["descends", "observable_descends"]) is True


@pytest.mark.tier1
def test_f6_t1_c12_dag_node_claim_terms_alignment(e2e: Any, null_cone_dir: Path) -> None:
    """T1-F6-05: ``2_dag.json`` links C12 -> C12b and witness preserves bounded scope."""
    dag = json.loads((null_cone_dir / "2_dag.json").read_text(encoding="utf-8"))
    by_id = {c["id"]: c for c in dag["claims"]}
    assert "C12b" in by_id["C12"]["depends_on"]
    c12_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_gluing", ["c12_descent_deficit_witness"]
    )
    gram_fn = e2e.require_public_api("gr_l1.domain.solvers.gram_audit", ["gram_residual"])
    gram_2 = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
    g_rep = _unwrap_ok(gram_fn(gram_2, 1))
    assert g_rep["complete_for_supplied_connected_preparations"] is False
    w = _unwrap_ok(c12_fn(include_complete_control=False))
    rec = _extract_c12_receipt(w, prefer_complete=False)
    gram_rep = _get_field(rec, ["gram_report"])
    assert (
        _get_field(gram_rep, ["complete_for_supplied_connected_preparations", "complete"]) is False
    )


@pytest.mark.tier1
def test_f7_t1_conformal_edge_table_projective_equivalence_under_rescaling(e2e: Any) -> None:
    """T1-F7-01: Rescaling s2 = 3 * s1 preserves projective ratio Fraction(2,1) == Fraction(6,3)."""
    e1 = {(0, 1): Fraction(2), (0, 2): Fraction(1), (1, 2): Fraction(1)}
    e2 = {(0, 1): Fraction(6), (0, 2): Fraction(3), (1, 2): Fraction(3)}
    t1 = _make_conformal_table(e2e, e1)
    t2 = _make_conformal_table(e2e, e2)
    r1 = _as_fraction(
        _unwrap_ok(_call_first_method(t1, ["edge_ratio", "projective_ratio"], (0, 1), (0, 2))),
        "r1",
    )
    r2 = _as_fraction(
        _unwrap_ok(_call_first_method(t2, ["edge_ratio", "projective_ratio"], (0, 1), (0, 2))),
        "r2",
    )
    assert r1 == r2 == Fraction(2, 1)


@pytest.mark.tier1
def test_f7_t1_positive_rescaling_preserves_causal_order_and_signs(e2e: Any) -> None:
    """T1-F7-02: Positive rescaling lambda = 5/7 preserves all edge causal signs."""
    base = _canonical_conformal_lorentz_edges(Fraction(1))
    scaled = _canonical_conformal_lorentz_edges(Fraction(5, 7))
    t1 = _make_conformal_table(e2e, base)
    t2 = _make_conformal_table(e2e, scaled)
    c1 = _classify_obs(e2e, t1, "causal_cone_order")["entry"].quotient_value
    c2 = _classify_obs(e2e, t2, "causal_cone_order")["entry"].quotient_value
    assert c1 == c2


@pytest.mark.tier1
def test_f7_t1_external_scale_terms_supplies_clock_and_mass_ruler(e2e: Any) -> None:
    """T1-F7-03: ExternalScaleTerms supplies clock & mass scales resolving rank-3 [L,M,T]."""
    terms = _make_scale_terms(e2e, clock=Fraction(1, 2), mass=Fraction(3, 1))
    t_base = _make_conformal_table(e2e, _canonical_conformal_lorentz_edges())
    rep = _classify_obs(e2e, t_base, "simplex_volume_sq", scale_terms=terms)
    assert _get_field(rep, ["descends", "is_resolved"]) is True


@pytest.mark.tier1
def test_f7_t1_local_vs_global_positive_rescaling_quotient_classes(e2e: Any) -> None:
    """T1-F7-04: Local vertex factors lambda_u*lambda_v preserve null edges and cross-ratios."""
    e1 = {
        (0, 1): Fraction(2),
        (0, 2): Fraction(3),
        (0, 3): Fraction(0),
        (1, 2): Fraction(5),
        (1, 3): Fraction(7),
        (2, 3): Fraction(11),
    }
    lam = {0: Fraction(2), 1: Fraction(3), 2: Fraction(5), 3: Fraction(7)}
    e2 = {k: lam[k[0]] * lam[k[1]] * v for k, v in e1.items()}
    t1 = _make_conformal_table(e2e, e1)
    t2 = _make_conformal_table(e2e, e2)
    c1 = _as_fraction(
        _unwrap_ok(_call_first_method(t1, ["cross_ratio"], (0, 1), (2, 3), (0, 2), (1, 3))),
        "cross1",
    )
    c2 = _as_fraction(
        _unwrap_ok(_call_first_method(t2, ["cross_ratio"], (0, 1), (2, 3), (0, 2), (1, 3))),
        "cross2",
    )
    assert c1 == c2 == (Fraction(2) * Fraction(11)) / (Fraction(3) * Fraction(7))


@pytest.mark.tier1
def test_f7_t1_lean4_conformal_scale_descent_compiles_core_only(
    e2e: Any, gr_lean4_dir: Path, tmp_path: Path
) -> None:
    """T1-F7-05: ``GR002/ConformalScaleDescent.lean`` compiles in Core Lean 4 only."""
    audited = _audit_lean_module(
        e2e,
        gr_lean4_dir,
        "ConformalScaleDescent",
        ["ZeroRel", "ObsQuotient", "ActiveObstruction", "ExternalScaleTerms", "descend_exists_iff"],
        tmp_path,
    )
    assert audited == gr_lean4_dir / "GR002" / "ConformalScaleDescent.lean"


@pytest.mark.tier1
def test_f8_t1_scale_free_dihedral_boost_angles_and_cones_descend(e2e: Any) -> None:
    """T1-F8-01: Dihedral/boost angle ratios and causal cones descend unaltered under lambda=4."""
    simplices = [(0, 1, 2, 3, 4)]
    t1 = _make_conformal_table(e2e, _canonical_conformal_lorentz_edges(Fraction(1)), simplices)
    t2 = _make_conformal_table(e2e, _canonical_conformal_lorentz_edges(Fraction(4)), simplices)
    assert _unwrap_ok(t1.zero_rel(t2)) is True
    for obs in ("dihedral_angle_ratio", "causal_cone_order"):
        rep = _classify_obs(e2e, t1, obs, probe_scale_factor=Fraction(4))
        assert _get_field(rep, ["descends"]) is True
        assert _get_field(rep, ["active_obstruction"]) is False
        assert rep["entry"].quotient_value is not None


@pytest.mark.tier1
def test_f8_t1_discrete_weyl_anisotropy_ratio_and_null_focusing_sign_descend(e2e: Any) -> None:
    """T1-F8-02: Discrete Weyl anisotropy ratio and null focusing sign descend across scaling."""
    e1 = {(0, 1): Fraction(-1), (0, 2): Fraction(4), (0, 3): Fraction(4), (0, 4): Fraction(1)}
    e2 = {k: Fraction(4) * v for k, v in e1.items()}
    t1 = _make_conformal_table(e2e, e1)
    t2 = _make_conformal_table(e2e, e2)
    assert _unwrap_ok(t1.zero_rel(t2)) is True
    for obs in ("weyl_anisotropy_ratio", "null_focusing_sign"):
        rep = _classify_obs(e2e, t1, obs, probe_scale_factor=Fraction(4))
        assert _get_field(rep, ["descends"]) is True
        assert _get_field(rep, ["active_obstruction"]) is False


@pytest.mark.tier1
def test_f8_t1_metric_volume_and_kretschmann_trigger_active_obstruction_without_scale(
    e2e: Any,
) -> None:
    """T1-F8-03: Volume & Kretschmann trigger ActiveObstruction when ExternalScaleTerms=None."""
    simplices = [(0, 1, 2, 3, 4)]
    t1 = _make_conformal_table(e2e, _canonical_conformal_lorentz_edges(Fraction(1)), simplices)
    t2 = _make_conformal_table(e2e, _canonical_conformal_lorentz_edges(Fraction(2)), simplices)
    assert _unwrap_ok(t1.zero_rel(t2)) is True
    for obs in ("simplex_volume_sq", "kretschmann_scalar"):
        k_num = Fraction(64, 27) if obs == "kretschmann_scalar" else None
        rep = _classify_obs(
            e2e,
            t1,
            obs,
            scale_terms=None,
            probe_scale_factor=Fraction(2),
            kretschmann_numerator=k_num,
        )
        assert _get_field(rep, ["descends"]) is False
        assert _get_field(rep, ["active_obstruction"]) is True


@pytest.mark.tier1
def test_f8_t1_supplying_external_scale_terms_clears_active_obstruction(e2e: Any) -> None:
    """T1-F8-04: Supplying ExternalScaleTerms clears ActiveObstruction on volume/Kretschmann."""
    t1 = _make_conformal_table(e2e, _canonical_conformal_lorentz_edges(Fraction(1)))
    terms = _make_scale_terms(e2e, clock=Fraction(1, 2), mass=Fraction(3, 1))
    for obs in ("simplex_volume_sq", "kretschmann_scalar"):
        rep = _classify_obs(e2e, t1, obs, scale_terms=terms)
        assert _get_field(rep, ["descends"]) is True
        assert _get_field(rep, ["active_obstruction"]) is False


@pytest.mark.tier1
def test_f8_t1_lean4_descend_exists_iff_and_dichotomy_theorems_axioms_clean(
    e2e: Any, gr_lean4_dir: Path, tmp_path: Path
) -> None:
    """T1-F8-05: ``descend_exists_iff`` and dichotomy theorems use Core standard axioms only."""
    audited = _audit_lean_module(
        e2e,
        gr_lean4_dir,
        "ConformalScaleDescent",
        ["descend_exists_iff", "ActiveObstruction"],
        tmp_path,
    )
    assert audited == gr_lean4_dir / "GR002" / "ConformalScaleDescent.lean"


@pytest.mark.tier1
def test_f9_t1_canonical_kasner_vacuum_jet_exact_64_27(e2e: Any) -> None:
    """T1-F9-01: Canonical Kasner (2/3, 2/3, -1/3) at t=1 gives Ricci=0, Kretschmann=64/27."""
    fn = e2e.require_public_api("gr_l1.domain.regge.kasner", ["evaluate_kasner_vacuum_jet"])
    out = _unwrap_ok(fn((Fraction(2, 3), Fraction(2, 3), Fraction(-1, 3)), Fraction(1)))
    assert all(Fraction(x) == Fraction(0) for row in out["ricci"] for x in row)
    assert Fraction(out["kretschmann"]) == Fraction(64, 27)


@pytest.mark.tier1
def test_f9_t1_kasner_pinch_sequence_conformal_ratios_remain_exact_and_invariant(e2e: Any) -> None:
    """T1-F9-02: Across t_k -> 0^+, dimensionless Weyl/anisotropy ratios descend cleanly."""
    _, fn = e2e.require_module_any(
        ["gr_l1.domain.regge.conformal_descent", "gr_l1.domain.regge.kasner"],
        ["kasner_pinch_continuation"],
    )
    u_vals = (Fraction(1), Fraction(1, 2), Fraction(1, 4), Fraction(1, 8))
    rep = _normalize_kasner_report(
        _unwrap_ok(
            fn(exponents=(Fraction(2, 3), Fraction(2, 3), Fraction(-1, 3)), u_values=u_vals)
        )
    )
    assert rep["conformal_descends"] is True
    assert [p[0] for p in rep["kretschmann_pairs"]] == [u**3 for u in u_vals]


@pytest.mark.tier1
def test_f9_t1_kasner_pinch_kretschmann_and_volume_obstruction_without_scale_terms(
    e2e: Any,
) -> None:
    """T1-F9-03: Kretschmann scales as 64/27 * t^-4 and triggers ActiveObstruction without scale."""
    _, fn = e2e.require_module_any(
        ["gr_l1.domain.regge.conformal_descent", "gr_l1.domain.regge.kasner"],
        ["kasner_pinch_continuation"],
    )
    u_vals = (Fraction(1), Fraction(1, 2), Fraction(1, 4), Fraction(1, 8))
    raw = _unwrap_ok(
        fn(
            exponents=(Fraction(2, 3), Fraction(2, 3), Fraction(-1, 3)),
            u_values=u_vals,
            scale_terms=None,
        )
    )
    rep = _normalize_kasner_report(raw)
    assert [p[0] for p in rep["kretschmann_pairs"]] == [u**3 for u in u_vals]
    for t_val, k_val in rep["kretschmann_pairs"]:
        assert k_val == Fraction(64, 27) / (t_val**4)
    assert rep["metric_active_obstruction"] is True


@pytest.mark.tier1
def test_f9_t1_kasner_pinch_minimal_external_scale_terms_count(e2e: Any) -> None:
    """T1-F9-04: Minimal ExternalScaleTerms count for metric continuation is positive & resolves."""
    _, fn = e2e.require_module_any(
        ["gr_l1.domain.regge.conformal_descent", "gr_l1.domain.regge.kasner"],
        ["kasner_pinch_continuation"],
    )
    terms = _make_scale_terms(
        e2e,
        clock=Fraction(1, 2),
        mass=Fraction(1),
        anchor_edge=(0, 4),
        anchor_interval_sq=Fraction(-1),
    )
    u_vals = (Fraction(1), Fraction(1, 2), Fraction(1, 4))
    rep_no = _normalize_kasner_report(
        _unwrap_ok(
            fn(
                exponents=(Fraction(2, 3), Fraction(2, 3), Fraction(-1, 3)),
                u_values=u_vals,
                scale_terms=None,
            )
        )
    )
    assert rep_no["min_scale_terms_count"] >= 1
    rep_yes = _normalize_kasner_report(
        _unwrap_ok(
            fn(
                exponents=(Fraction(2, 3), Fraction(2, 3), Fraction(-1, 3)),
                u_values=u_vals,
                scale_terms=terms,
            )
        )
    )
    assert rep_yes["metric_active_obstruction"] is False
    assert rep_yes["min_scale_terms_count"] == 0
    assert rep_yes["metric_rank_deficit"] == 0
    assert rep_yes["lmt_rank_deficit"] == 0


@pytest.mark.tier1
def test_f9_t1_alternate_kasner_bkl_exponents_pinch_continuation(e2e: Any) -> None:
    """T1-F9-05: Rational BKL exponents (6/7, 3/7, -2/7) give Ricci=0 and valid pinch."""
    eval_fn = e2e.require_public_api("gr_l1.domain.regge.kasner", ["evaluate_kasner_vacuum_jet"])
    _, pinch_fn = e2e.require_module_any(
        ["gr_l1.domain.regge.conformal_descent", "gr_l1.domain.regge.kasner"],
        ["kasner_pinch_continuation"],
    )
    exp_bkl = (Fraction(6, 7), Fraction(3, 7), Fraction(-2, 7))
    jet = _unwrap_ok(eval_fn(exp_bkl, Fraction(1, 3)))
    assert all(Fraction(x) == Fraction(0) for row in jet["ricci"] for x in row)
    assert Fraction(jet["kretschmann"]) > Fraction(0)
    rep = _normalize_kasner_report(
        _unwrap_ok(pinch_fn(exponents=exp_bkl, u_values=(Fraction(1), Fraction(1, 3))))
    )
    assert rep["conformal_descends"] is True


# ---------------------------------------------------------------------------
# Tier 2 — Boundary & Corner Cases (45 Tests: 5 per Feature F1-F9)
# ---------------------------------------------------------------------------


@pytest.mark.tier2
def test_f1_t2_refuses_float_and_bool_edge_squares(e2e: Any) -> None:
    """T2-F1-01: Refuses float and bool entries in intrinsic edge_squares."""
    _require_complex_factory(e2e)
    bad_float = dict(_canonical_lorentz_4simplex_squares())
    bad_float[(0, 1)] = -1.0  # type: ignore[assignment]
    refusal = _assert_refusal(_construct_intrinsic_4complex, e2e, bad_float, [(0, 1, 2, 3, 4)])
    assert refusal is not None
    bad_bool = dict(_canonical_lorentz_4simplex_squares())
    bad_bool[(0, 1)] = True  # type: ignore[assignment]
    refusal = _assert_refusal(_construct_intrinsic_4complex, e2e, bad_bool, [(0, 1, 2, 3, 4)])
    assert refusal is not None


@pytest.mark.tier2
def test_f1_t2_rejects_degenerate_zero_cayley_menger_minor(e2e: Any) -> None:
    """T2-F1-02: Rejects degenerate 4-simplex with det(G) = 0."""
    _require_complex_factory(e2e)
    degen = {
        (0, 1): Fraction(-1),
        (0, 2): Fraction(1),
        (0, 3): Fraction(1),
        (0, 4): Fraction(1),
        (1, 2): Fraction(0),
        (1, 3): Fraction(0),
        (1, 4): Fraction(2),
        (2, 3): Fraction(2),
        (2, 4): Fraction(0),
        (3, 4): Fraction(0),
    }
    assert _assert_refusal(_construct_intrinsic_4complex, e2e, degen, [(0, 1, 2, 3, 4)]) is not None


@pytest.mark.tier2
def test_f1_t2_rejects_wrong_signature_euclidean_4_0(e2e: Any) -> None:
    """T2-F1-03: Rejects Euclidean (4,0) 4-simplex where all s_ij = 1."""
    _require_complex_factory(e2e)
    eucl = {(i, j): Fraction(1) for i in range(5) for j in range(i + 1, 5)}
    assert _assert_refusal(_construct_intrinsic_4complex, e2e, eucl, [(0, 1, 2, 3, 4)]) is not None


@pytest.mark.tier2
def test_f1_t2_rejects_wrong_signature_split_2_2(e2e: Any) -> None:
    """T2-F1-04: Rejects split (2,2) metric signature table."""
    _require_complex_factory(e2e)
    split = {
        (0, 1): Fraction(-1),
        (0, 2): Fraction(-1),
        (0, 3): Fraction(1),
        (0, 4): Fraction(1),
        (1, 2): Fraction(-2),
        (3, 4): Fraction(2),
        (1, 3): Fraction(0),
        (1, 4): Fraction(0),
        (2, 3): Fraction(0),
        (2, 4): Fraction(0),
    }
    assert _assert_refusal(_construct_intrinsic_4complex, e2e, split, [(0, 1, 2, 3, 4)]) is not None


@pytest.mark.tier2
def test_f1_t2_rejects_missing_or_asymmetric_edge_squares_and_empty_complex(e2e: Any) -> None:
    """T2-F1-05: Rejects missing/asymmetric edge, duplicate vertices, and bad Cauchy sandwich."""
    _require_complex_factory(e2e)
    missing = dict(_canonical_lorentz_4simplex_squares())
    del missing[(3, 4)]
    _assert_refusal(_construct_intrinsic_4complex, e2e, missing, [(0, 1, 2, 3, 4)])
    asym = dict(_canonical_lorentz_4simplex_squares())
    asym[(1, 0)] = Fraction(-99)
    _assert_refusal(_construct_intrinsic_4complex, e2e, asym, [(0, 1, 2, 3, 4)])
    _assert_refusal(
        _construct_intrinsic_4complex,
        e2e,
        _canonical_lorentz_4simplex_squares(),
        [(0, 0, 1, 2, 3)],
    )
    sw_cls = e2e.require_public_api(
        "gr_l1.domain.regge.cauchy_sandwich", ["IntrinsicCauchySandwich4Complex"]
    )
    res_empty_sw = sw_cls.from_edge_squares([], _canonical_lorentz_4simplex_squares())
    assert res_empty_sw.is_err() and res_empty_sw.error.code == "INSUFFICIENT_SPATIAL_VERTICES"
    bad_sw_edges = {(i, j): 1.0 for i in range(1, 9) for j in range(i + 1, 9)}
    res_float_sw = sw_cls.from_edge_squares([(1, 2, 3, 4)], bad_sw_edges)  # type: ignore[arg-type]
    assert res_float_sw.is_err()
    eucl_sw_edges = {(i, j): Fraction(1) for i in range(1, 9) for j in range(i + 1, 9)}
    res_eucl_sw = sw_cls.from_edge_squares([(1, 2, 3, 4)], eucl_sw_edges)
    assert res_eucl_sw.is_err()
    non_sp_edges = {
        (1, 2): Fraction(-1),
        (1, 3): Fraction(2),
        (1, 4): Fraction(2),
        (2, 3): Fraction(2),
        (2, 4): Fraction(2),
        (3, 4): Fraction(2),
    }
    res_nonsp = sw_cls.from_foliation_data([(1, 2, 3, 4)], non_sp_edges, dt=Fraction(1))
    assert res_nonsp.is_err() and res_nonsp.error.code == "NON_SPACELIKE_SLICE"


@pytest.mark.tier2
def test_f2_t2_strong_duality_zero_rhs_cochain_attains_zero_gap(
    e2e: Any, gr_lean4_dir: Path, tmp_path: Path
) -> None:
    """T2-F2-01: Zero target cochain omega=0 attains cost=0, dualObj=0, gap=0."""
    _audit_lean_module(e2e, gr_lean4_dir, "StrongLPDuality", ["lp_strong_duality_exists"], tmp_path)
    _run_lean_module_probe(
        e2e,
        gr_lean4_dir,
        tmp_path,
        "StrongLPDuality",
        "f2_zero_rhs",
        "section E2EProbes\n"
        "open GR002.ExactRat GR002.StrongLPDuality\n"
        "private def e2eZeroG : Mat 2 1 := zeroMat 2 1\n"
        "private def e2eZeroGVec : QVec 2 := vzero\n"
        "private def e2eZeroC : QVec 1 := vzero\n"
        "theorem e2e_f2_t2_01_zero_rhs_lp_inst :\n"
        "    ∃ y : QVec 1, ∃ u : QVec 2,\n"
        "      PFeas e2eZeroG e2eZeroGVec y ∧ DFeas e2eZeroG e2eZeroC u ∧\n"
        "      dotVec e2eZeroGVec u - dotVec e2eZeroC y = 0 := by\n"
        "  have hP : ∃ y0 : QVec 1, PFeas e2eZeroG e2eZeroGVec y0 := by\n"
        "    refine ⟨vzero, fun i => ?_⟩\n"
        "    dsimp [e2eZeroG, e2eZeroGVec, dotVec, zeroMat, vzero, sumFin]\n"
        "    have hmul : sumOver (List.finRange 1) (fun _ => (0 : Q) * (0 : Q)) = 0 := by\n"
        "      apply sumOver_eq_zero_of_all_zero; intro _ _; exact Q.zero_mul _\n"
        "    rw [hmul]\n"
        "    exact Q.le_refl 0\n"
        "  have hD : ∃ u0 : QVec 2, DFeas e2eZeroG e2eZeroC u0 := by\n"
        "    refine ⟨vzero, fun _ => Q.le_refl 0, ?_⟩\n"
        "    funext j\n"
        "    dsimp [mulVec, transpose, e2eZeroG, e2eZeroC, zeroMat, vzero, sumFin]\n"
        "    apply sumOver_eq_zero_of_all_zero; intro _ _; exact Q.zero_mul _\n"
        "  exact lp_strong_duality_exists e2eZeroG e2eZeroGVec e2eZeroC hP hD\n"
        "#print axioms e2e_f2_t2_01_zero_rhs_lp_inst\n"
        "end E2EProbes\n",
    )
    solve = e2e.require_public_api(
        "gr_l1.domain.solvers.exact_lp", ["solve_exact_l1_quotient_checked"]
    )
    res = _unwrap_ok(solve([0, 0], [[1], [2]]))
    assert res.primal_obj == Fraction(0) and res.duality_gap == Fraction(0)


@pytest.mark.tier2
def test_f2_t2_strong_duality_zero_weights_degenerate_box(
    e2e: Any, gr_lean4_dir: Path, tmp_path: Path
) -> None:
    """T2-F2-02: Zero weights w=[0,0] yield y=0 and cost=0=dualObj in Lean 4."""
    _audit_lean_module(
        e2e, gr_lean4_dir, "StrongLPDuality", ["weighted_l1_strong_duality_exists"], tmp_path
    )
    stdout, _ = _run_lean_module_probe(
        e2e,
        gr_lean4_dir,
        tmp_path,
        "StrongLPDuality",
        "f2_zero_weights",
        "section E2EProbes\n"
        "open GR002.ExactRat GR002.RestrictionContractivity GR002.StrongLPDuality\n"
        "private def e2eZwD : Mat 2 1 | ⟨0,_⟩,⟨0,_⟩ => 1 | ⟨1,_⟩,⟨0,_⟩ => 2\n"
        "private def e2eZwOm (i : Fin 2) : Q := if i.val = 0 then 1 else 0\n"
        "private def e2eZwW : QVec 2 := vzero\n"
        "theorem e2e_f2_t2_02_zero_weights_inst :\n"
        "    ∃ α : QVec 1, ∃ y : QVec 2,\n"
        "      (∀ i : Fin 2, qabs (y i) ≤ e2eZwW i) ∧\n"
        "      mulVec (transpose e2eZwD) y = vzero ∧\n"
        "      repairCost (List.finRange 2) e2eZwW (mulVec e2eZwD) e2eZwOm α ="
        " dotVec y e2eZwOm := by\n"
        "  have hw : ∀ i : Fin 2, 0 ≤ e2eZwW i := fun _ => Q.le_refl 0\n"
        "  rcases weighted_l1_strong_duality_exists e2eZwD e2eZwW e2eZwOm hw with\n"
        "    ⟨α, y, hbox, hann, hgap, _⟩\n"
        "  exact ⟨α, y, hbox, hann, hgap⟩\n"
        "#print axioms e2e_f2_t2_02_zero_weights_inst\n"
        "end E2EProbes\n",
    )
    assert "e2e_f2_t2_02_zero_weights_inst" in stdout


@pytest.mark.tier2
def test_f2_t2_strong_duality_empty_index_m_zero_or_n_zero(
    e2e: Any, gr_lean4_dir: Path, tmp_path: Path
) -> None:
    """T2-F2-03: Empty m=0 or n=0 problem elaborates cleanly in Core Lean 4 with gap=0."""
    _audit_lean_module(e2e, gr_lean4_dir, "StrongLPDuality", ["lp_strong_duality_exists"], tmp_path)
    stdout, _ = _run_lean_module_probe(
        e2e,
        gr_lean4_dir,
        tmp_path,
        "StrongLPDuality",
        "f2_empty_mn",
        "section E2EProbes\n"
        "open GR002.ExactRat GR002.StrongLPDuality\n"
        "theorem e2e_f2_t2_03_empty_mn_inst :\n"
        "    (∃ y : QVec 1, ∃ u : QVec 0,\n"
        "      PFeas (zeroMat 0 1) (vzero : QVec 0) y ∧ DFeas (zeroMat 0 1) (vzero : QVec 1) u ∧\n"
        "      dotVec (vzero : QVec 0) u - dotVec (vzero : QVec 1) y = 0) ∧\n"
        "    (∃ y : QVec 0, ∃ u : QVec 2,\n"
        "      PFeas (zeroMat 2 0) (vzero : QVec 2) y ∧ DFeas (zeroMat 2 0) (vzero : QVec 0) u ∧\n"
        "      dotVec (vzero : QVec 2) u - dotVec (vzero : QVec 0) y = 0) := by\n"
        "  refine ⟨?_, ?_⟩\n"
        "  · refine lp_strong_duality_exists (zeroMat 0 1) vzero vzero"
        " ⟨vzero, fun i => Fin.elim0 i⟩ ?_\n"
        "    refine ⟨vzero, fun i => Fin.elim0 i, ?_⟩\n"
        "    funext j; dsimp [mulVec, transpose, zeroMat, vzero, sumFin]\n"
        "    exact sumOver_eq_zero_of_all_zero (List.finRange 0) _ (fun i _ => Fin.elim0 i)\n"
        "  · refine lp_strong_duality_exists (zeroMat 2 0) vzero vzero ?_ ?_\n"
        "    · refine ⟨vzero, fun _ => ?_⟩\n"
        "      dsimp [dotVec, zeroMat, vzero, sumFin]\n"
        "      rw [sumOver_eq_zero_of_all_zero (List.finRange 0) _ (fun j _ => Fin.elim0 j)]\n"
        "      exact Q.le_refl 0\n"
        "    · exact ⟨vzero, fun _ => Q.le_refl 0, funext fun j => Fin.elim0 j⟩\n"
        "#print axioms e2e_f2_t2_03_empty_mn_inst\n"
        "end E2EProbes\n",
    )
    assert "e2e_f2_t2_03_empty_mn_inst" in stdout


@pytest.mark.tier2
def test_f2_t2_farkas_infeasible_system_produces_certificate(
    e2e: Any, gr_lean4_dir: Path, tmp_path: Path
) -> None:
    """T2-F2-04: Infeasible A=[[1],[-1]], b=[0,-1] admits Farkas witness via farkas_core."""
    _audit_lean_module(e2e, gr_lean4_dir, "StrongLPDuality", ["farkas_core"], tmp_path)
    stdout, _ = _run_lean_module_probe(
        e2e,
        gr_lean4_dir,
        tmp_path,
        "StrongLPDuality",
        "f2_farkas_witness",
        "section E2EProbes\n"
        "open GR002.ExactRat GR002.StrongLPDuality\n"
        "private def e2eFA (i : Fin 2) (_j : Fin 1) : Q := if i.val = 0 then 1 else -1\n"
        "private def e2eFb (i : Fin 2) : Q := if i.val = 0 then 0 else -1\n"
        "theorem e2e_f2_t2_04_farkas_inst :\n"
        "    ∃ u : QVec 2, (∀ i : Fin 2, 0 ≤ u i) ∧ mulVec (transpose e2eFA) u = vzero ∧\n"
        "    dotVec u e2eFb < 0 := by\n"
        "  rcases farkas_core 1 2 e2eFA e2eFb with ⟨x, hx⟩ | hu\n"
        "  · exfalso\n"
        "    have h0 := hx ⟨0, by decide⟩\n"
        "    have h1 := hx ⟨1, by decide⟩\n"
        "    change (1 : Q) * x 0 + 0 ≤ 0 at h0\n"
        "    change (-1 : Q) * x 0 + 0 ≤ -1 at h1\n"
        "    have h0' : x 0 ≤ 0 := by\n"
        "      have heq : (1 : Q) * x 0 + 0 = x 0 := by rat_ring\n"
        "      rwa [heq] at h0\n"
        "    have h1' : -x 0 ≤ -1 := by\n"
        "      have heq : (-1 : Q) * x 0 + 0 = -x 0 := by rat_ring\n"
        "      rwa [heq] at h1\n"
        "    have hneg := Q.add_le_add h0' h1'\n"
        "    have hsum : x 0 + -x 0 = 0 := by rat_ring\n"
        "    rw [hsum] at hneg\n"
        "    exact absurd hneg (by decide)\n"
        "  · exact hu\n"
        "#print axioms e2e_f2_t2_04_farkas_inst\n"
        "end E2EProbes\n",
    )
    assert "e2e_f2_t2_04_farkas_inst" in stdout


@pytest.mark.tier2
def test_f2_t2_rejects_forbidden_lean_axioms_sorry_native_decide_on_synthetic(
    e2e: Any, tmp_path: Path
) -> None:
    """T2-F2-05: Negative controls catch Mathlib, Std, sorry, native_decide, and custom axiom."""
    for idx, snippet in enumerate(
        (
            "import Mathlib\n",
            "theorem a : True := by sorry\n",
            "theorem b : 1 = 1 := by native_decide\n",
            "axiom bad_ax : False\n",
        )
    ):
        p = tmp_path / f"bad_{idx}.lean"
        p.write_text(snippet, encoding="utf-8")
        assert e2e.audit_lean_file_source(p), f"Failed to flag synthetic issue in {snippet!r}"
    std_code = e2e.strip_lean_comments("import Std\n")
    assert re.search(r"(?m)^\s*import\s+Std\b", std_code)
    assert e2e.audit_lean_axioms_output("'t' depends on axioms: [propext, bad_ax]", "")


@pytest.mark.tier2
def test_f3_t2_refuses_nonpositive_zero_and_negative_boost_t(e2e: Any) -> None:
    """T2-F3-01: Refuses t <= 0 in joint_boost_transport and lorentz_boost_matrix."""
    trans_fn = e2e.require_public_api("gr_l1.domain.regge.lorentz_norm", ["joint_boost_transport"])
    boost_fn = e2e.require_public_api("gr_l1.domain.regge.lorentz_norm", ["lorentz_boost_matrix"])
    obs = _construct_observer_frame(e2e, dim=4)
    n4 = _n4_matrix()
    for bad_t in (Fraction(0), Fraction(-1, 2)):
        assert _assert_refusal(trans_fn, n4, obs, bad_t) is not None
        assert _assert_refusal(boost_fn, bad_t, 4) is not None


@pytest.mark.tier2
def test_f3_t2_refuses_float_and_bool_in_pairing_and_boost(e2e: Any) -> None:
    """T2-F3-02: Refuses float and bool in pairing matrices and boost scalars."""
    pair_fn = e2e.require_public_api(
        "gr_l1.domain.regge.lorentz_norm", ["observer_covariant_pairing"]
    )
    trans_fn = e2e.require_public_api("gr_l1.domain.regge.lorentz_norm", ["joint_boost_transport"])
    obs = _construct_observer_frame(e2e, dim=4)
    n4 = _n4_matrix()
    assert _assert_refusal(trans_fn, n4, obs, 2.0) is not None
    assert _assert_refusal(trans_fn, n4, obs, True) is not None
    bad_x = [[0.0 if i == 0 and j == 0 else Fraction(0) for j in range(4)] for i in range(4)]
    assert _assert_refusal(pair_fn, bad_x, obs) is not None


@pytest.mark.tier2
def test_f3_t2_refuses_non_so13_matrix_and_wrong_shape(e2e: Any) -> None:
    """T2-F3-03: Refuses non-SO(3), improper-det, singular frame/transform, empty holds_on, dim."""
    pair_fn = e2e.require_public_api(
        "gr_l1.domain.regge.lorentz_norm", ["observer_covariant_pairing"]
    )
    so3_fn = e2e.require_public_api("gr_l1.domain.regge.lorentz_norm", ["verify_so3_frame_matrix"])
    jft_fn = e2e.require_public_api("gr_l1.domain.regge.lorentz_norm", ["joint_frame_transport"])
    obs_cls = e2e.require_public_api("gr_l1.domain.regge.lorentz_norm", ["ObserverFrameTerm"])
    obs4 = _construct_observer_frame(e2e, dim=4)
    non_so3 = [
        [Fraction(2), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1)],
    ]
    res_non_orth = so3_fn(non_so3)
    assert res_non_orth.is_err() and res_non_orth.error.code == "NON_ORTHOGONAL_SO3"
    reflection = [
        [Fraction(-1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1)],
    ]
    res_det = so3_fn(reflection)
    assert res_det.is_err() and res_det.error.code == "IMPROPER_SO3_DET"
    singular4 = [
        [Fraction(1) if i == j and i < 3 else Fraction(0) for j in range(4)] for i in range(4)
    ]
    res_sing_frame = obs_cls.create(singular4)
    assert res_sing_frame.is_err() and res_sing_frame.error.code == "SINGULAR_MATRIX"
    eye4 = [[Fraction(int(i == j)) for j in range(4)] for i in range(4)]
    res_no_terms = obs_cls.create(eye4, holds_on=())
    assert res_no_terms.is_err() and res_no_terms.error.code == "MISSING_OBSERVER_TERMS"
    res_sing_tr = jft_fn(_n4_matrix(), obs4, singular4)
    assert res_sing_tr.is_err() and res_sing_tr.error.code == "SINGULAR_MATRIX"
    res_dim = pair_fn(_so3_a_matrix(), obs4)
    assert res_dim.is_err() and res_dim.error.code == "DIMENSION_MISMATCH"


@pytest.mark.tier2
def test_f3_t2_refuses_incompatible_unindexed_norm_triad_contract(e2e: Any) -> None:
    """T2-F3-04: Unindexed conjugation-invariant homogeneous separating triad returns Err."""
    fn = e2e.require_public_api(
        "gr_l1.domain.regge.lorentz_norm", ["validate_lorentz_norm_contract"]
    )
    res = fn(
        coefficients="lorentz_lie_algebra",
        frame_change="conjugation",
        zero_separation=True,
        homogeneity=1,
        frame_behavior="invariant",
    )
    assert res.is_err() and res.is_refusal()
    assert res.error.code == "INCOMPATIBLE_LORENTZ_NORM_TRIAD"


@pytest.mark.tier2
def test_f3_t2_zero_element_under_arbitrary_boost_remains_zero(e2e: Any) -> None:
    """T2-F3-05: Zero Lie-algebra element keeps Phi=0 and discrepancy=0 under boost t=17/3."""
    pair_fn = e2e.require_public_api(
        "gr_l1.domain.regge.lorentz_norm", ["observer_covariant_pairing"]
    )
    trans_fn = e2e.require_public_api("gr_l1.domain.regge.lorentz_norm", ["joint_boost_transport"])
    obs = _construct_observer_frame(e2e, dim=4)
    z = _zero_4x4()
    x_p, o_p = _unwrap_transport(_unwrap_ok(trans_fn(z, obs, Fraction(17, 3))))
    assert _as_fraction(_unwrap_ok(pair_fn(z, obs))) == Fraction(0)
    assert _as_fraction(_unwrap_ok(pair_fn(x_p, o_p))) == Fraction(0)


@pytest.mark.tier2
def test_f4_t2_refuses_float_and_bool_in_patch_state_and_pairing(e2e: Any) -> None:
    """T2-F4-01: Refuses float and bool entries in DensityMatrixCandidate, Patch, and pairing."""
    dmc = e2e.require_public_api("gr_l1.domain.presheaf.density", ["DensityMatrixCandidate"])
    _assert_refusal(dmc.try_from_raw, 2, [0.5, 0, 0, 0.5])
    _assert_refusal(dmc.try_from_raw, 2, [True, 0, 0, 0])
    patch_cls = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_gluing", ["CausalDiamondPatch"]
    )
    pair_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.quantum_presheaf", ["try_observer_pairing"]
    )
    mix = _make_density_mixed_2(e2e)
    r_f = patch_cls.try_create("bad_f", (0,), mix, boundary_terms=[("k", 1.5)])
    assert r_f.is_err() and r_f.error.code == "FLOAT_FORBIDDEN"
    r_b = patch_cls.try_create("bad_b", (0,), mix, boundary_terms=[("k", True)])
    assert r_b.is_err() and r_b.error.code == "INVALID_SCALAR"
    r_lf = patch_cls.try_create("bad_lf", (0.5,), mix)
    assert r_lf.is_err() and r_lf.error.code == "INVALID_LABEL"
    r_lb = patch_cls.try_create("bad_lb", (True,), mix)
    assert r_lb.is_err() and r_lb.error.code == "INVALID_LABEL"
    r_eff = pair_fn("not_a_matrix", mix)
    assert r_eff.is_err() and r_eff.error.code == "INVALID_EFFECT"


@pytest.mark.tier2
def test_f4_t2_refuses_non_psd_and_non_hermitian_and_unnormalized_patch_state(e2e: Any) -> None:
    """T2-F4-02: Refuses non-PSD, non-Hermitian, and non-unit-trace patch states."""
    dm = e2e.require_public_api("gr_l1.domain.presheaf.density", ["DensityMatrix"])
    gr = e2e.require_public_api("gr_l1.domain.presheaf.basic_matrix", ["GaussianRational"])
    assert _assert_refusal(dm.try_from_raw, 2, [2, 0, 0, -1]) is not None
    assert _assert_refusal(
        dm.try_from_raw,
        2,
        [gr.new(Fraction(1, 2), 0), gr.new(0, 1), gr.zero(), gr.new(Fraction(1, 2), 0)],
    ) is not None
    assert _assert_refusal(
        dm.try_from_raw, 2, [gr.new(Fraction(1, 3), 0), 0, 0, gr.new(Fraction(1, 3), 0)]
    ) is not None


@pytest.mark.tier2
def test_f4_t2_refuses_shape_mismatch_in_observer_effect_pairing(e2e: Any) -> None:
    """T2-F4-03: 3x3 BasicMatrix effect paired with 2x2 DensityMatrix fails with SHAPE_MISMATCH."""
    bm = e2e.require_public_api("gr_l1.domain.presheaf.basic_matrix", ["BasicMatrix"])
    gr = e2e.require_public_api("gr_l1.domain.presheaf.basic_matrix", ["GaussianRational"])
    pair_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.quantum_presheaf", ["try_observer_pairing"]
    )
    eff3 = _unwrap_ok(bm.identity(3, gr.zero(), gr.one()))
    res = pair_fn(eff3, _make_density_pure_0(e2e))
    assert res.is_err() and res.error.code == "SHAPE_MISMATCH"


@pytest.mark.tier2
def test_f4_t2_detects_conflicting_overlap_terms_on_shared_boundary(e2e: Any) -> None:
    """T2-F4-04: Conflicting |0><0| vs |1><1| patch marginals fail overlap compatibility."""
    ce = e2e.require_public_api("gr_l1.domain.presheaf.causal_set", ["CausalEvent"])
    cs = e2e.require_public_api("gr_l1.domain.presheaf.causal_set", ["CausalSet"])
    qp_cls = e2e.require_public_api("gr_l1.domain.presheaf.quantum_presheaf", ["QuantumPresheaf"])
    cset = cs.from_relations([ce(0), ce(1)], [(0, 1)])
    qp = qp_cls(causal_set=cset, dimensions=((0, 2), (1, 4)))
    qp = _unwrap_ok(qp.try_assign_state(ce(0), _make_density_pure_0(e2e)))
    gr = e2e.require_public_api("gr_l1.domain.presheaf.basic_matrix", ["GaussianRational"])
    dm = e2e.require_public_api("gr_l1.domain.presheaf.density", ["DensityMatrix"])
    rho_11 = dm.from_raw(4, [gr.zero()] * 15 + [gr.one()])
    qp = _unwrap_ok(qp.try_assign_state(ce(1), rho_11))
    receipt = _unwrap_ok(qp.try_overlap_compatibility())
    assert receipt.is_compatible is False and len(receipt.disagreements) >= 1


@pytest.mark.tier2
def test_f4_t2_rejects_empty_patch_network_or_negative_tolerance(e2e: Any) -> None:
    """T2-F4-05: Rejects empty PatchNetwork and negative QuantumPresheaf overlap tolerance."""
    net_cls = e2e.require_public_api("gr_l1.domain.presheaf.horizon_gluing", ["PatchNetwork"])
    res_empty = net_cls.try_from_patches([])
    assert res_empty.is_err() and res_empty.error.code == "EMPTY_NETWORK"
    ce = e2e.require_public_api("gr_l1.domain.presheaf.causal_set", ["CausalEvent"])
    cs = e2e.require_public_api("gr_l1.domain.presheaf.causal_set", ["CausalSet"])
    qp_cls = e2e.require_public_api("gr_l1.domain.presheaf.quantum_presheaf", ["QuantumPresheaf"])
    qp = qp_cls(causal_set=cs.from_relations([ce(0)], ()))
    res = qp.try_overlap_compatibility(tolerance=Fraction(-1, 10))
    assert res.is_err() and res.error.code == "INVALID_TOLERANCE"


@pytest.mark.tier2
def test_f5_t2_rejects_non_psd_indefinite_and_asymmetric_gram(e2e: Any) -> None:
    """T2-F5-01: Rejects asymmetric, indefinite, and zero-pivot-nonzero-offdiag Gram matrices."""
    gram_fn = e2e.require_public_api("gr_l1.domain.solvers.gram_audit", ["gram_residual"])
    cap_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_gluing", ["horizon_capacity_deficit"]
    )
    net = _make_compatible_2patch_network(e2e)
    for bad in ([[1, 1], [0, 1]], [[1, 0], [0, -1]], [[0, 1], [1, 1]]):
        assert gram_fn(bad, 1).is_err()
        _assert_refusal(cap_fn, net, bad, 1)


@pytest.mark.tier2
def test_f5_t2_rejects_empty_gram_and_non_square_gram(e2e: Any) -> None:
    """T2-F5-02: Rejects empty [] and non-square [[1, 0]] Gram matrices."""
    gram_fn = e2e.require_public_api("gr_l1.domain.solvers.gram_audit", ["gram_residual"])
    assert gram_fn([], 0).error.code == "EMPTY_GRAM"
    assert gram_fn([[1, 0]], 1).error.code == "NON_SQUARE_GRAM"


@pytest.mark.tier2
def test_f5_t2_rejects_product_count_bounds_negative_gt_n_and_bool(e2e: Any) -> None:
    """T2-F5-03: Rejects product_count = -1, n + 1, and True."""
    gram_fn = e2e.require_public_api("gr_l1.domain.solvers.gram_audit", ["gram_residual"])
    eye2 = [[1, 0], [0, 1]]
    assert gram_fn(eye2, -1).is_err()
    assert gram_fn(eye2, 3).is_err()
    assert gram_fn(eye2, True).is_err()


@pytest.mark.tier2
def test_f5_t2_boundary_product_count_zero_and_n(e2e: Any) -> None:
    """T2-F5-04: Valid 2x2 I_2 gives additional=2 at product_count=0 and 0 at product_count=2."""
    gram_fn = e2e.require_public_api("gr_l1.domain.solvers.gram_audit", ["gram_residual"])
    eye2 = [[1, 0], [0, 1]]
    r0 = _unwrap_ok(gram_fn(eye2, 0))
    r2 = _unwrap_ok(gram_fn(eye2, 2))
    assert r0["additional_independent_directions"] == 2
    assert r0["complete_for_supplied_connected_preparations"] is False
    assert r2["additional_independent_directions"] == 0
    assert r2["complete_for_supplied_connected_preparations"] is True


@pytest.mark.tier2
def test_f5_t2_refuses_float_and_bool_in_gram_and_patch_network(e2e: Any) -> None:
    """T2-F5-05: Refuses float, bool, and invalid types in Gram, PatchNetwork, and glue LP."""
    gram_fn = e2e.require_public_api("gr_l1.domain.solvers.gram_audit", ["gram_residual"])
    assert gram_fn([[1.0, 0], [0, 1]], 1).is_err()
    assert gram_fn([[True, 0], [0, 1]], 1).is_err()
    patch_cls = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_gluing", ["CausalDiamondPatch"]
    )
    net_cls = e2e.require_public_api("gr_l1.domain.presheaf.horizon_gluing", ["PatchNetwork"])
    glue_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_gluing", ["compute_glue_lp_residual"]
    )
    mix = _make_density_mixed_2(e2e)
    assert patch_cls.try_create("f_bt", (0,), mix, boundary_terms=[("k", 1.5)]).is_err()
    assert patch_cls.try_create("b_bt", (0,), mix, boundary_terms=[("k", True)]).is_err()
    r_bad_p = net_cls.try_from_patches(["not_a_patch"])
    assert r_bad_p.is_err() and r_bad_p.error.code == "INVALID_PATCH"
    p0 = _make_patch(e2e, "P0", mix, (0,))
    r_bad_eff = net_cls.try_from_patches([p0], shared_effects={"bad": "not_a_matrix"})
    assert r_bad_eff.is_err() and r_bad_eff.error.code == "INVALID_EFFECT"
    net_compat = _make_compatible_2patch_network(e2e)
    r_ev = glue_fn(net_compat, max_events=True)
    assert r_ev.is_err() and r_ev.error.code == "INVALID_BOUND"
    r_it = glue_fn(net_compat, max_iterations=1.5)
    assert r_it.is_err() and r_it.error.code == "INVALID_BOUND"


@pytest.mark.tier2
def test_f6_t2_c12_rejects_incomplete_sample_overclaim_flag(e2e: Any) -> None:
    """T2-F6-01: Incomplete P={|00>}, C={|11>} restricts completeness claim to supplied sample."""
    c12_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_gluing", ["c12_descent_deficit_witness"]
    )
    gram_fn = e2e.require_public_api("gr_l1.domain.solvers.gram_audit", ["gram_residual"])
    g_rep = _unwrap_ok(gram_fn([[1, 0], [0, 1]], 1))
    assert g_rep["complete_for_supplied_connected_preparations"] is False
    w = _unwrap_ok(c12_fn(include_complete_control=False))
    rec = _extract_c12_receipt(w, prefer_complete=False)
    gram_rep = _get_field(rec, ["gram_report"])
    assert (
        _get_field(gram_rep, ["complete_for_supplied_connected_preparations", "complete"]) is False
    )
    scope = str(_get_field(rec, ["scope"])).lower()
    assert "supplied" in scope or "not" in scope


@pytest.mark.tier2
def test_f6_t2_c12_zero_deficit_when_connected_state_equals_product_state(e2e: Any) -> None:
    """T2-F6-02: When connected state lies in P={|00>}, phi_glue=0, rank(S)=0, min_bits=0."""
    cap_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_gluing", ["horizon_capacity_deficit"]
    )
    c12_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_gluing", ["c12_descent_deficit_witness"]
    )
    net_compat = _make_compatible_2patch_network(e2e)
    cap_r = _unwrap_ok(cap_fn(net_compat, [[1, 1], [1, 1]], 1))
    assert cap_r.glue_receipt.phi_glue == Fraction(0)
    assert cap_r.schur_rank == 0
    assert cap_r.min_additional_bits == 0
    assert cap_r.observable_descends is True
    w = _unwrap_ok(c12_fn(include_complete_control=True))
    rec = _extract_c12_receipt(w, prefer_complete=True)
    assert _get_field(rec, ["schur_rank", "additional_independent_directions"]) == 0
    assert (
        _get_field(rec, ["min_additional_bits", "min_additional_terms_bits", "min_terms_bits"]) == 0
    )


@pytest.mark.tier2
def test_f6_t2_c12_refuses_float_or_unnormalized_boundary_state(e2e: Any) -> None:
    """T2-F6-03: Refuses float/bool Gram entries and unnormalized boundary states."""
    cap_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_gluing", ["horizon_capacity_deficit"]
    )
    patch_cls = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_gluing", ["CausalDiamondPatch"]
    )
    dmc = e2e.require_public_api("gr_l1.domain.presheaf.density", ["DensityMatrixCandidate"])
    c12_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_gluing", ["c12_descent_deficit_witness"]
    )
    net_compat = _make_compatible_2patch_network(e2e)
    r_flt = cap_fn(net_compat, [[1.0, 0], [0, 1]], 1)
    assert r_flt.is_err() and r_flt.error.code == "FLOAT_NOT_ALLOWED"
    r_bool = cap_fn(net_compat, [[True, 0], [0, 1]], 1)
    assert r_bool.is_err() and r_bool.error.code == "BOOL_NOT_ALLOWED"
    unnorm = _unwrap_ok(dmc.try_from_raw(2, [Fraction(1, 3), 0, 0, Fraction(1, 3)]))
    r_patch = patch_cls.try_create("bad_unnorm", (0,), unnorm)
    assert r_patch.is_err() and r_patch.error.code == "UNNORMALIZED_STATE"
    r_glob = cap_fn(net_compat, [[1, 0], [0, 1]], 1, global_candidates=[unnorm])
    assert r_glob.is_err() and r_glob.error.code == "UNNORMALIZED_STATE"
    w_no = _unwrap_ok(c12_fn(include_complete_control=False))
    assert w_no.c2_completed_receipt is None


@pytest.mark.tier2
def test_f6_t2_c12_mismatched_boundary_dimensions_refused(e2e: Any) -> None:
    """T2-F6-04: Refuses mismatched boundary dimensions, event/state dims, and observable keys."""
    bm = e2e.require_public_api("gr_l1.domain.presheaf.basic_matrix", ["BasicMatrix"])
    gr = e2e.require_public_api("gr_l1.domain.presheaf.basic_matrix", ["GaussianRational"])
    pair_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.quantum_presheaf", ["try_observer_pairing"]
    )
    patch_cls = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_gluing", ["CausalDiamondPatch"]
    )
    cap_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_gluing", ["horizon_capacity_deficit"]
    )
    mix = _make_density_mixed_2(e2e)
    eff3 = _unwrap_ok(bm.identity(3, gr.zero(), gr.one()))
    r_shape = pair_fn(eff3, mix)
    assert r_shape.is_err() and r_shape.error.code == "SHAPE_MISMATCH"
    r_dim = patch_cls.try_create("bad_dim", (0, 1), mix)
    assert r_dim.is_err() and r_dim.error.code == "INCOMPATIBLE_DIMENSION"
    net_compat = _make_compatible_2patch_network(e2e)
    r_one_side = cap_fn(net_compat, [[1, 0], [0, 1]], 1, observable_values={"a": 0})
    assert r_one_side.is_err() and r_one_side.error.code == "MISSING_PROJECTION_OR_OBSERVABLE"
    r_key = cap_fn(
        net_compat,
        [[1, 0], [0, 1]],
        1,
        observable_values={"a": 0},
        projection_map={"b": (0,)},
    )
    assert r_key.is_err() and r_key.error.code == "KEY_MISMATCH"


@pytest.mark.tier2
def test_f6_t2_c12_zero_connected_preparations_trivial_completeness(e2e: Any) -> None:
    """T2-F6-05: Zero connected preparations (product_count=2 on 2x2) yields zero deficit."""
    cap_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_gluing", ["horizon_capacity_deficit"]
    )
    c12_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_gluing", ["c12_descent_deficit_witness"]
    )
    net_compat = _make_compatible_2patch_network(e2e)
    cap_r = _unwrap_ok(cap_fn(net_compat, [[1, 0], [0, 1]], 2))
    assert cap_r.schur_rank == 0
    assert cap_r.gram_report.complete_for_supplied_connected_preparations is True
    assert cap_r.observable_descends is True
    w = _unwrap_ok(c12_fn(include_complete_control=True))
    rec = _extract_c12_receipt(w, prefer_complete=True)
    assert _get_field(rec, ["schur_rank", "additional_independent_directions"]) == 0
    gram_rep = _get_field(rec, ["gram_report"])
    assert (
        _get_field(gram_rep, ["complete_for_supplied_connected_preparations", "complete"]) is True
    )


@pytest.mark.tier2
def test_f7_t2_refuses_nonpositive_rescaling_zero_and_negative_lambda(e2e: Any) -> None:
    """T2-F7-01: Refuses zero and negative conformal rescaling factor lambda."""
    t = _make_conformal_table(e2e, {(0, 1): Fraction(2), (0, 2): Fraction(1)})
    for bad_lam in (Fraction(0), Fraction(-2)):
        assert _assert_refusal(t.rescale, bad_lam) is not None


@pytest.mark.tier2
def test_f7_t2_refuses_float_and_bool_in_conformal_table_and_scale_terms(e2e: Any) -> None:
    """T2-F7-02: Refuses float and bool in ConformalEdgeTable and ExternalScaleTerms."""
    cls_t = e2e.require_public_api("gr_l1.domain.regge.conformal_descent", ["ConformalEdgeTable"])
    cls_s = e2e.require_public_api("gr_l1.domain.regge.conformal_descent", ["ExternalScaleTerms"])
    assert _assert_refusal(cls_t.from_edge_squares, {(0, 1): 1.5}) is not None
    assert _assert_refusal(cls_t.from_edge_squares, {(0, 1): False}) is not None
    assert _assert_refusal(
        cls_s.create, length_scale=1.5, time_scale=1.5, mass_scale=Fraction(1)
    ) is not None
    assert _assert_refusal(
        cls_s.create, length_scale=True, time_scale=True, mass_scale=Fraction(1)
    ) is not None


@pytest.mark.tier2
def test_f7_t2_refuses_all_null_zero_edge_table_for_ratio_quotient(e2e: Any) -> None:
    """T2-F7-03: Refuses empty {} or all-zero null edge table with no nonzero reference edge."""
    cls_t = e2e.require_public_api("gr_l1.domain.regge.conformal_descent", ["ConformalEdgeTable"])
    assert _assert_refusal(cls_t.from_edge_squares, {}) is not None
    all_zero = _unwrap_ok(
        cls_t.from_edge_squares({(0, 1): Fraction(0), (0, 2): Fraction(0)})
    )
    assert _assert_refusal(all_zero.projective_ratios) is not None


@pytest.mark.tier2
def test_f7_t2_refuses_nonpositive_external_scale_terms(e2e: Any) -> None:
    """T2-F7-04: Refuses zero or negative length/time/mass scale in ExternalScaleTerms."""
    cls_s = e2e.require_public_api("gr_l1.domain.regge.conformal_descent", ["ExternalScaleTerms"])
    assert _assert_refusal(
        cls_s.create,
        length_scale=Fraction(0),
        time_scale=Fraction(0),
        mass_scale=Fraction(1),
    ) is not None
    assert _assert_refusal(
        cls_s.create,
        length_scale=Fraction(1),
        time_scale=Fraction(1),
        mass_scale=Fraction(-1),
    ) is not None


@pytest.mark.tier2
def test_f7_t2_mixed_sign_ratio_sign_inversion_blocked(e2e: Any) -> None:
    """T2-F7-05: (-1, 1) and (1, -1) belong to distinct oriented causal-conformal classes."""
    t1 = _make_conformal_table(e2e, {(0, 1): Fraction(-1), (0, 2): Fraction(1)})
    t2 = _make_conformal_table(e2e, {(0, 1): Fraction(1), (0, 2): Fraction(-1)})
    c1 = _classify_obs(e2e, t1, "causal_cone_order")["entry"].quotient_value
    c2 = _classify_obs(e2e, t2, "causal_cone_order")["entry"].quotient_value
    assert c1 != c2


@pytest.mark.tier2
def test_f8_t2_active_obstruction_conjunct_independence_unguarded_is_false(e2e: Any) -> None:
    """T2-F8-01: Unguarded scale-free observable yields active_obstruction=False, descends=True."""
    simplices = [(0, 1, 2, 3, 4)]
    t1 = _make_conformal_table(e2e, _canonical_conformal_lorentz_edges(Fraction(1)), simplices)
    t2 = _make_conformal_table(e2e, _canonical_conformal_lorentz_edges(Fraction(2)), simplices)
    assert _unwrap_ok(t1.zero_rel(t2)) is True
    rep = _classify_obs(e2e, t1, "dihedral_angle_ratio", probe_scale_factor=Fraction(2))
    assert _get_field(rep, ["active_obstruction"]) is False
    assert _get_field(rep, ["descends"]) is True
    assert rep["entry"].quotient_value is not None


@pytest.mark.tier2
def test_f8_t2_active_obstruction_conjunct_independence_distinct_quotient_classes(
    e2e: Any,
) -> None:
    """T2-F8-02: Distinct classes [2:1] vs [3:1] have ZeroRel=False and distinct ratios."""
    t1 = _make_conformal_table(e2e, {(0, 1): Fraction(2), (0, 2): Fraction(1)})
    t2 = _make_conformal_table(e2e, {(0, 1): Fraction(3), (0, 2): Fraction(1)})
    assert _unwrap_ok(t1.zero_rel(t2)) is False
    rep1_r = _classify_obs(e2e, t1, "projective_edge_ratio", reference_edge=(0, 2))
    rep2_r = _classify_obs(e2e, t2, "projective_edge_ratio", reference_edge=(0, 2))
    assert rep1_r["descends"] is True and rep2_r["descends"] is True
    assert rep1_r["active_obstruction"] is False and rep1_r["zero_rel"] is False
    assert rep1_r["entry"].quotient_value == Fraction(2, 1)
    assert rep2_r["entry"].quotient_value == Fraction(3, 1)
    rep1_l = _classify_obs(e2e, t1, "proper_length_sq")
    assert rep1_l["descends"] is False and rep1_l["active_obstruction"] is True
    assert rep1_l["zero_rel"] is True


@pytest.mark.tier2
def test_f8_t2_refuses_unknown_observable_name(e2e: Any) -> None:
    """T2-F8-03: Unknown observable name raises ValueError/Err cleanly."""
    mod, sym = e2e.require_module_any(
        ["gr_l1.domain.regge.conformal_descent"],
        ["ObservableKind", "classify_observable_descent"],
    )
    if hasattr(mod, "ObservableKind"):
        assert _assert_refusal(mod.ObservableKind, "nonexistent_curvature_invariant") is not None
    else:
        t = _make_conformal_table(e2e, _canonical_conformal_lorentz_edges())
        assert _assert_refusal(sym, t, observable="nonexistent_curvature_invariant") is not None


@pytest.mark.tier2
def test_f8_t2_partially_supplied_scale_terms_still_obstructs_mass_dependent_obs(e2e: Any) -> None:
    """T2-F8-04: Supplying [L, T] without M still obstructs mass_action while [L/T] descends."""
    t = _make_conformal_table(e2e, _canonical_conformal_lorentz_edges())
    lt_only = _make_scale_terms(e2e, clock=Fraction(1, 2), mass=None)
    rep_vel = _classify_obs(e2e, t, "dihedral_angle_ratio", scale_terms=lt_only)
    rep_mass = _classify_obs(e2e, t, "mass_action", scale_terms=lt_only)
    assert _get_field(rep_vel, ["descends"]) is True
    assert _get_field(rep_mass, ["active_obstruction"]) is True


@pytest.mark.tier2
def test_f8_t2_lean4_cone_not_determine_interval_countermodel(
    e2e: Any, gr_lean4_dir: Path, tmp_path: Path
) -> None:
    """T2-F8-05: Lean FutureCausal agrees under rescaling while interval triggers obstruction."""
    _audit_lean_module(
        e2e,
        gr_lean4_dir,
        "ConformalScaleDescent",
        ["ActiveObstruction", "descend_exists_iff"],
        tmp_path,
    )
    stdout, _ = _run_lean_module_probe(
        e2e,
        gr_lean4_dir,
        tmp_path,
        "ConformalScaleDescent",
        "f8_cone_interval",
        "section E2EConfProbes\n"
        "open GR002.ExactRat GR002.ConformalScaleDescent\n"
        "private def coneIntervalT1 : SqTable 4 := kasnerAnisoBase\n"
        "private def coneIntervalT2 : SqTable 4 := rescaleTable 4 kasnerAnisoBase\n"
        "theorem e2e_f8_t2_05_cone_vs_interval_inst :\n"
        "    ZeroRel (conformalObs 4) coneIntervalT1 coneIntervalT2 ∧\n"
        "    causalSignObs 0 1 coneIntervalT1 = causalSignObs 0 1 coneIntervalT2 ∧\n"
        "    (∃ qbar : ConformalQuotient 4 → CausalSign,\n"
        "      ∀ X, qbar (pi X) = causalSignObs 0 1 X) ∧\n"
        "    ActiveObstruction (obsStage (conformalObs 4) (properIntervalSq 0 1))\n"
        "      coneIntervalT1 coneIntervalT2 ∧\n"
        "    ¬ ∃ qbar : ConformalQuotient 4 → Q,\n"
        "      ∀ X, qbar (pi X) = properIntervalSq 0 1 X := by\n"
        "  have hz : ZeroRel (conformalObs 4) coneIntervalT1 coneIntervalT2 :=\n"
        "    ⟨4, by decide, fun _ _ => rfl⟩\n"
        "  have hsign : causalSignObs 0 1 coneIntervalT1 = causalSignObs 0 1 coneIntervalT2 :=\n"
        "    causalSignObs_classConstant 4 0 1 coneIntervalT1 coneIntervalT2 hz\n"
        "  have hdesc : ∃ qbar : ConformalQuotient 4 → CausalSign,\n"
        "      ∀ X, qbar (pi X) = causalSignObs 0 1 X :=\n"
        "    (descend_exists_iff (conformalObs 4) (causalSignObs 0 1)).mpr\n"
        "      (causalSignObs_classConstant 4 0 1)\n"
        "  have hne : properIntervalSq 0 1 coneIntervalT1 ≠\n"
        "      properIntervalSq 0 1 coneIntervalT2 := by\n"
        "    decide\n"
        "  have hact : ActiveObstruction (obsStage (conformalObs 4) (properIntervalSq 0 1))\n"
        "      coneIntervalT1 coneIntervalT2 := ⟨trivial, hz, hne⟩\n"
        "  have hblk : ¬ ∃ qbar : ConformalQuotient 4 → Q,\n"
        "      ∀ X, qbar (pi X) = properIntervalSq 0 1 X :=\n"
        "    descend_blocked_of_activeObstruction (conformalObs 4) (properIntervalSq 0 1) hact\n"
        "  exact ⟨hz, hsign, hdesc, hact, hblk⟩\n"
        "#print axioms e2e_f8_t2_05_cone_vs_interval_inst\n"
        "end E2EConfProbes\n",
    )
    assert "e2e_f8_t2_05_cone_vs_interval_inst" in stdout


@pytest.mark.tier2
def test_f9_t2_refuses_singular_pinch_endpoint_t_zero_and_negative_t(e2e: Any) -> None:
    """T2-F9-01: Refuses singular t=0 and negative t=-1/4 in Kasner evaluators."""
    eval_fn = e2e.require_public_api("gr_l1.domain.regge.kasner", ["evaluate_kasner_vacuum_jet"])
    _, pinch_fn = e2e.require_module_any(
        ["gr_l1.domain.regge.conformal_descent", "gr_l1.domain.regge.kasner"],
        ["kasner_pinch_continuation"],
    )
    exp_k = (Fraction(2, 3), Fraction(2, 3), Fraction(-1, 3))
    for bad_t in (Fraction(0), Fraction(-1, 4)):
        res = eval_fn(exp_k, bad_t)
        assert res.is_err() and res.error.code == "NONPOSITIVE_TIME"
        _assert_refusal(pinch_fn, exponents=exp_k, u_values=(Fraction(1), bad_t))


@pytest.mark.tier2
def test_f9_t2_refuses_float_and_bool_in_kasner_exponents_and_time(e2e: Any) -> None:
    """T2-F9-02: Refuses float and bool in Kasner time and exponents."""
    eval_fn = e2e.require_public_api("gr_l1.domain.regge.kasner", ["evaluate_kasner_vacuum_jet"])
    exp_k = (Fraction(2, 3), Fraction(2, 3), Fraction(-1, 3))
    assert eval_fn(exp_k, 0.25).is_err()  # type: ignore[arg-type]
    assert eval_fn(exp_k, True).is_err()
    assert eval_fn((0.5, 0.5, 0.0), Fraction(1)).is_err()  # type: ignore[arg-type]


@pytest.mark.tier2
def test_f9_t2_refuses_invalid_kasner_exponents_violating_sum_or_sq(e2e: Any) -> None:
    """T2-F9-03: Refuses exponents violating sum=1, sum_sq=1, or length 3."""
    eval_fn = e2e.require_public_api("gr_l1.domain.regge.kasner", ["evaluate_kasner_vacuum_jet"])
    assert eval_fn((Fraction(1), Fraction(0), Fraction(1)), Fraction(1)).is_err()
    assert eval_fn((Fraction(1, 2), Fraction(1, 2), Fraction(0)), Fraction(1)).is_err()
    assert eval_fn((Fraction(1), Fraction(0)), Fraction(1)).is_err()  # type: ignore[arg-type]


@pytest.mark.tier2
def test_f9_t2_flat_kasner_degenerate_exponents_1_0_0_zero_kretschmann(e2e: Any) -> None:
    """T2-F9-04: Flat Kasner (1,0,0) has Ricci=0, Kretschmann=0, scale-dependent volume."""
    eval_fn = e2e.require_public_api("gr_l1.domain.regge.kasner", ["evaluate_kasner_vacuum_jet"])
    out = _unwrap_ok(eval_fn((Fraction(1), Fraction(0), Fraction(0)), Fraction(1, 10)))
    assert all(Fraction(x) == Fraction(0) for row in out["ricci"] for x in row)
    assert Fraction(out["kretschmann"]) == Fraction(0)


@pytest.mark.tier2
def test_f9_t2_extreme_small_rational_t_pinch_preserves_exactness(e2e: Any) -> None:
    """T2-F9-05: Exact Fraction arithmetic handles t=10^-6 yielding 64/27 * 10^24 cleanly."""
    eval_fn = e2e.require_public_api("gr_l1.domain.regge.kasner", ["evaluate_kasner_vacuum_jet"])
    _, pinch_fn = e2e.require_module_any(
        ["gr_l1.domain.regge.conformal_descent", "gr_l1.domain.regge.kasner"],
        ["kasner_pinch_continuation"],
    )
    exp_k = (Fraction(2, 3), Fraction(2, 3), Fraction(-1, 3))
    u_small = Fraction(1, 10**2)
    raw = _unwrap_ok(pinch_fn(exponents=exp_k, u_values=(Fraction(1), u_small)))
    rep = _normalize_kasner_report(raw)
    t_last, k_last = rep["kretschmann_pairs"][-1]
    assert t_last == Fraction(1, 10**6)
    assert k_last == Fraction(64, 27) * (10**24)
    jet = _unwrap_ok(eval_fn(exp_k, Fraction(1, 10**6)))
    assert jet["kretschmann"] == "64000000000000000000000000/27"


# ---------------------------------------------------------------------------
# Tier 3 — Cross-Feature Pairwise Integration (10 Tests across M1-M3)
# ---------------------------------------------------------------------------


@pytest.mark.tier3
def test_t3_01_f1_f2_intrinsic_regge_deficit_l1_closure_and_lean_duality(
    e2e: Any, gr_lean4_dir: Path, tmp_path: Path
) -> None:
    """T3-01 (F1+F2): Intrinsic Regge deficit cochain attains zero-gap LP duality matching Lean."""
    simplices = [(0, 1, 2, 3, 4), (1, 2, 3, 4, 5)]
    cpx = _unwrap_ok(
        _construct_intrinsic_4complex(e2e, _two_simplex_gluing_squares(True), simplices)
    )
    def_rep = _unwrap_ok(
        _call_first_method(cpx, ["hinge_boost_holonomy", "deficit_angle"], (2, 3, 4))
    )
    if hasattr(def_rep, "sector_invariants"):
        secs = def_rep.sector_invariants
        assert secs[0].metric_ratio_sq != secs[1].metric_ratio_sq
        def_val = secs[0].metric_ratio_sq - secs[1].metric_ratio_sq
    else:
        def_val = _as_fraction(def_rep, "def_val")
    assert def_val != Fraction(0)
    solve = e2e.require_public_api(
        "gr_l1.domain.solvers.exact_lp", ["solve_exact_l1_quotient_checked"]
    )
    lp = _unwrap_ok(
        solve([def_val, Fraction(0), Fraction(0)], [[-1, 1, 0], [0, -1, 1], [1, 0, -1]])
    )
    assert lp.duality_gap == Fraction(0) and lp.is_certified is True
    _audit_lean_module(
        e2e, gr_lean4_dir, "StrongLPDuality", ["weighted_l1_strong_duality_exists"], tmp_path
    )


@pytest.mark.tier3
def test_t3_02_f1_f3_intrinsic_hinge_holonomy_paired_with_covariant_observer(e2e: Any) -> None:
    """T3-02 (F1+F3): Intrinsic tilted 4-simplex holonomy pairs covariantly under joint boost."""
    simplices = [(0, 1, 2, 3, 4), (1, 2, 3, 4, 5)]
    cpx = _unwrap_ok(
        _construct_intrinsic_4complex(e2e, _two_simplex_gluing_squares(True), simplices)
    )
    def_rep = _unwrap_ok(
        _call_first_method(cpx, ["hinge_boost_holonomy", "deficit_angle"], (2, 3, 4))
    )
    if hasattr(def_rep, "sector_invariants"):
        secs = def_rep.sector_invariants
        def_val = secs[0].metric_ratio_sq - secs[1].metric_ratio_sq
    else:
        def_val = _as_fraction(def_rep, "def_val")
    gen = [[def_val * c for c in row] for row in _n4_matrix()]
    pair_fn = e2e.require_public_api(
        "gr_l1.domain.regge.lorentz_norm", ["observer_covariant_pairing"]
    )
    trans_fn = e2e.require_public_api("gr_l1.domain.regge.lorentz_norm", ["joint_boost_transport"])
    obs = _construct_observer_frame(e2e, dim=4)
    x_p, o_p = _unwrap_transport(_unwrap_ok(trans_fn(gen, obs, Fraction(2))))
    assert _as_fraction(_unwrap_ok(pair_fn(x_p, o_p))) == _as_fraction(
        _unwrap_ok(pair_fn(gen, obs))
    )


@pytest.mark.tier3
def test_t3_03_f2_f5_strong_lp_duality_certifies_glue_lp_residual(
    e2e: Any, gr_lean4_dir: Path, tmp_path: Path
) -> None:
    """T3-03 (F2+F5): Frustrated 3-patch diamond network gives zero-gap glue LP certificate."""
    _audit_lean_module(e2e, gr_lean4_dir, "StrongLPDuality", ["lp_strong_duality_exists"], tmp_path)
    glue_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_gluing", ["compute_glue_lp_residual"]
    )
    net = _make_specker_3cycle_network(e2e)
    receipt = _unwrap_ok(glue_fn(net))
    assert receipt.pairwise_compatible is True
    assert receipt.cech_h1_betti == 1
    assert _as_fraction(_get_field(receipt, ["phi_glue", "residual"]), "phi_glue") == Fraction(2)
    assert _as_fraction(_get_field(receipt, ["duality_gap", "gap"]), "gap") == Fraction(0)


@pytest.mark.tier3
def test_t3_04_f1_f7_intrinsic_edge_squares_projected_to_conformal_quotient(e2e: Any) -> None:
    """T3-04 (F1+F7): Rescaled (1,3) 4-simplices project to identical ConformalEdgeTable class."""
    e1 = _canonical_conformal_lorentz_edges(Fraction(1))
    e4 = _canonical_conformal_lorentz_edges(Fraction(4))
    _unwrap_ok(_construct_intrinsic_4complex(e2e, e1, [(0, 1, 2, 3, 4)]))
    _unwrap_ok(_construct_intrinsic_4complex(e2e, e4, [(0, 1, 2, 3, 4)]))
    t1 = _make_conformal_table(e2e, e1)
    t4 = _make_conformal_table(e2e, e4)
    r1 = _as_fraction(
        _unwrap_ok(_call_first_method(t1, ["projective_ratio", "edge_ratio"], (0, 1), (0, 2))),
        "r1",
    )
    r4 = _as_fraction(
        _unwrap_ok(_call_first_method(t4, ["projective_ratio", "edge_ratio"], (0, 1), (0, 2))),
        "r4",
    )
    assert r1 == r4


@pytest.mark.tier3
def test_t3_05_f3_f4_observer_frame_transport_preserves_diamond_overlap_pairing(e2e: Any) -> None:
    """T3-05 (F3+F4): Joint observer frame transport preserves diamond overlap pairing exactness."""
    trans_fn = e2e.require_public_api("gr_l1.domain.regge.lorentz_norm", ["joint_boost_transport"])
    pair_fn = e2e.require_public_api(
        "gr_l1.domain.regge.lorentz_norm", ["observer_covariant_pairing"]
    )
    obs = _construct_observer_frame(e2e, dim=4)
    n4 = _n4_matrix()
    x_p, o_p = _unwrap_transport(_unwrap_ok(trans_fn(n4, obs, Fraction(3))))
    assert _as_fraction(_unwrap_ok(pair_fn(x_p, o_p))) == _as_fraction(_unwrap_ok(pair_fn(n4, obs)))
    mix = _make_density_mixed_2(e2e)
    p0 = _make_patch(e2e, "D0", mix, (0,))
    p1 = _make_patch(e2e, "D1", mix, (0,))
    ov = _compute_overlap(e2e, p0, p1, shared_effects={"Z": _make_pauli_z_matrix(e2e)})
    assert len(ov.observer_pairings) == 1
    assert _get_field(ov, ["authority_effect"]) == "None"


@pytest.mark.tier3
def test_t3_06_f4_f5_overlap_terms_compatibility_vs_global_gluing_obstruction(e2e: Any) -> None:
    """T3-06 (F4+F5): Compatible Hasse overlaps still admit nonzero global H^1 / phi_glue."""
    glue_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_gluing", ["compute_glue_lp_residual"]
    )
    net = _make_specker_3cycle_network(e2e)
    receipt = _unwrap_ok(glue_fn(net))
    assert receipt.pairwise_compatible is True
    assert receipt.cech_h1_betti == 1
    assert _as_fraction(_get_field(receipt, ["phi_glue", "residual"]), "phi_glue") == Fraction(2)


@pytest.mark.tier3
def test_t3_07_f5_f6_schur_rank_glue_residual_and_c12_capacity_bound(e2e: Any) -> None:
    """T3-07 (F5+F6): Canonical 6x6 Gram Schur rank=1 & C12 deficit agree on capacity bound."""
    cap_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_gluing", ["horizon_capacity_deficit"]
    )
    c12_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_gluing", ["c12_descent_deficit_witness"]
    )
    payload = e2e.singular_gram_example_payload()
    net = _make_compatible_2patch_network(e2e)
    cap_r = _unwrap_ok(cap_fn(net, payload["gram"], payload["product_count"]))
    c12_w = _unwrap_ok(c12_fn(include_complete_control=True))
    c12_r = _extract_c12_receipt(c12_w, prefer_complete=False)
    assert cap_r.schur_rank == 1
    assert _get_field(c12_r, ["schur_rank", "additional_independent_directions"]) == 1
    assert c12_w.incomplete_receipt.schur_rank == 1


@pytest.mark.tier3
def test_t3_08_f7_f8_conformal_rescaling_invariant_vs_active_obstruction(e2e: Any) -> None:
    """T3-08 (F7+F8): Rescaling by 5/2 keeps angles descending, clears volume with scale Terms."""
    simplices = [(0, 1, 2, 3, 4)]
    t1 = _make_conformal_table(e2e, _canonical_conformal_lorentz_edges(Fraction(1)), simplices)
    t2 = _make_conformal_table(e2e, _canonical_conformal_lorentz_edges(Fraction(5, 2)), simplices)
    assert _unwrap_ok(t1.zero_rel(t2)) is True
    assert (
        _get_field(
            _classify_obs(e2e, t1, "dihedral_angle_ratio", probe_scale_factor=Fraction(5, 2)),
            ["descends"],
        )
        is True
    )
    rep_obs = _classify_obs(
        e2e, t1, "simplex_volume_sq", scale_terms=None, probe_scale_factor=Fraction(5, 2)
    )
    assert _get_field(rep_obs, ["active_obstruction"]) is True
    terms = _make_scale_terms(e2e, clock=Fraction(2, 5), mass=Fraction(1))
    rep_ok = _classify_obs(e2e, t1, "simplex_volume_sq", scale_terms=terms)
    assert _get_field(rep_ok, ["descends"]) is True


@pytest.mark.tier3
def test_t3_09_f8_f9_kasner_pinch_dichotomy_across_scale_singularity(e2e: Any) -> None:
    """T3-09 (F8+F9): Kasner pinch preserves Weyl anisotropy descent while Kretschmann obstructs."""
    _, pinch_fn = e2e.require_module_any(
        ["gr_l1.domain.regge.conformal_descent", "gr_l1.domain.regge.kasner"],
        ["kasner_pinch_continuation"],
    )
    u_vals = (Fraction(1), Fraction(1, 2), Fraction(1, 4))
    rep = _normalize_kasner_report(
        _unwrap_ok(
            pinch_fn(
                exponents=(Fraction(2, 3), Fraction(2, 3), Fraction(-1, 3)),
                u_values=u_vals,
                scale_terms=None,
            )
        )
    )
    assert [p[0] for p in rep["kretschmann_pairs"]] == [u**3 for u in u_vals]
    assert rep["conformal_descends"] is True
    assert rep["metric_active_obstruction"] is True


@pytest.mark.tier3
def test_t3_10_m1_m3_observer_frame_terms_vs_external_scale_terms_separation(e2e: Any) -> None:
    """T3-10 (M1+M3): ObserverFrameTerm and ExternalScaleTerms resolve disjoint obstructions."""
    simplices = [(0, 1, 2, 3, 4)]
    t1 = _make_conformal_table(e2e, _canonical_conformal_lorentz_edges(Fraction(1)), simplices)
    t2 = _make_conformal_table(e2e, _canonical_conformal_lorentz_edges(Fraction(2)), simplices)
    assert _unwrap_ok(t1.zero_rel(t2)) is True
    obs_frame = _construct_observer_frame(e2e, dim=4)
    assert (
        _get_field(
            _classify_obs(
                e2e, t1, "simplex_volume_sq", scale_terms=None, probe_scale_factor=Fraction(2)
            ),
            ["active_obstruction"],
        )
        is True
    )
    disc_fn = e2e.require_public_api(
        "gr_l1.domain.regge.lorentz_norm", ["missing_terms_discrepancy"]
    )
    boost_fn = e2e.require_public_api("gr_l1.domain.regge.lorentz_norm", ["lorentz_boost_matrix"])
    b_mat = _unwrap_ok(boost_fn(Fraction(2), 4))
    disc = _unwrap_ok(disc_fn(_n4_matrix(), obs_frame, b_mat))
    val = _as_fraction(
        disc
        if not isinstance(disc, Mapping) and not hasattr(disc, "discrepancy")
        else _get_field(disc, ["discrepancy", "residual", "delta", "value"]),
        "discrepancy",
    )
    assert val > Fraction(0)


# ---------------------------------------------------------------------------
# Tier 4 — Real-World End-to-End Application Workflows (5 Tests)
# ---------------------------------------------------------------------------


@pytest.mark.tier4
def test_t4_01_intrinsic_4d_cauchy_sandwich_and_joint_boost_transport(e2e: Any) -> None:
    """T4-01 (M1 E2E): Intrinsic 1+3 Cauchy sandwich + covariant observer transport."""
    cls = e2e.require_public_api(
        "gr_l1.domain.regge.cauchy_sandwich", ["IntrinsicCauchySandwich4Complex"]
    )
    spatial_edges = {
        (1, 2): Fraction(2),
        (1, 3): Fraction(2),
        (1, 4): Fraction(2),
        (2, 3): Fraction(2),
        (2, 4): Fraction(2),
        (3, 4): Fraction(2),
    }
    sw = _unwrap_ok(cls.from_foliation_data([(1, 2, 3, 4)], spatial_edges, dt=Fraction(1)))
    assert sw.is_spacelike_slice(0) and sw.is_spacelike_slice(1)
    assert sw.has_timelike_tracks()
    bulk_c4 = sw.lorentzian_complex
    assert _as_fraction(_unwrap_ok(bulk_c4.cayley_menger_det(bulk_c4.cells[4][0]))) > 0
    pair_fn = e2e.require_public_api(
        "gr_l1.domain.regge.lorentz_norm", ["observer_covariant_pairing"]
    )
    trans_fn = e2e.require_public_api("gr_l1.domain.regge.lorentz_norm", ["joint_boost_transport"])
    disc_fn = e2e.require_public_api(
        "gr_l1.domain.regge.lorentz_norm", ["missing_terms_discrepancy"]
    )
    boost_fn = e2e.require_public_api("gr_l1.domain.regge.lorentz_norm", ["lorentz_boost_matrix"])
    obs = _construct_observer_frame(e2e, dim=4)
    n4 = _n4_matrix()
    base = _as_fraction(_unwrap_ok(pair_fn(n4, obs)))
    for t in (Fraction(1, 2), Fraction(2), Fraction(5, 3)):
        x_p, o_p = _unwrap_transport(_unwrap_ok(trans_fn(n4, obs, t)))
        assert _as_fraction(_unwrap_ok(pair_fn(x_p, o_p))) == base
        b_mat = _unwrap_ok(boost_fn(t, 4))
        d = _unwrap_ok(disc_fn(n4, obs, b_mat))
        d_val = _as_fraction(
            d
            if not isinstance(d, Mapping) and not hasattr(d, "discrepancy")
            else _get_field(d, ["discrepancy", "residual", "delta", "value"]),
        )
        assert d_val == abs(t - Fraction(1)) * base


@pytest.mark.tier4
def test_t4_02_c12_two_boundary_causal_diamond_gluing_deficit_and_repair(e2e: Any) -> None:
    """T4-02 (M2 E2E): C12 two-boundary diamond network -> Schur & LP deficit -> repair."""
    glue_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_gluing", ["compute_glue_lp_residual"]
    )
    cap_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_gluing", ["horizon_capacity_deficit"]
    )
    c12_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_gluing", ["c12_descent_deficit_witness"]
    )
    net = _make_specker_3cycle_network(e2e)
    glue_rec = _unwrap_ok(glue_fn(net))
    assert glue_rec.pairwise_compatible is True and glue_rec.cech_h1_betti == 1
    assert _as_fraction(_get_field(glue_rec, ["phi_glue", "residual"])) == Fraction(2)
    payload = e2e.singular_gram_example_payload()
    cap_def = _unwrap_ok(cap_fn(net, payload["gram"], payload["product_count"]))
    assert (
        _get_field(
            cap_def,
            ["min_additional_bits", "min_additional_terms_bits", "min_terms_bits", "capacity_bits"],
        )
        >= 1
    )
    assert _get_field(cap_def, ["descends", "observable_descends"]) is False
    c12_w = _unwrap_ok(c12_fn(include_complete_control=True))
    assert c12_w.incomplete_receipt.schur_rank == 1
    assert c12_w.c2_incomplete_receipt.schur_rank == 1
    assert c12_w.c2_completed_receipt is not None
    assert c12_w.c2_completed_receipt.schur_rank == 0
    assert c12_w.c2_completed_receipt.observable_descends is True
    net_ok = _make_compatible_2patch_network(e2e)
    eye4 = [[Fraction(int(i == j)) for j in range(4)] for i in range(4)]
    cap_ok = _unwrap_ok(cap_fn(net_ok, eye4, 4))
    assert _get_field(cap_ok, ["schur_rank", "additional_independent_directions"]) == 0
    assert _get_field(cap_ok, ["descends", "observable_descends"]) is True


@pytest.mark.tier4
def test_t4_03_discrete_kasner_pinch_continuation_and_minimal_scale_terms(e2e: Any) -> None:
    """T4-03 (M3 E2E): Kasner s_e->0^+ conformal descent vs minimal ExternalScaleTerms repair."""
    _, pinch_fn = e2e.require_module_any(
        ["gr_l1.domain.regge.conformal_descent", "gr_l1.domain.regge.kasner"],
        ["kasner_pinch_continuation"],
    )
    u_vals = (Fraction(1), Fraction(1, 2), Fraction(1, 4), Fraction(1, 8), Fraction(1, 16))
    rep_no = _normalize_kasner_report(
        _unwrap_ok(
            pinch_fn(
                exponents=(Fraction(2, 3), Fraction(2, 3), Fraction(-1, 3)),
                u_values=u_vals,
                scale_terms=None,
            )
        )
    )
    assert rep_no["conformal_descends"] is True
    assert rep_no["metric_active_obstruction"] is True
    assert rep_no["min_scale_terms_count"] >= 1
    terms = _make_scale_terms(
        e2e,
        clock=Fraction(1, 2),
        mass=Fraction(3, 1),
        anchor_edge=(0, 4),
        anchor_interval_sq=Fraction(-1),
    )
    rep_yes = _normalize_kasner_report(
        _unwrap_ok(
            pinch_fn(
                exponents=(Fraction(2, 3), Fraction(2, 3), Fraction(-1, 3)),
                u_values=u_vals,
                scale_terms=terms,
            )
        )
    )
    assert rep_yes["metric_active_obstruction"] is False
    assert rep_yes["min_scale_terms_count"] == 0
    assert rep_yes["metric_rank_deficit"] == 0
    assert rep_yes["lmt_rank_deficit"] == 0


@pytest.mark.tier4
def test_t4_04_core_lean4_gr002_m1_m3_compilation_and_axiom_hygiene(
    e2e: Any, gr_lean4_dir: Path, tmp_path: Path
) -> None:
    """T4-04 (Core Lean 4 E2E): Toolchain v4.35.0 & 5 M1-M3 GR002 modules pass axiom audit."""
    tc = (gr_lean4_dir / "lean-toolchain").read_text(encoding="utf-8").strip()
    assert "4.35.0" in tc, f"Unexpected lean-toolchain: {tc!r}"
    targets = (
        (
            "StrongLPDuality",
            [
                "fm_feasibility_of_eliminated",
                "farkas_core",
                "lp_strong_duality_exists",
                "weighted_l1_strong_duality_exists",
            ],
        ),
        ("IntrinsicLorentzianRegge", ["SqTable", "cmMat", "gramMat"]),
        (
            "ObserverCovariantPairing",
            [
                "ObserverTerm",
                "phiObserver",
                "jointBoostAct",
                "phiObserver_joint_invariant",
                "missing_terms_discrepancy_eq",
            ],
        ),
        (
            "PatchGluingHorizon",
            ["OverlapTerms", "PatchNetwork", "phiGlue", "c12_descent_deficit_witness"],
        ),
        (
            "ConformalScaleDescent",
            [
                "ZeroRel",
                "ObsQuotient",
                "ActiveObstruction",
                "ExternalScaleTerms",
                "descend_exists_iff",
            ],
        ),
    )
    for stem, decls in targets:
        _audit_lean_module(e2e, gr_lean4_dir, stem, decls, tmp_path)
    audit_lean = gr_lean4_dir / "GR002" / "AxiomAudit.lean"
    assert audit_lean.is_file() and not e2e.audit_lean_file_source(audit_lean)


def _scan_ast_no_float_no_assert(py_file: Path, check_float: bool) -> list[str]:
    """Scan Python module AST for forbidden Assert nodes and float literals/coercions."""
    tree = ast.parse(py_file.read_text(encoding="utf-8"), filename=str(py_file))
    issues: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            issues.append(f"{py_file.name}:{node.lineno}: forbidden ast.Assert")
        elif check_float and isinstance(node, ast.Constant) and isinstance(node.value, float):
            issues.append(f"{py_file.name}:{node.lineno}: forbidden float literal {node.value!r}")
        elif (
            check_float
            and isinstance(node, ast.Call)
            and isinstance(node.func, ast.Name)
            and node.func.id == "float"
        ):
            issues.append(f"{py_file.name}:{node.lineno}: forbidden float() call")
    return issues


def _scan_intrinsic_nodes_no_float(py_file: Path) -> list[str]:
    """Scan Intrinsic* classes and from_edge_squares methods/functions for float."""
    tree = ast.parse(py_file.read_text(encoding="utf-8"), filename=str(py_file))
    issues: list[str] = []
    for node in ast.walk(tree):
        if not isinstance(node, (ast.ClassDef, ast.FunctionDef)):
            continue
        if "Intrinsic" in node.name or node.name == "from_edge_squares":
            for sub in ast.walk(node):
                if isinstance(sub, ast.Constant) and isinstance(sub.value, float):
                    issues.append(f"{py_file.name}:{sub.lineno}: float in {node.name}")
                elif isinstance(sub, ast.Name) and sub.id == "float":
                    issues.append(f"{py_file.name}:{sub.lineno}: float name in {node.name}")
    return issues


def _check_claim_hygiene_in_modules(e2e: Any, files: Sequence[Path]) -> list[str]:
    """Ensure docstrings, DomainError messages, and scope strings avoid forbidden hype words."""
    issues: list[str] = []
    for f in files:
        tree = ast.parse(f.read_text(encoding="utf-8"), filename=str(f))
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, str):
                lowered = node.value.lower()
                for word in e2e.FORBIDDEN_HYPE_WORDS:
                    if re.search(rf"\b{re.escape(word)}\b", lowered):
                        issues.append(
                            f"{f.name}:{node.lineno}: forbidden hype word {word!r} in string"
                        )
    return issues


def _check_terms_usage_in_modules(e2e: Any) -> list[str]:
    """Verify M1-M3 public outputs expose structured Terms (holds_on / supplies_terms)."""
    issues: list[str] = []
    obs = _construct_observer_frame(e2e, dim=4)
    jbt_fn = e2e.require_public_api("gr_l1.domain.regge.lorentz_norm", ["joint_boost_transport"])
    jt = _unwrap_ok(jbt_fn(_n4_matrix(), obs, Fraction(2)))
    if not obs.holds_on or not jt.supplies_terms:
        issues.append(
            "M1 ObserverFrameTerm/JointBoostTransportResult missing holds_on/supplies_terms"
        )
    net = _make_compatible_2patch_network(e2e, supplied_terms=("boundary_coherence",))
    cap_fn = e2e.require_public_api(
        "gr_l1.domain.presheaf.horizon_gluing", ["horizon_capacity_deficit"]
    )
    cap = _unwrap_ok(cap_fn(net, [[1, 0], [0, 1]], 1))
    if not net.patches[0].holds_on or not net.supplied_terms or not cap.required_supplies_terms:
        issues.append("M2 PatchNetwork/HorizonCapacityReceipt missing holds_on/supplies_terms")
    t = _make_conformal_table(e2e, _canonical_conformal_lorentz_edges())
    cls_fn = e2e.require_public_api(
        "gr_l1.domain.regge.conformal_descent", ["classify_observable_descent"]
    )
    rep = _unwrap_ok(cls_fn(t, observables=["proper_volume_sq"]))
    _, pinch_fn = e2e.require_module_any(
        ["gr_l1.domain.regge.conformal_descent", "gr_l1.domain.regge.kasner"],
        ["kasner_pinch_continuation"],
    )
    pinch = _unwrap_ok(pinch_fn())
    if not t.terms.holds_on or not rep.terms.holds_on or not pinch.terms.holds_on:
        issues.append("M3 ConformalEdgeTable/Report missing Terms.holds_on")
    return issues


@pytest.mark.tier4
def test_t4_05_clean_architecture_zero_float_zero_assert_and_claim_hygiene(
    e2e: Any, exp_root: Path
) -> None:
    """T4-05: AST domain purity, zero-float/zero-assert M1-M3 domain modules & Claim Hygiene."""
    ast_violations = e2e.check_domain_purity_ast(exp_root)
    assert not ast_violations, "Clean Architecture violations:\n" + "\n".join(ast_violations)

    presheaf_files = sorted((exp_root / "code" / "python" / "domain" / "presheaf").glob("*.py"))
    strict_exact = presheaf_files + [
        exp_root / "code" / "python" / "domain" / "regge" / "lorentz_norm.py",
        exp_root / "code" / "python" / "domain" / "regge" / "conformal_descent.py",
        exp_root / "code" / "python" / "domain" / "regge" / "kasner.py",
    ]
    intrinsic_compat = [
        exp_root / "code" / "python" / "domain" / "regge" / "lorentzian_regge.py",
        exp_root / "code" / "python" / "domain" / "regge" / "cauchy_sandwich.py",
    ]
    m_targets = [
        "code/python/domain/regge/lorentzian_regge.py",
        "code/python/domain/regge/cauchy_sandwich.py",
        "code/python/domain/regge/lorentz_norm.py",
        "code/python/domain/presheaf/horizon_gluing.py",
        "code/python/domain/regge/conformal_descent.py",
        "code/python/domain/regge/kasner.py",
    ]
    for rel in m_targets:
        assert (exp_root / rel).is_file(), f"Missing M1-M3 domain module: {rel}"

    issues: list[str] = []
    for f in strict_exact:
        issues.extend(_scan_ast_no_float_no_assert(f, check_float=True))
    for f in intrinsic_compat:
        issues.extend(_scan_ast_no_float_no_assert(f, check_float=False))
        issues.extend(_scan_intrinsic_nodes_no_float(f))
    issues.extend(_check_claim_hygiene_in_modules(e2e, [exp_root / r for r in m_targets]))
    issues.extend(_check_terms_usage_in_modules(e2e))
    assert not issues, "Exactness / Assert / Claim-Hygiene issues:\n" + "\n".join(issues)

    ruff_proc = e2e.run_ruff_check(
        m_targets + ["code/python/tests/e2e/test_e2e_relational_milestones.py"], cwd=exp_root
    )
    assert ruff_proc.returncode == 0, f"ruff failed:\n{ruff_proc.stdout}\n{ruff_proc.stderr}"
    mypy_proc = e2e.run_mypy_check(m_targets, cwd=exp_root)
    assert mypy_proc.returncode == 0, f"mypy failed:\n{mypy_proc.stdout}\n{mypy_proc.stderr}"
