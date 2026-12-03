"""RH laboratory relocate hygiene — no workstation-local links; path semantics.

AuthorityEffect: None.

Representative experiment execution uses in-process core computation only
(no write to committed result JSON).
"""

from __future__ import annotations

import importlib.util
import math
import sys
from pathlib import Path

PACKET = Path(__file__).resolve().parents[1]
REPO = next(
    p
    for p in [PACKET, *PACKET.parents]
    if (p / "omega_engine").is_dir() and (p / ".git").exists()
)

MANIFESTS = (
    PACKET / "_cycles_manifest.md",
    PACKET / "_experiments_manifest.md",
    PACKET / "_proof_manifest.md",
)


def test_canonical_manifests_reject_workstation_file_urls() -> None:
    for path in MANIFESTS:
        assert path.is_file(), path
        text = path.read_text(encoding="utf-8")
        assert "file:///" not in text.lower(), f"{path.name} still has file:// URLs"


def test_no_hardcoded_playpen_path_in_python_tooling() -> None:
    needle = "research/" + "playpen/" + "riemann_hypothesis"
    bad = []
    for py in PACKET.rglob("*.py"):
        if py.name == "test_relocation_path_hygiene.py":
            continue
        text = py.read_text(encoding="utf-8")
        if needle in text:
            bad.append(str(py.relative_to(PACKET)))
    assert not bad, f"hard-coded old playpen path in {bad}"


def test_laboratory_relocate_receipt_present_and_bound() -> None:
    # The witness for THIS package's current location. The prior receipt, at
    # omega_engine/research/ooutwire_docs/..., was never carried into this
    # repository; that absence is recorded inside the receipt below.
    receipt = PACKET / "laboratory_relocate_receipt.yaml"
    assert receipt.is_file()
    text = receipt.read_text(encoding="utf-8")
    assert "riemann_hypothesis" in text
    assert "relocate_base_commit" in text
    assert "redirect_stubs" in text
    assert "path_only_file_count" in text


def test_representative_experiment_core_runs_from_new_locus() -> None:
    """Execute EXP-C001 core at new locus without writing committed JSON."""
    exp = PACKET / "experiments" / "exp_c001_finite_wn.py"
    assert exp.is_file()
    # __file__-relative packet root is parents[1] from experiments/
    assert (exp.resolve().parents[1] / "src").is_dir()
    spec = importlib.util.spec_from_file_location("exp_c001_reloc", exp)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    # Register before exec_module so @dataclass can resolve the module ns.
    sys.modules["exp_c001_reloc"] = mod
    sys.path.insert(0, str(exp.parent))
    try:
        spec.loader.exec_module(mod)
        N, M = 5, 2
        L = math.log(N)
        basis = mod.HatBasis(L=L, M=M)
        H, evals, meta_list = mod.convolution_basis_matrices(basis, N)
        assert H is not None
        assert evals is not None
        assert meta_list
        assert "min_eigenvalue" in meta_list[0]
    finally:
        sys.modules.pop("exp_c001_reloc", None)
        if str(exp.parent) in sys.path:
            sys.path.remove(str(exp.parent))
