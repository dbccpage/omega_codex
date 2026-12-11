"""Integration checks for the finite quantum Regge bridge that remains in anomalon.

Discrete gravity sources now live in omega_codex
`code/rust/sciences/physics/relativity/general_relativity`.

AuthorityEffect: None.
"""

from pathlib import Path
import subprocess
import pytest


def get_repo_root() -> Path:
    current = Path(__file__).resolve()
    for parent in current.parents:
        if (parent / ".git").exists():
            return parent
    raise RuntimeError("Repository root not found")


@pytest.fixture(scope="module")
def repo_root() -> Path:
    return get_repo_root()


@pytest.fixture(scope="module")
def qp_crate_src(repo_root: Path) -> Path:
    return repo_root / "omega_engine" / "crates_rs" / "omega_quantum_physics" / "src"


class TestReggeCalculusSourceStructure:
    """The quantum bridge stays here. Discrete gravity sources do not."""

    def test_chapter_6_quantum_regge_bridge_in_quantum_physics(self, qp_crate_src: Path):
        bridge_path = qp_crate_src / "quantum_regge_bridge.rs"
        assert bridge_path.exists()
        content = bridge_path.read_text(encoding="utf-8")
        assert "SimplicialSpinNetworkState" in content
        assert "DiscreteMiniSuperspaceWheelerDeWitt" in content
        assert "simplicial_dirac_to_matrix" not in content
        assert "simplicial_dirac_spectrum" not in content
        assert "simplicial_dirac_thermal_state" in content
        assert "simplicial_dirac_dephasing_channel" in content
        assert "simplicial_dirac_dissipation_channel" in content
        assert "wavefunction_to_density_matrix" in content
        assert "scale_factor_dephasing_channel" in content
        assert "apply_scale_factor_decoherence" in content
        assert "AnisotropicBianchiWheelerDeWitt" in content
        assert "directional_dephasing_channel" in content
        assert "directional_decoherence_rates" in content
        assert "apply_anisotropic_decoherence" in content
        assert "AuthorityEffect None" in content


class TestReggeCalculusRustVerification:
    """Verifies the remaining quantum Regge bridge tests."""

    def test_quantum_physics_regge_bridge_passes(self, repo_root: Path):
        crates_dir = repo_root / "omega_engine" / "crates_rs"
        cmd = [
            "cargo",
            "test",
            "-p",
            "omega_quantum_physics",
            "--lib",
            "quantum_regge_bridge",
        ]
        result = subprocess.run(cmd, cwd=str(crates_dir), capture_output=True, text=True)
        assert result.returncode == 0, f"cargo test failed:\nSTDOUT:\n{result.stdout}\nSTDERR:\n{result.stderr}"
        assert "test result: ok. 7 passed" in result.stdout

