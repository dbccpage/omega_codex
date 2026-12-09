"""The OEOS Python layers live on the package root."""

from pathlib import Path


def test_python_layers_live_on_the_package_root() -> None:
    root = Path(__file__).resolve().parents[1]
    assert root.name == "omega_engine_operating_system"
    assert not (root / "python").exists()
    for name in ("adapters", "application", "domain", "entrypoints", "infrastructure"):
        assert (root / name / "__init__.py").is_file(), name
    domain_init = (root / "domain" / "__init__.py").resolve()
    assert domain_init.parent.parent == root
