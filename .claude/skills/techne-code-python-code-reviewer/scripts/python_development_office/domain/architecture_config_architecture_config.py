from __future__ import annotations

from dataclasses import dataclass, field
from .dependency_exception import DependencyException


@dataclass(frozen=True)
class ArchitectureConfig:
    source_roots: tuple[str, ...] = (
        "src",
        "app",
        "scripts",
        "ci",
        "omega_engine_atlas",
        "omega_engine_operations",
    )
    layers: dict[str, tuple[str, ...]] = field(
        default_factory=lambda: {
            "domain": ("domain", "entities", "models", "contracts"),
            "use_cases": ("use_cases", "services", "interactors"),
            "infrastructure": ("infrastructure", "adapters", "storage", "persistence", "gateways"),
            "presentation": (
                "frontend",
                "controllers",
                "views",
                "entrypoints",
                "cli",
                "web",
                "api",
            ),
        }
    )
    allowed_dependencies: dict[str, tuple[str, ...]] = field(
        default_factory=lambda: {
            "presentation": ("use_cases", "domain", "infrastructure"),
            "infrastructure": ("use_cases", "domain"),
            "use_cases": ("domain",),
            "domain": (),
        }
    )
    dependency_exceptions: tuple[DependencyException, ...] = ()
    forbidden_frameworks_in_domain: tuple[str, ...] = (
        "fastapi",
        "flask",
        "django",
        "sqlalchemy",
        "requests",
        "httpx",
        "aiohttp",
        "click",
        "typer",
    )
    test_file_patterns: tuple[str, ...] = ("test_*.py", "*_test.py", "tests/**")
    max_controller_loc: int = 400

    def __post_init__(self) -> None:
        pairs = [
            (exception.consumer, exception.provider) for exception in self.dependency_exceptions
        ]
        if len(pairs) != len(set(pairs)):
            raise ValueError("dependency_exceptions must contain unique consumer/provider pairs")
