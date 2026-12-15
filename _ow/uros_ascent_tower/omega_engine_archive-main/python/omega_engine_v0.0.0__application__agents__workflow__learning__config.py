"""
--- yaml
title: config
file_name: config.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow/learning/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""Learning Loop Configuration.

YAML-based configuration for pattern graduation thresholds and settings.

Sprint 029 - STORY-029-001: Pattern occurrence threshold config
"""

import threading
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

import yaml

# Default config file location
DEFAULT_CONFIG_PATH = Path(__file__).parent / "learning_config.yaml"


@dataclass(frozen=True)
class GraduationThresholds:
    """Thresholds for pattern graduation eligibility."""

    min_occurrences: int = 5  # Minimum times pattern must occur
    min_success_rate: float = 0.95  # Minimum success rate (0-1)
    min_cost_savings: float = 0.10  # Minimum $ saved per execution
    max_complexity_score: int = 3  # Maximum complexity (1-5 scale)
    cooldown_hours: int = 24  # Hours to wait after last occurrence


@dataclass(frozen=True)
class CodeGenerationSettings:
    """Settings for handler code generation."""

    output_dir: str = "mcp_servers/agents/workflow/dispatch/handlers"
    template_dir: str = "mcp_servers/agents/workflow/learning/templates"
    handler_prefix: str = "graduated_"
    include_docstring: bool = True
    include_tests: bool = True
    test_output_dir: str = "tests/graduated"


@dataclass(frozen=True)
class MetricsSettings:
    """Settings for graduation metrics tracking."""

    track_cost_savings: bool = True
    track_token_reduction: bool = True
    track_latency_improvement: bool = True
    retention_days: int = 90


@dataclass
class LearningConfig:
    """Complete learning loop configuration."""

    graduation: GraduationThresholds = field(default_factory=GraduationThresholds)
    code_generation: CodeGenerationSettings = field(default_factory=CodeGenerationSettings)
    metrics: MetricsSettings = field(default_factory=MetricsSettings)
    enabled: bool = True
    auto_graduate: bool = False  # If True, auto-commit generated handlers


def load_config(config_path: Path | None = None) -> LearningConfig:
    """Load learning configuration from YAML file.

    Args:
        config_path: Path to config file. Defaults to learning_config.yaml

    Returns:
        LearningConfig with loaded or default values
    """
    path = config_path or DEFAULT_CONFIG_PATH

    if not path.exists():
        return LearningConfig()

    with open(path, encoding="utf-8") as f:
        data = yaml.safe_load(f) or {}

    return _parse_config(data)


def _parse_config(data: dict[str, Any]) -> LearningConfig:
    """Parse configuration from dict."""
    graduation_data = data.get("graduation", {})
    code_gen_data = data.get("code_generation", {})
    metrics_data = data.get("metrics", {})

    return LearningConfig(
        graduation=GraduationThresholds(
            min_occurrences=graduation_data.get("min_occurrences", 5),
            min_success_rate=graduation_data.get("min_success_rate", 0.95),
            min_cost_savings=graduation_data.get("min_cost_savings", 0.10),
            max_complexity_score=graduation_data.get("max_complexity_score", 3),
            cooldown_hours=graduation_data.get("cooldown_hours", 24),
        ),
        code_generation=CodeGenerationSettings(
            output_dir=code_gen_data.get(
                "output_dir",
                "mcp_servers/agents/workflow/dispatch/handlers",
            ),
            template_dir=code_gen_data.get(
                "template_dir",
                "mcp_servers/agents/workflow/learning/templates",
            ),
            handler_prefix=code_gen_data.get("handler_prefix", "graduated_"),
            include_docstring=code_gen_data.get("include_docstring", True),
            include_tests=code_gen_data.get("include_tests", True),
            test_output_dir=code_gen_data.get("test_output_dir", "tests/graduated"),
        ),
        metrics=MetricsSettings(
            track_cost_savings=metrics_data.get("track_cost_savings", True),
            track_token_reduction=metrics_data.get("track_token_reduction", True),
            track_latency_improvement=metrics_data.get("track_latency_improvement", True),
            retention_days=metrics_data.get("retention_days", 90),
        ),
        enabled=data.get("enabled", True),
        auto_graduate=data.get("auto_graduate", False),
    )


def save_config(config: LearningConfig, config_path: Path | None = None) -> None:
    """Save configuration to YAML file.

    Args:
        config: Configuration to save
        config_path: Path to save to. Defaults to learning_config.yaml
    """
    path = config_path or DEFAULT_CONFIG_PATH
    path.parent.mkdir(parents=True, exist_ok=True)

    data = {
        "enabled": config.enabled,
        "auto_graduate": config.auto_graduate,
        "graduation": {
            "min_occurrences": config.graduation.min_occurrences,
            "min_success_rate": config.graduation.min_success_rate,
            "min_cost_savings": config.graduation.min_cost_savings,
            "max_complexity_score": config.graduation.max_complexity_score,
            "cooldown_hours": config.graduation.cooldown_hours,
        },
        "code_generation": {
            "output_dir": config.code_generation.output_dir,
            "template_dir": config.code_generation.template_dir,
            "handler_prefix": config.code_generation.handler_prefix,
            "include_docstring": config.code_generation.include_docstring,
            "include_tests": config.code_generation.include_tests,
            "test_output_dir": config.code_generation.test_output_dir,
        },
        "metrics": {
            "track_cost_savings": config.metrics.track_cost_savings,
            "track_token_reduction": config.metrics.track_token_reduction,
            "track_latency_improvement": config.metrics.track_latency_improvement,
            "retention_days": config.metrics.retention_days,
        },
    }

    with open(path, "w", encoding="utf-8") as f:
        yaml.dump(data, f, default_flow_style=False, sort_keys=False)


# Global config instance
_config: LearningConfig | None = None
_config_lock = threading.Lock()


def get_config() -> LearningConfig:
    """Get the global learning configuration."""
    global _config
    if _config is None:  # Fast path (no lock)
        with _config_lock:
            if _config is None:  # Double-check under lock
                _config = load_config()
    return _config


def reload_config(config_path: Path | None = None) -> LearningConfig:
    """Reload configuration from file."""
    global _config
    _config = load_config(config_path)
    return _config
