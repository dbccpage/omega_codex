"""
--- yaml
title: cli_interface
file_name: cli.py
file_location: ~/anomalon/anomalon_kernel/interfaces/cli.py
status: Crystallized
invariance_level: Tier 3
logic_system: Subobject Classifier (Omega)
substrate: Python
lambda_id: LAMBDA-EDU-CLI-001
---
"""

from anomalon_kernel.omega_py.omega_engine.education.lesson_compiler import LessonCompiler
from anomalon_kernel.domain.content.education.syllabus import ANOMALON_FOUNDATION_PLAN


def render_foundation() -> None:
    """Project the Anomalon Foundation syllabus to stdout."""
    markdown = LessonCompiler.compile_to_markdown(ANOMALON_FOUNDATION_PLAN)
    print(markdown)
