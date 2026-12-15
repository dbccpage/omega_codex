"""
--- yaml
title: intro_content
file_name: intro.py
file_location: ~/anomalon/anomalon_kernel/content/education/intro.py
status: Crystallized
invariance_level: Tier 3
logic_system: Subobject Classifier (Omega)
substrate: Python
lambda_id: LAMBDA-EDU-CONTENT-001
---

The Semantic Injection: Introduction to Anomalon
This module contains the seed content for the Anomalon Kernel.
"""

from anomalon_kernel.omega_py.omega_engine.python.education.lesson_factory import LessonFactory
from anomalon_kernel.domain.education.models import LessonAtom, PedagogicalMode

INTRO_ATOMS: list[LessonAtom] = [
    LessonFactory.create_atom(
        mode=PedagogicalMode.A_CONCEPT,
        title="The Anomalon Paradox"
    ),
    LessonFactory.create_atom(
        mode=PedagogicalMode.B_EXAMPLE,
        title="The Sevenfold Path"
    ),
    LessonFactory.create_atom(
        mode=PedagogicalMode.D_REFLECTION,
        title="Why do we bind?"
    )
]
