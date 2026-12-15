"""
--- yaml
title: syllabus
file_name: syllabus.py
file_location: ~/anomalon/anomalon_kernel/content/education/syllabus.py
status: Crystallized
invariance_level: Tier 3
logic_system: Subobject Classifier (Omega)
substrate: Python
lambda_id: LAMBDA-EDU-CONTENT-002
---

The First Syllabus: The Anomalon Foundation
Aggregates the introductory atoms into a coherent LessonPlan.
"""

from anomalon_kernel.domain.content.education.intro import INTRO_ATOMS
from anomalon_kernel.domain.education.models import LessonPlan

ANOMALON_FOUNDATION_PLAN = LessonPlan(
    lesson_code="000",
    title="The Anomalon Foundation",
    description="From Void to Distinction — the philosophical prologue.",
    atoms=INTRO_ATOMS,
    blog_posts=[],
)
