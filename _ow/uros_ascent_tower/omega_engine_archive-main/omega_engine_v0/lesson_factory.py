"""
--- yaml
title: lesson_factory
file_name: lesson_factory.py
file_location: ~/anomalon/anomalon_kernel/engines/education/lesson_factory.py
status: Crystallized
invariance_level: Tier 3
logic_system: Subobject Classifier (Omega)
substrate: Python
lambda_id: LAMBDA-EDU-ENGINE-002
---
"""

import uuid

from anomalon_kernel.domain.education.models import LessonAtom, LessonStatus, PedagogicalMode


class LessonFactory:
    """Factory for creating LessonAtoms.

    Implements the Crystal Moulds pattern for generating valid educational content.
    """

    @staticmethod
    def create_atom(mode: PedagogicalMode, title: str) -> LessonAtom:
        """Create a new LessonAtom with a unique ID and Draft status.

        Args:
            mode: one of the 7 Pedagogical Modes (A-G).
            title: The title of the lesson atom.

        Returns:
            A new LessonAtom instance with a generated UUID.
        """
        return LessonAtom(
            atom_id=str(uuid.uuid4()),
            atom_type=mode,
            title=title,
            status=LessonStatus.DRAFT,
        )
