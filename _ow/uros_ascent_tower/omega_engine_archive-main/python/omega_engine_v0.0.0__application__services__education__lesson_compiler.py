"""
--- yaml
title: lesson_compiler
file_name: lesson_compiler.py
file_location: ~/anomalon/anomalon_kernel/engines/education/lesson_compiler.py
status: Crystallized
invariance_level: Tier 3
logic_system: Subobject Classifier (Omega)
substrate: Python
lambda_id: LAMBDA-EDU-ENGINE-003
---
"""

from anomalon_kernel.domain.education.models import LessonPlan, PedagogicalMode


class LessonCompiler:
    """Renders LessonPlans into human-readable formats (Markdown)."""

    @staticmethod
    def compile_to_markdown(plan: LessonPlan) -> str:
        """Compile a LessonPlan into a Markdown string."""
        lines = [f"# 📘 {plan.title}", ""]

        for atom in plan.atoms:
            emoji = "📄"
            prefix = "Unknown"

            if atom.atom_type == PedagogicalMode.A_CONCEPT:
                emoji = "🧠"
                prefix = "Concept"
                lines.append(f"## {emoji} {prefix}: {atom.title}")
            elif atom.atom_type == PedagogicalMode.B_EXAMPLE:
                emoji = "💡"
                prefix = "Example"
                lines.append(f"### {emoji} {prefix}: {atom.title}")
            elif atom.atom_type == PedagogicalMode.D_REFLECTION:
                emoji = "🧘"
                prefix = "Reflection"
                lines.append(f"> {emoji} {prefix}: {atom.title}")
            else:
                # Fallback for other modes
                prefix = atom.atom_type.value.capitalize()
                lines.append(f"### {prefix}: {atom.title}")

            lines.append("")  # Spacing

        return "\n".join(lines).strip()
