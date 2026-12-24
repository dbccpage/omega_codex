"""Analytic engines: skill dispatch and reasoning context.

SkillDispatcher scans .anomalon/skills/ and returns raw markdown context
for a query (keyword match against filenames) for use as a system prefix
by other agents.
"""

from anomalon_kernel.application.services.analytic.dispatcher import SkillDispatcher

__all__ = ["SkillDispatcher"]
