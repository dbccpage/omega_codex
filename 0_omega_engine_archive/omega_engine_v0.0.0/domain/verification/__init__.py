"""
Verification Domain — public surface for physics checks and manifold assessments.

Energy justification: single-point import reduces coupling; every consumer
that needs LimitingCaseChecker pays one import instead of reaching into
the submodule.  This pays for its existence by lowering fan-out entropy.
"""
from .limiting_case_checker import LimitingCaseChecker, ManifoldAssessment

__all__ = ["LimitingCaseChecker", "ManifoldAssessment"]
