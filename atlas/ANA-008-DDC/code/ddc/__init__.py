"""DDC (Discrete Deformation Calculus) Python reimplementation.
AuthorityEffect: None. Exact int/Fraction only; no floats in checks."""
from .alphabet import DdcOp, ALPHABET, LETTERS, UnknownLetter, from_letter, canonical_letter_strict, parse_legacy
from .tape import validate_tape, render, compose, TapeRuleViolation, REFUSAL_REASONS, INTAKE_REFUSALS, CANDIDATE_NORMAL_FORMS, DEMO_TAPES
from .cochain import BinaryLinearMap, BinaryCochainSegment, simplex_segment, triangle_closure, gamma2_face, deformation_admissible, maurer_cartan_obstruction
from .ops import State, verify_step, OpViolation, residual_progress_guard
from .rational import parse_residual_text, parse_residual_json, format_rational, contraction
__all__ = [n for n in dir() if not n.startswith("_")]
