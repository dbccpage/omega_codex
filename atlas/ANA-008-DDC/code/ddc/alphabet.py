"""DDC alphabet. Canonical owner in Rust: omega_types::ddc_op::DdcOp.
This is an independent Python reimplementation; AuthorityEffect: None."""
from enum import Enum

class DdcOp(Enum):
    E = "ExactRepair"; R = "ResidualProjection"; C = "ContextExposure"
    I = "Integration"; LIFT = "Lift"; D = "Descent"; M = "Refusal"; T = "Terminalize"
    @property
    def letter(self): return "Λ" if self is DdcOp.LIFT else self.name

ALPHABET = tuple(DdcOp)  # spine order E R C I Λ D M T
LETTERS = tuple(op.letter for op in ALPHABET)
LIFT_ALIASES = {"\\Lambda": DdcOp.LIFT, "Lambda": DdcOp.LIFT, "Meta": DdcOp.LIFT}
_BY_LETTER = {op.letter: op for op in ALPHABET}

class UnknownLetter(ValueError):
    def __init__(self, raw): self.raw = raw; super().__init__(f"UnknownLetter({raw!r})")

def from_letter(s):
    """Exact match, no trimming/case-folding. Refuses 'L','P','CP','e',''."""
    if not isinstance(s, str): raise UnknownLetter(s)
    if s in _BY_LETTER: return _BY_LETTER[s]
    if s in LIFT_ALIASES: return LIFT_ALIASES[s]
    raise UnknownLetter(s)

def canonical_letter_strict(s):
    if isinstance(s, str) and s in _BY_LETTER: return _BY_LETTER[s]
    raise UnknownLetter(s)

def parse_legacy(s):
    """Parser dialect (recorded drift): trim, from_letter, legacy L->Λ.
    Unknown runes refused here (Rust parser passed them through; not kept)."""
    if not isinstance(s, str): raise UnknownLetter(s)
    t = s.strip()
    if t == "L": return DdcOp.LIFT
    return from_letter(t)
