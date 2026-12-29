"""Canonical tape rules (Rust tape_rules.rs semantics)."""
from .alphabet import DdcOp, UnknownLetter, from_letter

class TapeRuleViolation(ValueError):
    def __init__(self, code, letter=None, index=None):
        self.code, self.letter, self.index = code, letter, index
        super().__init__(f"{code}({letter!r}) at {index}" if letter is not None else code)

def validate_tape(raw_letters):
    """Sequence of raw letter strings -> tuple[DdcOp], or first violation.
    Check order per letter: unknown-letter before control rules.
    M binds only the immediately following letter (M,C,E valid)."""
    raw = list(raw_letters)
    if not raw: raise TapeRuleViolation("EmptyTape")
    out, state = [], "Open"  # Open | Refused | Terminalized
    for i, s in enumerate(raw):
        try: op = from_letter(s)
        except UnknownLetter: raise TapeRuleViolation("UnknownLetter", s, i) from None
        if state == "Terminalized":
            raise TapeRuleViolation("LetterAfterTerminal", op.letter, i)
        if state == "Refused" and op not in (DdcOp.C, DdcOp.LIFT, DdcOp.T):
            raise TapeRuleViolation("RefusalAbsorbing", op.letter, i)
        out.append(op)
        state = "Terminalized" if op is DdcOp.T else "Refused" if op is DdcOp.M else "Open"
    return tuple(out)

def render(ops, sep=" "): return sep.join(op.letter for op in ops)

REFUSAL_REASONS = (
    "REFUSED_INVALID_WITNESS","REFUSED_BUDGET_EXHAUSTED","REFUSED_NON_ZERO_CURL",
    "REFUSED_UNLICENSED_LIFT","REFUSED_LIFT_TRIGGER","REFUSED_MISSING_LOSS_LEDGER",
    "REFUSED_MISSING_RECEIPT","REFUSED_REQUIRES_LIFT","REFUSED_DETECTOR_INADEQUATE",
    "REFUSED_OPEN_OBSTRUCTION")
# Paper intake refusals: belong in IntakeTrace, never in-tape.
INTAKE_REFUSALS = ("REFUSED_UNTYPED","REFUSED_UNGROUNDED_LOCUS","ADAPTER_INADEQUATE")

def compose(t1, t2, *, boundary_match, archival_wrapping=False):
    """Paper §16 partial composition; result revalidated as a tape."""
    if not boundary_match: raise TapeRuleViolation("BoundaryMismatch")
    if t1 and t1[-1] is DdcOp.T and not archival_wrapping:
        raise TapeRuleViolation("LetterAfterTerminal", t2[0].letter if t2 else None)
    if archival_wrapping: return tuple(t1) + tuple(t2)  # wrapping outside active trace
    return validate_tape([op.letter for op in tuple(t1)+tuple(t2)])

CANDIDATE_NORMAL_FORMS = ("C·R·E·I·T","C·R·M·T","C·R·Λ·I·T","D·I·T")  # candidates, not theorems
DEMO_TAPES = {"demo1":"C R E T","demo1_refusal":"C R M T","demo2":"C R M T",
              "demo3_lce":"C R Λ T","demo3_no_lce":"C R M T","demo4":"C M T",
              "demo5_no_ledger":"D M T","autopoietic":"C R E I T",
              "self_examination":"C R Λ I T","allo_poietic":"D I T"}
