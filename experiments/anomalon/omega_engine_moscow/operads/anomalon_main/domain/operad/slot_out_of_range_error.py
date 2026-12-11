"""A named composition slot lies outside the outer operation's input boundary."""

from .arity_mismatch_error import ArityMismatchError


class SlotOutOfRangeError(ArityMismatchError):
    code = "SLOT_OUT_OF_RANGE"
