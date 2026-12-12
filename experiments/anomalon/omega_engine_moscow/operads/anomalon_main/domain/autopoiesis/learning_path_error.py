from .autopoiesis_error import AutopoiesisError


class LearningPathError(AutopoiesisError, ValueError):
    """An external candidate names a forbidden workspace path."""
