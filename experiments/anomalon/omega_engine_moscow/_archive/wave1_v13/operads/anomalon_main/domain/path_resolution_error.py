"""Expected failures resolving a path within a declared root."""

from .domain_error import DomainError


class PathResolutionError(DomainError):
    """A requested path cannot be resolved under the declared policy."""
