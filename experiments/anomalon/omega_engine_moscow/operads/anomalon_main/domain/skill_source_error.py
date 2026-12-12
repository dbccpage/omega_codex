"""Failures while discovering or decoding owned skill declarations."""

from .domain_error import DomainError


class SkillSourceError(DomainError):
    """A skill declaration could not be read or decoded."""
