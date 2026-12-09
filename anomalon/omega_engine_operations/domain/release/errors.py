"""Release measurement failures.

AuthorityEffect: None.
"""

from __future__ import annotations


class ReleaseMeasurementError(RuntimeError):
    """A release measurement or receipt check could not be completed."""


class VersionPinError(RuntimeError):
    """Host VERSION files and package manifests do not satisfy the pin."""
