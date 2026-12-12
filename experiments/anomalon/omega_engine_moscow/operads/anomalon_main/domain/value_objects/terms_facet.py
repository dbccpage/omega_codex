from __future__ import annotations

from enum import Enum


class TermsFacet(str, Enum):
    """Canonical lifecycle facet 5 of 5 under ``Terms`` terminology.

    Replaces legacy ``AdmissionFacet`` names while supporting backward-compatible
    mapping from ``Unadmitted`` / ``Admitted``.
    """

    UNHELD = "Unheld"
    HELD = "Held"
    RETIRED = "Retired"

    @classmethod
    def from_legacy_name(cls, raw: object) -> TermsFacet:
        if isinstance(raw, cls):
            return raw
        if type(raw) is not str:
            raise TypeError(f"Expected str or TermsFacet, got {type(raw).__name__}")
        mapping = {
            "Unheld": cls.UNHELD,
            "Unadmitted": cls.UNHELD,
            "Held": cls.HELD,
            "Admitted": cls.HELD,
            "Retired": cls.RETIRED,
        }
        if raw not in mapping:
            raise ValueError(f"Unknown TermsFacet or legacy admission value: {raw!r}")
        return mapping[raw]

    def to_legacy_name(self) -> str:
        return {
            TermsFacet.UNHELD: "Unadmitted",
            TermsFacet.HELD: "Admitted",
            TermsFacet.RETIRED: "Retired",
        }[self]
