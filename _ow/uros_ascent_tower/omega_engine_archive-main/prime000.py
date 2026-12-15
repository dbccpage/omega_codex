"""Deprecated compatibility shim for the pre-rename ``prime000`` module.

``prime000`` was renamed to :mod:`oeprmalg0` under ADR-009
(``omega_engine/omega_business_contracts/docs/adr/adr-009-prime000-to-oeprmalg0-rename.md``).

The ADR requires that both rails move together and that neither breaks at the
boundary, so this module re-exports the new names under the old ones and emits a
``DeprecationWarning`` on import. It carries no logic of its own: the aliases are
the very same objects, so ``isinstance`` and identity comparisons hold across the
two spellings.

Removed only by a follow-on ADR that first demonstrates no caller imports it.
"""

from __future__ import annotations

import warnings

from .oeprmalg0 import SLOT_ORDER, Oeprmalg0Packet, run_oeprmalg0

warnings.warn(
    "omega_discrete_deformation_algebra.prime000 is deprecated; "
    "import omega_discrete_deformation_algebra.oeprmalg0 instead "
    "(Prime000Packet -> Oeprmalg0Packet, run_prime000 -> run_oeprmalg0). "
    "See ADR-009.",
    DeprecationWarning,
    stacklevel=2,
)

#: Deprecated alias of :class:`~.oeprmalg0.Oeprmalg0Packet`. Same object, not a subclass.
Prime000Packet = Oeprmalg0Packet

#: Deprecated alias of :func:`~.oeprmalg0.run_oeprmalg0`. Same function object.
run_prime000 = run_oeprmalg0

__all__ = [
    "Prime000Packet",
    "run_prime000",
    "Oeprmalg0Packet",
    "run_oeprmalg0",
    "SLOT_ORDER",
]
