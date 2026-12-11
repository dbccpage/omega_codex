import Aleph.«0.4.4.0.28.Derivation»
import Aleph.«0.4.4.0.34.IsoBridge»

/-!
# Aleph.«0.4.4.0.35.IsoBridgeCompat»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/19L57G1/Derivation/IsoBridgeCompat.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
This module is not imported from Aleph.lean. It imports Aleph.«0.4.4.0.34.IsoBridge», which imports pfp Derivation.IsoCanon. That name clashes with Aleph.«0.0.2.3.3.DerivationBasic» in one environment. The declarations in this file stay.
-/

/-!
# Import-compatibility probe for the parked `IsoBridge`

`IsoBridge` imports `IsoCanon` (itself parked), not the full `Derivation`
root, so compiling it alone would not catch a name it declares colliding with
a root module.  This module imports both the root target and `IsoBridge`, so
the per-module census build fails on any such collision at the source.

It carries no declarations.  Scope: this probe covers `IsoBridge` (and,
transitively, its parked imports `IsoCanon`, `IsoCollapse`, `FormRenaming`)
only.

AuthorityEffect: None.  Parked; no declarations, hence no axiom footprint.
-/
