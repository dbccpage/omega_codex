import Aleph.«0.4.4.0.28.Derivation»
import Derivation.IsoCanon

/-!
# Aleph.«0.4.4.0.36.IsoCanonCompat»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/19L57G1/Derivation/IsoCanonCompat.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
This module is not imported from Aleph.lean. It imports pfp Derivation modules. Those modules declare the same Derivation names as Aleph.«0.0.2.3.3.DerivationBasic». The joint environment does not support that load. The declarations in this file stay.
-/

/-!
# Import-compatibility probe for the parked `IsoCanon`

`IsoCanon` imports `IsoCollapse`, `TransitionTransport`, and `FormRenaming`,
not the full `Derivation` root, so compiling it alone would not catch a name
it declares colliding with a root module outside those cones.  This module imports both the
root target and `IsoCanon`, so the per-module census build fails on any such
collision at the source.

It carries no declarations.  Scope: this probe covers `IsoCanon` (and,
transitively, its parked imports `IsoCollapse` and `FormRenaming`) only.

AuthorityEffect: None.  Parked; no declarations, hence no axiom footprint.
-/
