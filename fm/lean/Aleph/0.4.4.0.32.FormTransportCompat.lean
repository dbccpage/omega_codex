import Aleph.«0.4.4.0.28.Derivation»
import Derivation.FormTransport

/-!
# Aleph.«0.4.4.0.32.FormTransportCompat»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/19L57G1/Derivation/FormTransportCompat.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
This module is not imported from Aleph.lean. It imports pfp Derivation modules. Those modules declare the same Derivation names as Aleph.«0.0.2.3.3.DerivationBasic». The joint environment does not support that load. The declarations in this file stay.
-/

/-!
# Import-compatibility probe for the parked `FormTransport`

A parked module is compiled alone by the per-module census, so a name it
declares can silently collide with a declaration in the public `Derivation`
root target and no gate would notice -- until a downstream file imports both.
That happened once: an earlier `FormTransport` declared `Iso`, which already
exists in `Minimality.lean` (root-imported), and the collision surfaced only
under `import Derivation; import Derivation.FormTransport`.

This module IS those two imports.  It carries no declarations; its only job
is to force the root and the parked module into one environment, so the
census build fails on any such collision at the source, not downstream.

Scope: this probe covers `FormTransport` (and, transitively, `FormRenaming`)
only.  The older parked modules `Breaking` and `Composing` are not probed
here; a full guard would add one probe per parked module.

AuthorityEffect: None.  Parked; no declarations, hence no axiom footprint.
-/
