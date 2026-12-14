import Aleph.«0.0.0.0.0.Mark»
import Aleph.«0.0.0.0.1.Relation»
import Aleph.«0.0.0.0.2.Reports»
import Aleph.«0.0.0.0.3.Obstruction»
import Aleph.«0.0.0.0.4.Refinement»
import Aleph.«0.0.0.0.5.AuthIncompleteness»
import Aleph.«0.0.0.0.6.TeachingInterface»
import Aleph.«0.2.1.0.0.Collision»
import Aleph.«0.1.5.0.0.ReportCapacity»
import Aleph.«0.4.0.0.0.CyclePeriod»
import Aleph.Woland.AdditiveRepair
import Aleph.Woland.GradedFactorization

/-!
# Aleph (vendored core subset for AlephSynthesis)

This is NOT the repository's full `fm/lean/Aleph.lean`. It is the vendored
Init-only core subset required by `AlephSynthesis.lean`, copied byte-for-byte
from `dbccpage/omega_codex` at pinned revision
`44c8016b6aeeeac6b95c7d5e09e56a1899dc4950`
(branch `chatgpt/big-thing-fu-roundtrip`):

- `Aleph.«0.0.0.0.0.Mark»` … `Aleph.«0.0.0.0.6.TeachingInterface»`
- `Aleph.«0.2.1.0.0.Collision»`
- `Aleph.«0.1.5.0.0.ReportCapacity»`
- `Aleph.«0.4.0.0.0.CyclePeriod»`
- `Aleph.Woland.AdditiveRepair`, `Aleph.Woland.GradedFactorization`

`Aleph.Woland.DirectedSystem` is NOT vendored: its `Finite` field is a
Mathlib declaration, so it is outside the Init-only vendor set. The
section-level bridge it would support is stated as an obligation in
ALEPH_SYNTHESIS.md.

See ALEPH_SYNTHESIS.md for the vendor manifest and the exact provenance.
-/
