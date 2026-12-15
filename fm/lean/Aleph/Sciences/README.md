# Aleph.Sciences — recomposed Mathlib-free Sciences residue (Slice C)

AuthorityEffect: None. Staged migration snapshot; not a canonical owner transfer. Origin:
`fm/lean/Sciences/` at `dbccpage/omega_codex` pin
`5eb6fab6adefea30ec142e2a336baf157911a226`. Full evidence:
[`RECOMPOSE_RECEIPT.md`](RECOMPOSE_RECEIPT.md).

58 modules: the transitive Mathlib-free closure of the 166 Sciences Lean
files (imports resolve only to core/`Std`, one existing Aleph module, or
other closure modules). Layout mirrors `Sciences/Physics/` with `Physics`
dropped: `Quantum/` (34 direct + `FermionSign/` 8 + `Gauge/` 2 +
`Majorana/` 7; `JordanQubit/` contributes 0 — all 7 excluded) and
`Relativity/` (7). Mechanical changes only: origin banner per file and
import rewriting to `Aleph.Sciences.*` (2 internal imports rewritten;
2 `import Std` kept — core `Std`, boundary-allowed; 1 pre-existing
`Aleph.«1.2.0.0.16.CoupledRelationalProjectors»` import kept).
No statement weakened; no `sorry`/`admit` tactic/`axiom`/`native_decide`/`Float`.

Annex aggregate: `../Sciences.lean` (`Aleph.Sciences`) imports all 58.

## Integration fence (PR #1428 review)

**Do not import `Aleph.Sciences` from `Aleph.lean` yet.** The original
Sciences modules remain canonical and this annex contains copies with the
same declaration namespaces, not forwarding modules.

Concrete witness: `Quantum/FiniteQM.lean` in the annex is identical
to the original `Sciences/Physics/Quantum/FiniteQM.lean` after removing
the provenance banner and leading whitespace. Both define
`FiniteQM.p2_sq_eq_p4_add_two_p22`. The existing aggregate imports
`Aleph.«0.5.0.0.0.QubitReadout»`, which imports the original bare
`FiniteQM` (Lake target `AlephQubitMatrixSource`). Importing both
declaration owners into the same environment is a duplicate-owner risk.

Before aggregate inclusion, choose one declaration owner per module,
preserve necessary compatibility imports, reconcile Lake roots and
downstream consumers, then build both the annex and the aggregate from
the real checkout. Do not delete original sources before that audit.

The historical standalone compile/axiom receipts remain scoped to the
staged environment. The previously unfetched
`Aleph.«1.2.0.0.16.CoupledRelationalProjectors»` dependency has identical
Git blob SHA `d5b5e2e7d43202fdf891e047eea08de9689ee0ea` at the source
pin and reviewed PR head `1375a66acaaf14ecea1d44fe68463e206657831c`. This establishes
repository stability between those refs, not identity with the stale
local copy used for the historical compile.

No aggregate import, Lake configuration, or theorem statement was
changed by this review correction.
