# Aleph.Sciences — canonical Mathlib-free Sciences residue (Slice C)

AuthorityEffect: None. **Canonical owner** after the PR #1428
single-owner migration (see
[`SINGLE_OWNER_MIGRATION.md`](SINGLE_OWNER_MIGRATION.md)). Origin:
`fm/lean/Sciences/` at `dbccpage/omega_codex` pin
`5eb6fab6adefea30ec142e2a336baf157911a226`. Full evidence:
[`RECOMPOSE_RECEIPT.md`](RECOMPOSE_RECEIPT.md).

58 modules: the transitive Mathlib-free closure of the 166 Sciences Lean
files. Layout mirrors `Sciences/Physics/` with `Physics` dropped:
`Quantum/` (34 direct + `FermionSign/` 8 + `Gauge/` 2 + `Majorana/` 7;
`JordanQubit/` contributes 0) and `Relativity/` (7). Mechanical changes
only: origin banner per file and import rewriting to `Aleph.Sciences.*`
(2 internal imports; 2 `import Std` kept — core `Std`; 1 pre-existing
`Aleph.«1.2.0.0.16.CoupledRelationalProjectors»` import kept).
No statement weakened; no `sorry`/`admit`/`axiom`/`native_decide`/`Float`.

Annex aggregate: `../Sciences.lean` (`Aleph.Sciences`) imports all 58,
and `Aleph.lean` imports `Aleph.Sciences`.

## Single-owner migration (PR #1428 review response)

The review correctly identified duplicate declaration ownership: the
annex copied declarations while the Sciences originals remained
canonical and reachable from the aggregate (e.g.
`Aleph.«0.5.0.0.0.QubitReadout»` → bare `import FiniteQM`, both defining
`FiniteQM.p2_sq_eq_p4_add_two_p22`).

Resolution: **the annex is now the sole declaration owner** for these
58 modules. Each `fm/lean/Sciences/Physics/<rel>` original is replaced
by a compatibility shim containing only
`import Aleph.Sciences.<...>` plus a provenance comment, so every
bare-name consumer (`import FiniteQM`, `import HappyMincut`,
`import Majorana.ReadoutObstructions`, …) keeps working and resolves
to the same declarations. No declaration is defined twice in any
closure reachable from `Aleph.lean` or from the Sciences shim roots.
Lake change is additive only: cross-library module resolution inside
the `Eschaton` package already provided bare `FiniteQM` to
`QubitReadout`, and the same mechanism provides `Aleph.Sciences.*`
to the shims (verified in a synthetic miniature replicating the
library structure, both toolchains, with a duplicate-owner positive
control failing as required). However only 16 of the 58 bare module
names were rooted by a library whose srcDir owns the file (5 more were
rooted in `SpineReferenceModules`/`SpineReplays` with `srcDir="."`,
expecting nonexistent `fm/lean/<Name>.lean`; 37 unrooted), so bare
imports beyond the 16 did not resolve through Lake. Two libraries root
only that gap: `SciencesQuantumShims` (38 roots) and
`SciencesRelativityShims` (4 roots). The 16 names that already had an
owning srcDir stay on `QuantumPhysics`, `MajoranaQuantum`,
`AlephCochainConsumerSources`, `AlephQubitMatrixSource`, and
`AlephReggeSource`. Lake selects the last library that owns a module
name, and each of those owners is registered after the stale
`srcDir="."` root, so an import still resolves to the shim file.
No existing target changed.

The remaining 108 Sciences files (39 bridge-external, 36 fenced, rest
transitive/unresolved) are untouched and remain Sciences-owned.
Outright deletion of the 58 shims, once bare-name consumers migrate to
`Aleph.Sciences.*` imports, is a separate decision for Jeremy.
