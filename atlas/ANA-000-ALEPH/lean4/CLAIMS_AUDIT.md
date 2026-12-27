# AlephCore Claims Audit — 2026-12-26

**Fence.** This is a header/statement-level audit of the
`atlas/ANA-000-ALEPH/lean4/AlephCore` corpus — the four renamed modules in
full, plus the header claims of the dotted modules — checked against the
canonical owners in `fm/lean/Aleph` and `fm/lean/AlephIR` and against what
actually compiled. It is **not** a proof audit: proof bodies were not
re-derived, only compiled by the pinned toolchain (Lean v4.35.0) at base
`9cd5fc18fdb8cd8fac95825ef97a41dd5368170a`. Every verdict names its evidence.
Axiom sets quoted below are the `#print axioms` output of the repo's own
`AlephCore.lean` audit, run at the final tree of the accompanying rename
pass (see `RENAME_LEDGER.md`).

Verdict classes: SUPPORTED / OVERCLAIM / WEAK / REFUTED-BY-CANONICAL /
DUPLICATE-OF-CANONICAL / NO-COUNTERPART.

## Items

### CA-01 — `000` header: "Machine-Checked Deduplication & Separation Proofs"
- **Claim.** The module performs machine-checked deduplication across `One`,
  `Aleph`, `AuthorizationIncompleteness`, `ZeroEquivalence`,
  `AlephIR.KernelCongruence`, `ReportDecoder`.
- **Evidence.** The Category A theorems are `Iff.rfl`/`rfl` bridges between
  *separately defined* owners with identical bodies: `AlephCore.Kernel.O`
  is a `def` in `AlephCore/1.0.Core.lean` (line 178) and
  `Aleph.Obstruction.O` is an `abbrev` in
  `fm/lean/Aleph/0.0.0.0.3.Obstruction.lean` (line 48). Both definitions
  remain in place after this pass; nothing was deduplicated — the bridges
  *record* the definitional equality.
- **Canonical comparison.** `Aleph.Obstruction.kernelO_iff_obstructionO`
  (same file, line 283) is the canonical side's own bridge, for
  `Aleph.MinusOne.KernelO` — a different pair.
- **Verdict: OVERCLAIM.** Action: header retitled in
  `0.2.FoundationalEquivalences` to "Definitional-Equivalence Bridges &
  Separation Proofs", with the non-deduplication stated in the header.

### CA-02 — `000`: `directedEdge_not_O`, `irrefl_not_symm_witness`
- **Claim.** A witnessed irreflexive relation on `Bool` is not realizable as
  any `AlephCore.Kernel.O` relation.
- **Evidence / comparison.** Canonical
  `Aleph.Obstruction.directed_not_obstruction_relation`
  (`fm/lean/Aleph/0.0.0.0.3.Obstruction.lean`, line 224) proves the same
  separation for `Aleph.Relation.directed` against `Aleph.Obstruction.O`,
  in existential form (`¬ ∃ R Q report need, …`). The `000` statement uses
  its own `directedEdge` definition and `AlephCore.Kernel.O`, in
  fixed-`pi`/`need` form. Same separation content, different proposition.
- **Verdict: WEAK** (near-duplicate of canonical; not statement-identical,
  so not deleted as a duplicate). Action: kept in `0.2`; the canonical
  counterpart is named in `RENAME_LEDGER.md`.

### CA-03 — `000`: `empty_source_fiber_constant_not_factors`
- **Claim.** On the empty source, realized-fiber descent holds vacuously
  while total `Factors` fails.
- **Evidence / comparison.** Canonical counterparts:
  `Aleph.Obstruction.empty_source_no_factors` (line 255) and
  `Aleph.Obstruction.demand_descends_to_realized_fibers` (line 119), both
  over `Aleph.EmptyCarrier.Presentation`. The `000` version is a single
  conjunction over the `Empty` carrier with its own `emptyReport`/
  `emptyAnswer` — a statement that does not occur in canonical form.
- **Verdict: WEAK** (near-duplicate variant). Action: kept in `0.2`.

### CA-04 — `030` header: "constructive finite obstruction search `findObstructionFin` on `Fin n`"
- **Claim.** Part 1 provides `findObstructionFin` over `Fin n` with
  soundness and completeness.
- **Evidence.** No declaration named `findObstructionFin` exists anywhere
  in the repository (repo-wide search, this run; the only hit is the
  header itself). The actual declarations are `findObstructionList` /
  `findPairInList` over explicit `List X` arguments, with
  `findObstructionList_some_sound` and `findObstructionList_none_complete`.
  Neither mentions `Fin n`.
- **Canonical comparison.** `Aleph.«0.2.3.1.8.FiberDescentClassifier»`
  (`fm/lean/Aleph`) owns an executable obstruction search
  (`findObstruction`, `findPartner`, `findObstruction_some`,
  `findObstruction_none`) over `Aleph.Obstruction.O`.
- **Verdict: OVERCLAIM** (refuted by the file's own contents). Action:
  header corrected in `0.8.ExecutableObstructionSearch`; canonical
  counterpart named there and in the ledger.

### CA-05 — `030`: `alignment_binary_achievable` docstring "(zero `Classical.choice`)"
- **Claim.** The achievability theorem is proved with zero
  `Classical.choice`.
- **Evidence.** The repo's own axiom audit at the final tree prints:
  `AlephCore.AlignmentObstruction.alignment_binary_achievable` depends on
  axioms `[propext, Classical.choice, Quot.sound]`. The same set is printed
  for `decodeAlign_toFun_inj`, `encodeAlign_decodeAlign`,
  `decodeAlign_encodeAlign`, `alignment_obstruction_of_lt`,
  `alignment_binary_obstruction`, and `alignment_min_bits_exact`;
  `two_slot_symmetry_obstruction` is `[propext, Quot.sound]`, and only
  `alignment_min_bits_table` is axiom-free. (The choice/quotient axioms
  enter through the imported `1.0.Core`/`1.1.Aleph` owners, e.g.
  `AlephCore.Kernel.total_factorization` is proved by `classical` —
  `1.0.Core`'s own header states its compiled axiom set.)
- **Verdict: REFUTED-BY-CANONICAL** (by the compiled axiom set). Action:
  docstring corrected at the theorem in `0.10.AlignmentObstruction`;
  axiom fence added to that module's header.

### CA-06 — `030` header: "bijective alignments `Bijection n ≃ Fin (n!)`"
- **Claim.** The module formalizes an equivalence `Bijection n ≃ Fin (n!)`.
- **Evidence.** The module provides `decodeAlign` and `encodeAlign` with
  both round-trips proved (`encodeAlign_decodeAlign`,
  `decodeAlign_encodeAlign` via `Bijection.ext`). No `Equiv` (`≃`)
  structure is constructed.
- **Verdict: WEAK.** Action: header corrected in `0.10.AlignmentObstruction`
  to state the decode/encode pair and that no `Equiv` is packaged.

### CA-07 — `4.0.ConstructiveSynthesis` (dotted file): presented as a working consolidated module
- **Claim.** Header presents a compiled synthesis module connecting
  witnessed distinction, obstruction, repair, pointed initiality and
  finite cohomology.
- **Evidence.** At base, `lake build AlephCore.«4.0.ConstructiveSynthesis»`
  failed with 17 errors: line 1643 opened
  `_root_.MinusOneToTOE.One`, a namespace that exists nowhere in this
  repository; `Idx3` (13 uses) and `Factors` (2 uses) were unresolved as a
  consequence. The historical source, `lean4/Historical/MinusOneToToe.lean`,
  opens the corresponding *external* One library the same way
  (`_root_.Historical.MinusOneToTOE.One`) and is not a build target, so the
  dangling open was never caught there. The file is also a shortened,
  divergent copy of that historical file's second half (2,509 lines vs
  4,415) — the historical text is the fuller record and is unchanged.
- **Verdict: REFUTED-BY-CANONICAL** (the module did not compile at base;
  its §5 names are owned in-file by `MinusOne` and by the file's own
  `AlephCore` section). Action: minimal repair — the `open` now names
  exactly those two owners, with an in-file comment; the target then
  builds with 0 errors. No declarations were added, removed, or changed.

### CA-08 — `AlephCore.lean` audit prefixes `AlephCore.IrLedger.*`, `AlephCore.IrLedgerCounterexamples`, `AlephCore.PhysicsAscent`
- **Claim.** The axiom audit prints 62 theorems under those names.
- **Evidence.** At base those lines produced 62 "Unknown constant" errors.
  The canonical owners in `fm/lean/Aleph` declare the theorems under
  `One.IrLedger.Foundation/Exhaustion/Comparison/IR`
  (`Aleph/IrLedgerCore.lean`, from line 26), `One.IrLedgerCounterexamples`
  (`Aleph/IrLedgerCounterexamples.lean`, line 27) and `One.PhysicsAscent`
  (`Aleph/PhysicsAscent.lean`, line 10). The local files
  `3.3.IrLedgerCore` / `3.4.IrLedgerCounterexamples` / `9.0.PhysicsAscent`
  are import-only and never provided `AlephCore.*` names.
- **Verdict: REFUTED-BY-CANONICAL.** Action: 62 `#print axioms` lines
  corrected to the `One.*` owners (43 + 13 + 6), with a comment in
  `AlephCore.lean`; the audit now runs and prints real axiom sets.

### CA-09 — `010` header: "`AB36` 6-way repair minimality hierarchy"
- **Claim.** A 6-way hierarchy of repair minimality notions.
- **Evidence.** The module proves a 3-step implication chain
  (`tri_least` → `triInclusionMinimal`, `triCardMin` →
  `triInclusionMinimal`, `triInclusionMinimal` → `triLocallyIrreducible`),
  two separation witnesses (`pq_locally_irreducible_not_card_min`,
  `pqr_locally_irreducible_not_inclusion_minimal`) and `no_least_repair`.
  "6-way" counts none of these groupings exactly.
- **Verdict: WEAK.** Action: the `0.4.RepairMinimality` header names the
  actual results instead of the count.

### CA-10 — `020` A29 docstring: "the total carrier `Σ n, Op n` is infinite"
- **Claim.** `A29_one_color_binary_operad_infinite_arities` shows the
  total carrier is infinite.
- **Evidence.** The theorem states `∀ k, Nonempty (P.Op (k + 1))` —
  inhabitation at every arity. Infinitude follows only with the corollary
  `A29_no_finite_cover` (no finite list covers all operations), proved in
  the same module.
- **Verdict: WEAK.** Action: fenced here only; both statements are kept
  together in `0.7.OperadAndLocalBounds`.

### CA-11 — `1.2.AlephIR` banner: "ABSORBING ALL HUMAN LEAN INTO `Aleph` & `One`"
- **Claim.** Layer banner asserts corpus absorption.
- **Evidence.** The same header's Terms paragraph fences it: "a
  Lean-internal model of the IR facets, not the pre-Lean system itself and
  not a bottom", and points at `omega_engine/alephir/` for the corpus
  work. The banner overstates what the module is.
- **Verdict: WEAK** (banner vs its own fence). Action: fenced here only —
  the file is outside the rename scope and its fence is already in place.

### CA-12 — `3.3.IrLedgerCore`, `3.4.IrLedgerCounterexamples`, `9.0.PhysicsAscent` (import-only files)
- **Claim (implicit).** These are AlephCore modules.
- **Evidence.** Each is a single `import` line (26–37 bytes) pulling the
  canonical `fm/lean/Aleph` owner into the package; they are registered
  as shims in `lean4/check_shims.py`, which passes at the final tree
  ("PASS: 3 registered shims"). They declare nothing.
- **Verdict: SUPPORTED** as registered forwarding modules (pre-existing
  house convention, not part of the underscore-naming problem). Action:
  none; but see CA-08 — the audit's expectation that they provide
  `AlephCore.*` names was wrong.

### CA-13 — `000` header lists `ReportDecoder` among the systems it links
- **Claim.** The deduplication links span a `ReportDecoder` system.
- **Evidence.** No `ReportDecoder` module is imported; the only related
  content is `decoder_preserves_fibers`, a corollary of
  `AlephCore.Kernel.fiberConstant_of_factors` retiring a standalone proof
  from `experiments/006/lean4/ReportDecoderFiberLaw.lean`.
- **Verdict: WEAK.** Action: header reworded in `0.2` ("the report-decoder
  fiber law").

### CA-14 — `030` header: the combined file "imports `1.0.Core` and `1.1.Aleph` (reusing `Aleph.Capacity.fin_pigeonhole` and `Aleph.Finite.fact`)"
- **Claim.** The whole file needs both imports.
- **Evidence.** Only Part 4 uses `Aleph.Capacity`/`Aleph.Finite`; Part 1
  uses only `AlephCore.Kernel.O`; Parts 2–3 use neither. After the split,
  `0.8` imports only `1.0.Core` and `0.9` is `Init`-only — both verified
  by the passing build.
- **Verdict: SUPPORTED** for Part 4 only; the blanket claim was imprecise.
  Action: per-module headers in `0.8`/`0.9`/`0.10` state their real
  imports.

### CA-15 — `010`/`020` headers: "Zero `sorry`, zero `admit`, zero custom axioms, zero Mathlib"
- **Claim.** The `Init`-only modules are axiom-clean.
- **Evidence.** Both files import only `Init` and compile at the final
  tree. The audit's printed axiom sets for their theorems are: axiom-free
  for most; `[propext]` for the `RepairMinimality` `tri_*` chain,
  `raw_roundtrip`, `raw_read_pub_stuck`, `no_upper_safe_eq`,
  `residual_capacity_non_multiplicative`, `binary_breaks_unary_on_three`,
  `no_local_pr_box`; `[propext, Quot.sound]` for `cut_laws_independent`
  and the A29 pair. `propext`/`Quot.sound` are standard Lean axioms, not
  custom axioms; no `Classical.choice` occurs.
- **Verdict: SUPPORTED**, with the precision that "zero custom axioms"
  does not mean "zero axioms" for the theorems listed.

## Counts by verdict

| Verdict | Items | Count |
|---|---|---|
| OVERCLAIM | CA-01, CA-04 | 2 |
| REFUTED-BY-CANONICAL | CA-05, CA-07, CA-08 | 3 |
| WEAK | CA-02, CA-03, CA-06, CA-09, CA-10, CA-11, CA-13 | 7 |
| SUPPORTED | CA-12, CA-14, CA-15 | 3 |
| DUPLICATE-OF-CANONICAL | — (no statement-identical duplicate found; near-duplicates are CA-02/CA-03, the copy relationship is CA-07) | 0 |
| NO-COUNTERPART | — (no item's primary verdict; most kept declarations have no canonical counterpart, as recorded per group in `RENAME_LEDGER.md`) | 0 |

Total: 15 items.

## Not audited (named residuals)
- Proof bodies (this is a statement/header audit; compilation is the only
  proof-level check performed).
- Header claims of `Historical/MinusOneToToe.lean` (historical record,
  not a build target) and of the `levels/**` Lean files outside `lean4/`.
- Paper prose in `atlas/ANA-000-ALEPH/*.md` that cites the old module
  names (historical records; see `RENAME_LEDGER.md`).
