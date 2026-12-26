The declared grammar gives a non-collapsing interpretation preorder; arbitrary functions collapse it.
In that grammar, both bills tested for `oneOcc` are nontrivial and fail the proposed atom condition.
Full support survives bijective re-housing; injective enlargement can add an unused place.
A local bill with an explicit Boolean readout agrees with DER-102 initiality.
C1 uses C2's shared `Unpointed`, pinned at `589516215f268ba600eee672fb5055997e0f5063`.

| Criterion for `oneOcc` | Checked statement | Lean name in `UnnamedStructure.C1` | Axioms | Status |
|---|---|---|---|---|
| 1. Nontrivial | `oneOcc` models `localBill`. Both `localBill` and the existing `beginningBill` have models, but no model is produced from `loop` by `Build`. | `oneOcc_nontrivial` | propext, Quot.sound | FORCED in Build |
| 2. Atom | Neither bill is an atom among **all predicates on PtdRel**, using Build. The nontrivial counterbill has equal designated points and another place. | `oneOcc_not_atom` | propext, Quot.sound | FORCED failure in the stated comparison class |
| 3. No container | The associated quiver has an occurrence and occupied places, full support, and preservation of relational facts, irreflexivity and support under **bijective** re-housing. An injective enlargement into Option loses full support. | `oneOcc_no_container`, `injection_adds_unoccupied` | none | FORCED for the precise `NoContainer` definition |
| 4. Local | `localBill P ↔ Initial P` for every PtdRel. The bill explicitly supplies a Boolean readout that reconstructs each point and the exact relation. The existing irreflexivity bill fails this characterization: `s2` is a countermodel. | `local_iff_initial`, `oneOcc_local`, `beginningBill_not_local` | propext, Quot.sound for the first two; none for the third | PRICED by the stated readout bill; FORCED failure for the weaker bill |
| 5. No order | Reversal invariance of the underlying relation fails. This test forgets the pointing; it does not define temporal order or classify every syntax of presentation. | `oneOcc_not_noOrder` | none | FORCED failure of `NoOrder` |
| 6. Reflective | The supplied host presentation `d2` on Bool models `localBill`. This does not identify an absolute first distinction of the host. | `oneOcc_reflective_bool` | propext, Quot.sound | PRICED by the chosen host presentation |

| Other statement or definition | Lean name | Axioms | Status |
|---|---|---|---|
| A bill is a predicate on a specified type of structures. The classes here are pointed quivers, DER-102 PtdRel, and C2 Unpointed. | `Bill`, `PointedQuiver`, `QuiverBill`, `PointedBill`, `UnpointedBill` | not applicable: definitions | ADMITTED |
| Grammar: keep, forget to loop, reverse, thin, symmetrize, product of two results from the same input, full pointed re-housing, and composition. | `Build`, `Housing` | not applicable: definitions | ADMITTED |
| `B ⪯ C` means each C-model has a finite Build derivation to a B-model. The existential is per model, in Prop. No uniform program is extracted. | `Interprets` | not applicable: definition | ADMITTED |
| Triviality means admitting loop. Nontriviality also requires satisfiability and excludes every Build result from loop. Atom is the proposed least-nontrivial condition plus the reverse-interpretation condition for every nontrivial bill below it, in a supplied bill class. | `trivialBill`, `Trivial`, `Nontrivial`, `Atom` | not applicable: definitions | ADMITTED |
| Any two satisfiable bills mutually interpret if arbitrary functions on structures are allowed. The witnesses are constant functions. | `arbitrary_collapse` | none | FORCED |
| Interpretation is reflexive and transitive. No antisymmetry theorem on predicates is asserted. | `interpretation_preorder` | none | FORCED |
| Every Build production preserves equality of designated points and preserves the at-most-one property of the carrier. | `build_invariants` | none | FORCED |
| The trivial bill is interpreted from the local bill; the reverse interpretation fails. Thus this grammar does not collapse. | `grammar_does_not_collapse` | propext, Quot.sound | FORCED |
| The atom counterbill is invariant under full pointed relational re-housing. Its obstruction is not a choice of carrier name. | `spareBill_rehousing` | none | FORCED |
| Every shared C2 Unpointed is inhabited by its one-orbit field. Its partner relation is irreflexive and symmetric. The Boolean model is inhabited. | `u0_scope` | none | FORCED from C2's supplied fields |

The task for the atom comparison is model construction. Its comparison class is all
PtdRel bills under the eight Build productions. No numerical cost is defined, so
there is no least-cost conclusion. The counterbill `spareBill` contains `spare`,
a Bool carrier whose asserted relation and both designated points sit at false.
True is the additional place. A Build derivation cannot separate those designated
points (`build_invariants`). Neither tested target bill admits their equality
(`oneOcc_not_atom`). Restricting the bill class could change that answer.

`NoContainer` is a checked interpretation of three requirements, not a removal of
Lean's types. Its empty-carrier clauses refute functions from the supplied sorts
to Empty. Its re-housing clauses quantify over bijections. The image-relative
relational result for injections is already in DER-333. Including every point of
a larger target in the support requirement gives the explicit countermodel above.

## What is owed

- **OPEN — a weaker local bill.** Without the Boolean readout, the exact missing
  implication is
  `∀ P : PtdRel, (P.a ≠ P.b ∧ (∀ x, x = P.a ∨ x = P.b) ∧
  (∀ x y, P.r x y ↔ x = P.a ∧ y = P.b)) → Initial P`.
  C1 proves the equivalence for the stronger `localBill`; it does not silently
  eliminate a propositional case split into a Type-valued map.
- **OPEN — another grammar or bill class.** For a supplied alternative grammar G
  and bill class K, the least-nontrivial obligation is
  `∀ C, K C → Nontrivial_G C → Interprets_G localBill C`.
  No such statement is proved for DER-401's Code grammar, all mathematical
  constructions, or all choices of K. In C1's stated grammar and the all-bills
  class, the corresponding statement is refuted.
- **OPEN — comparison with the directionless class.** C1 supplies `Bill Unpointed`,
  reuses C2's type, and checks its relation laws. A common construction grammar
  spanning PtdRel and Unpointed, and an atom result for that grammar, remain to be
  defined and checked. C2's comparison of equivariant maps is not substituted
  for this obligation.
- **OPEN — a host-independent reflection test.** Given a specified predicate
  `First : PtdRel → Prop`, the missing statement is
  `∀ H, First H → Reflective localBill H`.
  No such First predicate is selected here. The theorem uses the explicit Bool
  presentation only.
- **ADMITTED — host and definitions.** Lean Type, equality, Prop, Bool, functions
  and the stated construction grammar remain supplied. Theorems here are formal
  distinctions. None states that an occurrence happened or was recorded.

## Already present on main and in Genesis

Main baseline: `0fe1da579f0bb67baf650fe6ee79447f995c61bc`.

- DER-102 already gives `d2_initial`, `initial_carrier_bool`,
  `initial_a_ne_b`, `initial_edge_iff`, and the symmetric countermodel.
  C1 uses those proofs in the local-bill equivalence.
- DER-333 already gives `oneOcc_initial`, `oneOcc_bill`, support,
  `rehouse_rel`, `rehouse_irrefl`, and `rehouse_supported_iff`.
  C1 bundles their consequences into the criterion and tests its boundary.
- DER-331 already gives `hRel`, `half_symm`,
  `half_self_irrefl_iff`, and the deck presentation. These relation facts
  are reused for C2's Unpointed; no local replacement of that type remains.
- DER-401 proves `ne_reflected` for maps,
  `two_not_from_forward_property` for properties kept by pointed morphisms,
  and `interp_atMostOne`/`no_floor_on_code` for its declared type formers.
  These are the source of the review's three comparison classes. They are not
  an `Atom` theorem. C1's grammar is separately declared; no equivalence with
  Code is asserted.
- The archived Genesis `PrimDiff.D2_initial_pointed`,
  `PrimitiveCats.d2_initial`, and `Breaking.emptyBreak`/
  `fourBreak_not_singleOrbit` already separate oriented initiality,
  inhabitance, and orbit coverage. The original files remain unchanged.
- C2 at `589516215f268ba600eee672fb5055997e0f5063` supplies
  `Unnamed.Unpointed`, `Ends.oneOrbit` and `Unnamed.boolModel`.
  C1 imports that module. C6 must include C2 when combining the branches.

The required reading and the registry search are recorded in [SOURCES.md](sources.md).
No external novelty claim is made.

## Verification and handoff

Lean 4.33.0 checked the pinned C2 dependency and the two C1 files individually.
The 15 research theorems and 15 falsity certificates passed without warnings.
All 15 false-statement attempts were rejected. Each certificate's own mutant
drops its negation and is the same false statement, so all 30 named C1 theorems
have a mapped mutant. See [MUTANTS.md](mutants.md), [checks.txt](checks.txt),
[Yardstick.axioms.txt](Yardstick.axioms.txt), [Mutants.axioms.txt](Mutants.axioms.txt)
and [verification.json](verification.json).

The existing main-module import cache was reused after comparing its owning
checkout's eight source files byte-for-byte with this baseline. Those main
modules were not rebuilt in this task. The C2 source was freshly checked from
the pinned commit. The receipt hashes the two C1 Lean files and the C2 source.

From the repository root, with the main-module import cache already available:

```powershell
git fetch origin codex/unnamed-c2
./research/unnamed_structure/C1/Check.ps1
```

For this isolated worktree the run used
`-ImportCache C:\Users\a343o\source\repos\omega_codex\.lake\build\lib\lean`.
The runner takes the shared lock atomically and releases only its own lock.
It does not build the full repository, run Rust tests, or modify sibling files.
The C2 source and generated oleans are confined to ignored build directories.
Commit and push C1 only. Do not open a PR; C6 owns the combined PR.
