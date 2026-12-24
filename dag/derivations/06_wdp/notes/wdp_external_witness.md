# The external witness: a road tried and shown unnecessary for the floor

Module: `fm/lean/Math/WitnessedDifference/ExternalWitness.lean`, DAG node DER-337. The admission it
tests, and the open question it raises, are recorded as OWE-117.
Receipt: `dag/derivations/integration/evidence/lean_receipts/wdp_external_witness_verification.json` (32 theorems; 26 use no axiom, 3 use
`propext` only, 3 use `Quot.sound` only; no `Classical.choice`). The only import is DER-102
(`WitnessedDifference.PointedInitiality`).

Place on the spine: off the main line, in the band "Roads tried and not needed". The node
records that a third place, which one outside programme makes mandatory for any direction,
is not needed for the floor, and what it costs where it is admitted.

Rust: the receipt check (`check_primitive_difference --module WitnessedDifference.ExternalWitness
--verify-receipt`) and the statement-mutation suite below. The node has no Rust mirror of
its own (no `rust_modules` entry).

## Three uses of "witness", kept apart

* **The source's witness** certifies closure. It enters after distinction (Vol I section
  2.2, the predicate `Inv`). It is not formalised here.
* **The licensor** of this module is the source's "external witness component" of a
  licence: the `c` of `L c x y`.
* **The Codex's witness** is the provisional name for whatever might come before the
  ability to distinguish. No statement of this node is about it. Importing the source's
  witness predicate would change that question, so it is not imported. The question itself
  is kept in `dag/derivations/integration/mark_i_mark_ii_witness/README.md` ("Witness before
  identification: the open question").

## Source and pinned definitions

Omnisyndetics, Volume I, *Formal Logical Foundations* v2.1 (T. G. Anderson, 2 March 2026,
CC BY-SA 4.0; omnisyndetics.org, OSF archive), section 0.3 (signature, mode table, models)
and section 1.9 (axioms), with the Glossary v1.0 symbol ledger. Both were read from text
extractions of the PDFs. The public [Volume I landing page](https://omnisyndetics.org/volume1)
and [Glossary landing page](https://omnisyndetics.org/glossary-download) locate the source
series; source-version fidelity remains the open item below. The licence `L c x y` ("c licenses x → y") obeys:

* `LC`, `CD`: a licence implies a condition, which implies a distinction;
* `C1`, `C2`: distinction is irreflexive and symmetric;
* `L∥`: no licensor licenses both orientations;
* `SelD`: `L c x y → D c x ∧ D c y`.

The Lean structure `Lic` takes symmetry, licence-implies-distinction, SelD and `L∥` as
fields. C1 is kept apart so that its role can be stated.

The source gives two versions of two abbreviations. They are pinned, not combined:

| Abbreviation | Vol I section 1.9 | Glossary ledger | Used here |
|---|---|---|---|
| `NoRev(x, y)` | `¬∃c L c y x` | `∀c1 c2 (L c1 x y ∧ L c2 y x → c1 = c2)` | Vol I. Under `L∥` both give the same directed site (`unc_glossary_iff`). |
| `Nons(x, y)` | opposition | opposition or no licence | Neither. They differ on a pair with no licence (`nons_definitions_differ`). |

## What the node says

1. **Licence existence is separate from SelD.** SelD constrains a licence that is asserted.
   The symmetric two-point relation `S2` with the empty licence is an irreflexive licensed
   relation on `Bool` (`selD_without_licence`). SelD alone supplies no third place.
2. **Every assumption behind the three-place result.** Over bare relations
   (`three_distinct_of`): from an asserted licence, SelD, C1 and `L∥`, the licensor and
   both ends are pairwise distinct. C1 separates the licensor from each end. `L∥` separates
   the ends, and licence-implies-distinction with C1 can stand in for it (`ends_ne_of_ld`).
   Symmetry is not used. Each assumption is needed, by a fixture on `Bool`:

   | Dropped | Fixture | Result |
   |---|---|---|
   | asserted licence | `selD_without_licence` | two places, all laws hold |
   | SelD | `needs_selD` | a licence on two places, licensor equal to an end |
   | C1 | `selD_needs_irrefl` | a licence on two places, licensor equal to an end |
   | `L∥` and licence-implies-distinction | `needs_par_or_ld` | a licence whose two ends are one place |

3. **Symmetry is separate from the external-witness requirement.** The source's distinction
   is symmetric, so its two-point comparison in the Codex is `S2`, not the directed `D2`.
   `S2` is admitted on two places. What is excluded there is a licence, the directed part
   (`no_licence_on_bool`, `unc_empty_on_bool`). `D2` is not a licensed relation at all: it
   is not symmetric and it asserts no licensor. The directed comparison is
   `orientation_without_third`: `D2` is irreflexive and one way on two places, while no
   irreflexive licensed relation on `Bool` has a directed site.
4. **Exclusion is not loss of initiality.** An irreflexive licensed relation with an
   asserted licence has no injection of its carrier into `Bool` (`two_points_excluded`).
   That excludes two-point carriers from the stronger class. It does not touch DER-102:
   `d2` is still initial among pointed witnessed relations (`exclusion_not_loss`; compare
   `D2_initial_pointed` in `fm/lean/TorsorAndOperations.lean`, from the legacy
   `PrimDiff.lean`).
5. **Inside the licensed classes only.** These are different classes from DER-102's and say
   nothing about `d2` there.
   * Pointed at the two ends of a licence, no irreflexive object is initial among
     irreflexive ones (`no_initial_two_pointed`). Two maps into the doubled object differ
     at the licensor. The triad is weakly initial (`triad2_weakly_initial`).
   * Pointed at the licensor too, the triad has exactly one map into every irreflexive
     object (`triad_initial`). Each of its distinction edges is forced by its one licence
     (`triad_D_forced`). Every irreflexive initial object has a carrier in bijection with
     three places (`initial_carrier_tri`).
6. **The triad's directed site is `D2` on its ends.** It is the single one-way edge `a → b`
   (`triad_unc_iff`, `triad_site_iso_d2`). As a DER-102 pointed relation it is not initial,
   because the licensor is unrelated there (`triad_site_not_initial`).
7. **The two non-implications use different fixtures.** The first conjunct of
   `cotrans_without_licence` establishes cotransitivity of `≠` on `Bool`. Combining that
   fact with the bare licence relation in `needs_selD` gives cotransitivity with an
   asserted licence, symmetry, irreflexivity and the no-both-orientations law, while
   SelD fails. `cotrans_without_licence` alone does not establish that non-implication:
   its second conjunct already quantifies over `Lic`, which assumes SelD. In the other
   direction, `licence_without_cotrans` supplies a four-place irreflexive licensed
   relation with an asserted licence and SelD, but without cotransitivity. These
   fixtures support the independence claim for the stated bare-relation comparison.

## What this carries

SelD is an admission, not a consequence of anything on the main line. Given an asserted
licence, SelD, C1 and `L∥`, it costs one more place than the two-point floor, and one more
pointing where a unique map out is wanted. No minimum across a common class of objects is
claimed. The branch is kept as evidence that the road was tried and is not needed for the
floor.

## Readings, not results

* DER-86 reduces possible witnessing to irreflexivity through the identity readout. That
  is the self-certification SelD forbids. So the place where a demanded witness would
  enter looks like the observer or readout step, not the floor.
* An off-diagonal witness need not be a third simultaneous place. Retention could supply
  it: what certifies now is what was kept. That fits the two-point floor. Nothing here
  states it.

## Statement mutations

`code/rust/checks/checks_g09/tests/test_external_witness_mutations.rs` holds 19 one-place
edits of the module. Each makes a definition or a theorem statement false, and each must fail
to compile against the module's own proofs. The compiling tests run with
`OMEGA_TEST_LEAN_MUTATIONS=1` after `lake build`; the run of 2026-11-13 is recorded in
`../../integration/verification/evidence/gated_execution_receipts/test_external_witness_mutations.json`.

| Mutant | What it claims |
|---|---|
| M01: SelD halved to `D c x ∧ True` | the licensor may coincide with the target end |
| M02: `three_distinct_of` without C1 | three places without irreflexivity |
| M03: `three_distinct_of` without `L∥` | distinct ends from SelD and C1 alone |
| M04: `three_distinct_of` without SelD | three places without SelD |
| M05: `two_points_excluded` without the licence | exclusion with no licence asserted |
| M06: `∀ c x y, s2Lic.L c x y` | `S2` asserts licences |
| M07: `¬ Irrefl s2Lic` | `S2` is not irreflexive |
| M08: `NonsVol s2Lic false true` | the two versions of `Nons` agree |
| M09: `UncGlossary ↔ Opp` | the Glossary's directed site is opposition |
| M10: SelD holds in `needs_selD` | the two-place licence fixture satisfies SelD |
| M11: `L∥` holds in `needs_par_or_ld` | the one-place-ends fixture satisfies `L∥` |
| M12: `¬ Initial d2` | exclusion costs `d2` its initiality |
| M13: `Irrefl boolFull` | the reflexive two-place licence model is irreflexive |
| M14: `triad_unc_iff` with both orientations | the directed site is symmetric |
| M15: `D2 true false` | the Codex edge is two-way |
| M16: a fourth constructor in `Tri` | the initial carrier has four places |
| M17: `Initial triadSite` | the triad's site is initial in DER-102 |
| M18: `Initial2 P` | two points suffice in the licensed class |
| M19: `Cotrans quadLic.D` | the licensed fixture is cotransitive |

The mutation run establishes failure against the existing proof terms. A compilation
failure alone is not a semantic counterexample: some mutations remove hypotheses still
referenced by the proof. The explicit Bool and Quad fixtures above carry the corresponding
mathematical scope claims.

## Open (OWE-117)

1. **The question before SelD.** Does the inability to articulate witness without contrast
   show that witness depends on contrast, or only that articulation does? The source
   (sections 1.5 to 1.8) argues that when equality and inequality are not distinguished
   the situation is unresolved, with both alternatives still available in potential, and
   concludes that contrast is irreducible. That treats "neither answer has been settled".
   It does not treat "what would make these answers, this question, or settlement
   available has not been admitted", and it does not show that the second must contain the
   first. On the Codex side it is equally open what gives witness any content before it
   can identify, distinguish, register a difference or support an attribution. This is
   recorded as owed, not as a result. The Codex-side question has its own record in
   `dag/derivations/integration/mark_i_mark_ii_witness/README.md`; this item adds the source's
   side of it and does not replace that record.
2. Whether any later step of the Codex (observer, readout, retention) forces an external
   witness. The two readings above are readings.
3. The closure layer of the source (`Inv`, `Ret`, `Pres` with a unique external unit, the
   truth tokens) is not formalised.
4. Fidelity to the source, read from PDF text extractions. Besides the two pinned
   abbreviations, its Model A (section 0.3, one point, empty distinction) fails its axiom
   C0, `∀x ∃y D(x, y)`, of sections 1.9 and 2.2.
5. A comparison of the two floors' bills inside one common class of objects, stated as a
   minimum with a task, a comparison class and a cost measure.
