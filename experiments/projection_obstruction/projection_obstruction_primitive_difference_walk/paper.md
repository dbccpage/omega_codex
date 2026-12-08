# Primitive-difference walk: a derivation start

- **Level ID:** `PDW`
- **Status:** `BEGUN / OPEN`
- **Depends On:** [`ANA-000-PREGEN/paper.md`](../../../atlas/papers/000_anomalon_cosmos/ANA-000-PREGEN/paper.md), [`ANA-001-SN/paper.md`](../../../atlas/papers/000_anomalon_cosmos/ANA-001-SN/paper.md), this walk, and the target document [`projection_obstruction.md`](../../../atlas/papers/003_projection_obstruction/010_projection_obstruction/projection_obstruction.md) (not edited)
- **Holds On (Terms):** the terms named on each open claim below
- **AuthorityEffect:** None.

## Scope

This file is a start of a derivation program. It cites the initial ideas in ANA-000 and ANA-001, then the primitive-difference walk in this folder, and it aims at the existing projection-obstruction document `atlas/papers/003_projection_obstruction/010_projection_obstruction/projection_obstruction.md`. The target ledger names that document `PO-000`, version `v6.9.26`. Row ids in the portion of the ledger read here are short codes such as `A1`; this file does not reuse them. Status of this file: begun, open. It does not say that reality has been derived, and it does not say that an obstruction has been settled.

## Source

- Start: `atlas/papers/000_anomalon_cosmos/ANA-000-PREGEN/paper.md`, lines 1–48, read here. Companion ledger and change log in that folder were read for column shape only.
- Next cited start: `atlas/papers/000_anomalon_cosmos/ANA-001-SN/paper.md`, lines 1–104, and `atlas/papers/000_anomalon_cosmos/ANA-001-SN/docs/ANA-001_Sn.md`, lines 1–120. The definition named in that suite stays in those sources. It is not restated here, and this file does not assign ANA-001.
- Walk root: `experiments/projection_obstruction/projection_obstruction_primitive_difference_walk/`. Files opened for this skeleton: `WALK_INDEX.md`, `A000_proj_math_ideas.md` (lines 1–66), `A003_root_lean_builds.md` (lines 1–41), `a003_admitted_modules.txt` (27 names), `B001_raw_distinction.md`, `B002_indexed_presentation_observer.md`, `C011_boundary_squared_zero.md` (lines 1–21), `D014_split_projection_obstruction_claims.md`, `D015_d1_on_gauge_quotient.md` (lines 1–28), `E003_projection_fiber_primitive_difference.md`, `E008_projection_escape_residual.md` (lines 1–48), `E017_escape_with_exact_descent.md`, `E018_descent_failure_without_escape.md`, `E020_hidden_state_semigroup_defect.md`, and `E021_projection_nonconflation.md`. `J008_paper_branch_rewrite.md` and `J011_minimal_publication.md` are not stages.
- Reading notes dated 2026-12-07, used for the rest of A–J and not treated as checks: `seat1_ab.md` (phase A), `seat2_cd.md` (C001–D016), `seat3_ef.md` (E001–F014), `seat4_ghj.md` (G, H, and J). Spans below that this skeleton did not open in the walk file itself are spans those notes report.
- Target: `atlas/papers/003_projection_obstruction/010_projection_obstruction/projection_obstruction.md`, lines 1–200. Ledger identity: `projection_obstruction_claim_ledger.md` lines 1–7 and the matrix header at lines 100–110; `projection_obstruction_claim_ledger.yaml` lines 1–9 (`paper_id: PO-000`, first row id `A1`).

## Assumptions

- A result in this file has force only on the terms cited for that claim. Terms are the shared rows between the parties. The list may stay open.
- ANA-000 paper.md line 3 records status `MILESTONE 1 ACTIVE`, with the difference-kernel, three-point, and `U0`/`U1` bands still pending. Line 14 still calls that paper Pre-Genesis. This file does not treat the pending bands as done.
- ANA-001 paper.md lines 5–6 say its interface boundary is supplied rather than derived from emptiness, and that `OWE-05` stays open. This file does not carry a formula across that boundary.
- Walk names are working names. `WALK_INDEX.md` lines 1–14 say the index is not a finished account that the list is complete, and that candidate Lean is not estate close. AuthorityEffect on the index is None.
- File-local labels in the walk (`OPEN`, `LANDED_CONDITIONAL`, `SUPERSEDED`, and the rest) are labels. They are not checks performed for this file.
- The 010 document is the aim. No file under `atlas/papers/003_projection_obstruction/010_projection_obstruction/` was edited. Its theorems are not copied here and are not adopted as results of this folder.

## Intended result

Five open claims, PDW-000 through PDW-004, in one reading order: the ANA-000 start, the ANA-001 start with the definition left in source, distinction and presentation, the three-way obstruction split with the H¹ step left off, and the projection fiber with escape, fiber-descent failure, and semigroup defect kept separate. The order is also the stage list in `code/derivation_spine.py` and the list `intendedOrder` in `lean4/WalkDerivation.lean`. That Lean file records order only. No claim below is checked by it.

## Checks

Scoped path check, run from the repo root on 2026-12-07. Bytecode writes were disabled, and the pytest cache plugin was turned off, so this run would not write `__pycache__`.

```powershell
$env:PYTHONDONTWRITEBYTECODE='1'
py -3.12 -m pytest -p no:cacheprovider -q experiments\projection_obstruction\projection_obstruction_primitive_difference_walk\code\tests\test_derivation_spine.py
```

Exit code 0. The summary line was `4 passed in 3.69s`. A pytest-asyncio deprecation warning was printed and did not fail the run. The tests check that the stage list is non-empty, that stage ids are unique, that every source path exists from the repo root computed from the test file, that the order starts at the ANA-000 paper path and ends at the 010 `projection_obstruction.md` path, and that G023, D015, D016, J008, and J011 are not stages.

Not run: `lake build`, any republication gate, `a003_audit.py`, and `_build_walk_index.py`. `lean4/WalkDerivation.lean` was not built. The copied `lean4/lean-toolchain` is the byte copy of `atlas/papers/003_projection_obstruction/010_projection_obstruction/lean4/lean-toolchain` (`leanprover/lean4:v4.35.0` plus a trailing newline). Copying it is not a Lean check.

## Unresolved questions

- Every PDW claim stays open. No Lean symbol in this folder checks one.
- The definition in the ANA-001 suite stays in `docs/ANA-001_Sn.md`. Phase A of the walk, on the phase-A note lines 295–296, does not contain that definition.
- `A003_root_lean_builds.md` now says a four-list of 27, matching `a003_admitted_modules.txt` (27 names), the letter body at line 39, and `WALK_INDEX.md`. The master list uses that letter's `LANDED_CONDITIONAL` label. The A001 replay commit is the only commit pin in the master-list header. The inventory blob is named as a different identifier. This paper did not rerun the audit, and the label is not a Lake run.
- The G023 row is removed from `WALK_INDEX.md`, `_master_list.md`, and `_build_walk_index.py`. No G023 letter was added.
- `C011_boundary_squared_zero.md` line 3 is `OPEN`, and lines 20–21 say no homology or cohomology is licensed before boundary squared zero. `D015` and `D016` are not stages. `D014` keeps its three predicates apart. That split is not an H¹ identification.
- Escape (`E017`), fiber-descent failure (`E018`), and semigroup defect (`E020`) stay separate predicates, as `E021` lines 16–17 name them separately. This paper does not collapse them into one predicate.
- `J008` and `J011` are not stages. The rewrite stays declined. The J011 note stays a support-folder file and is not the estate paper. The aim remains the 010 document.
- Reading notes did not run Lean. Recorded labels such as `LANDED_CONDITIONAL` stay labels.

---

## Derivation path

### PDW-000

- **Claim:** The program starts from the initial ideas in ANA-000 paper.md lines 14–22. The opening question is what the parties supply, from the two-byte frame, before a checkable witness of one occurrence with two comparable ends. The same passage separates formal distinction, structural obstruction, operational specification, and performed witnessing. The difference kernel `(X, D, Z)`, the three-point band, and the `U0`/`U1` cut stay queued in that source. Those rows are cited. They are not re-checked in this folder.
- **Status:** open
- **Holds on:** ANA-000 paper.md lines 5–6: frame recognition for the two-byte mark, scope equality, a supplied carrier `X`, and a total readout `report : X → Bool` with `UniqueFibers report`. The same lines name the difference kernel and the `U0`/`U1` slices as still queued.
- **Lean symbol:** none in this folder
- **Obstruction or countermodel:** ANA-000 paper.md lines 37 and 45–46: the external semantic license named `OWE-05` stays open, because the named receive and license steps do not construct `(X, report, UniqueFibers report)` from the raw bytes alone. Lines 41–48 name Lean and Rust pointers for the frame check. This folder did not rebuild those pointers. No countermodel for this start is recorded in the walk notes read here.

### PDW-001

- **Claim:** The next cited start is ANA-001 paper.md line 16, which houses that suite and keeps three counts separate: distinct values, glyph types, and glyph occurrences (lines 18–20). `docs/ANA-001_Sn.md` lines 1–9 and 11–13 name the same suite. The definition stays in those sources and is not restated here. This file does not assign ANA-001.
- **Status:** open
- **Holds on:** ANA-001 paper.md lines 5–6: the interface boundary is supplied rather than derived from emptiness. The stated terms are the host, the declared value and expression representations, and the declared task, allowed reports, comparison class, and cost measure.
- **Lean symbol:** none in this folder
- **Obstruction or countermodel:** ANA-001 paper.md line 5 leaves `OWE-05` open. Line 37 records an empty starting expression that a total forgetting map does not lift. Line 84 leaves a transport from an arbitrary obstructed stage to a canonical repair open. `docs/ANA-001_Sn.md` lines 7–8 say the suite does not claim that the first carrier or the first distinction was generated from nothing. The phase-A note, lines 295–296, records that the phase-A files do not contain this definition. No walk countermodel in the notes restates it.

### PDW-002

- **Claim:** Distinction, on B001, is two marks in a carrier that remain distinguishable. Presentation, on B002, is a declared map identified with its source, target, and provenance. On A000, a target question descends along a report when the target is constant on the report fibers, and that existence is separate from the cost of computing a decoder.
- **Status:** open
- **Holds on:** B001 lines 18–20 (only the carrier and an inequality witness); B002 lines 18–20 (no observer from nowhere, and no assumption that the map is injective); A000 lines 13–14 (record set, report, target answer, dynamics or transition, repair or comparison class, coefficient or norm structure, and cost measure).
- **Lean symbol:** none in this folder
- **Obstruction or countermodel:** B001 lines 45–46: the note does not derive the carrier and does not select a presentation. B001 lines 27–28 record a one-point carrier as the case where a named carrier need not be two marks. B002 lines 27–29: a constant observation erases the same raw witness. A000 lines 60–65: a binary stopping observation puts distinct operational answers on one fiber. B001 and B002 are labeled `OPEN` at line 3 of each note. `WALK_INDEX.md` lines 82–83 place both steps on the forced walk as working names, not as library theorems.

### PDW-003

- **Claim:** D014 keeps three obstruction predicates apart: observable descent failure, a nonzero cohomology class, and the absence of a natural or optimal section. Sharing the word does not make them equivalent. C011 is open, so boundary squared zero is unpaid, and the H¹ step in D015 and D016 is not in force. Those two notes are not stages.
- **Status:** open
- **Holds on:** D014 lines 16–17 and 20–22 (the three predicates, and a signature that shows carrier, observer, gauge, objective, and selector). C011 lines 3 and 20–21 (the step is open, and homology or cohomology is not licensed before boundary squared zero).
- **Lean symbol:** none in this folder
- **Obstruction or countermodel:** D014 lines 29–31: a constant observable, an exact complex, and an alternate selector each erase one predicate and leave the others. D014 line 51: the shared word does not make the predicates equivalent. D015 lines 14–15 and 28: the descended differential is stated because `d1d0=0`, and it fails to be well-defined on the quotient when that composite is not zero. The index role word on D014 is not a discharge of this claim.

### PDW-004

- **Claim:** For a supplied map `p`, E003 asks for a fiber primitive difference whose residual is the pair and whose zero is agreement of `p`, so the relation is equality in the fiber. No section is in those terms. Escape, fiber-descent failure, and semigroup defect stay separate predicates on this claim. This claim aims at the 010 document. It does not settle the obstruction, and it does not insert a walk theorem into that document.
- **Status:** open
- **Holds on:** E003 lines 15–20 (the function `p` and equality on the codomain; no section yet). E008 lines 18–20 (zero is observational and need not be equality; both endpoints and the presentation stay in the statement). E021 lines 16–17 (escape, literal invariance failure, observational residual, projected motion, fiber-descent failure, and composition defect remain separately named).
- **Lean symbol:** none in this folder
- **Obstruction or countermodel:** E003 line 46: the presentation map is supplied, not derived from raw difference. E008 line 47: nonzero escape is not yet failure of dynamics to descend through `p`. E017 lines 15 and 45: nonzero escape can sit with exact descent, and the note separates those two predicates. E018 lines 15 and 27: a map can fix every selected point and still fail to preserve fibers, so no descended map exists for that pair. E020 lines 15–16 and 24: projected powers can fail to compose because hidden state was discarded. E021 lines 16–17 keep those predicates under separate names. The 010 opening, lines 17–22, states a bound on a two-site trace-norm defect for factorized dynamics in the case where a local check cannot detect lost correlations. Lines 116–118 state that the trace norm on that space is a declared structure, and that a set-theoretic distinction of two marks does not by itself supply that norm. Those sentences are not results of this folder.

---

## Source map

| Claim | Walk and start paths (spans read, or spans a 2026-12-07 note reports) | 010 target |
| --- | --- | --- |
| PDW-000 | `atlas/papers/000_anomalon_cosmos/ANA-000-PREGEN/paper.md` lines 3, 5–6, 14–22, 37, 41–48 | Aimed at `atlas/papers/003_projection_obstruction/010_projection_obstruction/projection_obstruction.md`. Not a row in that ledger. |
| PDW-001 | `atlas/papers/000_anomalon_cosmos/ANA-001-SN/paper.md` lines 5–6, 16–20, 37, 84; `docs/ANA-001_Sn.md` lines 1–9 and 11–13 (definition not restated) | Same target path. Definition and assignment stay in the ANA-001 sources. |
| PDW-002 | `A000_proj_math_ideas.md` lines 5–14 and 60–65; `B001_raw_distinction.md` lines 3, 13–29, 45–46; `B002_indexed_presentation_observer.md` lines 3, 15–29, 47; `WALK_INDEX.md` lines 77–83 | Same target path. The 010 text at lines 116–118 separates a set-theoretic distinction from the norm that document uses. |
| PDW-003 | `D014_split_projection_obstruction_claims.md` lines 16–17, 20–22, 29–31, 51; `C011_boundary_squared_zero.md` lines 3, 20–21; `D015_d1_on_gauge_quotient.md` lines 14–15, 28 | Same target path. D015 and D016 are not stages. Not a copy of a 010 theorem. |
| PDW-004 | `E003_projection_fiber_primitive_difference.md` lines 11–28 and 45–46; `E008_projection_escape_residual.md` lines 13–20 and 47; `E017_escape_with_exact_descent.md` lines 15 and 45; `E018_descent_failure_without_escape.md` lines 15 and 27; `E020_hidden_state_semigroup_defect.md` lines 15–16 and 24; `E021_projection_nonconflation.md` lines 16–17 | `projection_obstruction.md` lines 17–22 and 116–118. Ledger identity `PO-000` at `projection_obstruction_claim_ledger.md` lines 1–7 and yaml lines 1–9. Row ids such as `A1` stay that document's ids. |

Paths in the walk column that are not prefixed are under `experiments/projection_obstruction/projection_obstruction_primitive_difference_walk/`.

## Boundary of this file

- AuthorityEffect: None.
- `lean4/WalkDerivation.lean` is an inductive of stage names and a list. It has no `sorry` and no statement that an obstruction holds.
- `code/derivation_spine.py` returns the same reading order: ANA-000 paper, ANA-001 paper, this walk root, the walk notes cited above, and the 010 `projection_obstruction.md` last. The list has no G023, D015, D016, J008, or J011 stage.
- No 010 file was edited. ANA-000 and ANA-001 were not edited.
