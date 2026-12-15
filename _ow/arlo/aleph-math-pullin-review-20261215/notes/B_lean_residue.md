# Task B — one verified bounded Lean migration residue

Date 2026-12-15. NO GitHub calls made (429 hard stop obeyed).
Fence: all evidence is the local stale estate
`local-2026-12-13-aggregate/discovery_cogops/agg1282/fm/lean` (2026-12-13), NOT pinned main
`d97c6593`. Compilation is an assembled closure of local sources, not the
exact tree. Paper contents ANA-668-ALEPH / ANA-666-ONE unfetched; thematic
relevance only (obstruction/difference), no paper claim asserted.

## Deliverable

- `staged/fm/lean/Aleph/Discovery/DiagonalFlip.lean` (229 lines, sha256
  `59ba7ab5ebe1cdcfd241f7f8f6661e2df0f487cbb0b4860f91bc79c38cf9bea4`),
  proposed repo path `fm/lean/Aleph/Discovery/DiagonalFlip.lean`,
  namespace `Aleph.Discovery.DiagonalFlip`, `AuthorityEffect: None`.
- `staged/fm/lean/Aleph/Discovery/checks/diagonal_flip_control.py`
  (exact-integer Python control).

Source migrated: `Math/WitnessedDifference/DiagonalFlip.lean` (140 lines,
12 theorems, no imports, sha256
`2f99081bfdb1105120c9c9da517b8e7180c789711c7aa54036c83233296250d3`).

## Survey + owner recovery (statement level)

Local Math = 67 files, Aleph = 651 files. Small candidates checked first;
most already pulled into Aleph or duplicated by an Aleph owner:

| Candidate | Verdict | Evidence |
|---|---|---|
| `InformationTheory/ReportFiberDescent` | already in | `Aleph/0.2.3.0.0.ObserverBridge.lean:3 import ReportFiberDescent`, uses `unique_decoder_iff`; occupied-image uniqueness also in `1.1.0.0.183.WdpBatch4` |
| `InformationTheory/StageRefinement` | already in | `Aleph/0.2.4.0.19.StageRefinementCompat.lean:1 import InformationTheory.StageRefinement` |
| `InformationTheory/ObserverPairs` | already in | `Aleph/0.2.4.0.8.ObserverPairsCompat.lean:1 import InformationTheory.ObserverPairs`; body is wrappers over Aleph `Observation`/`ZeroEquivalence` |
| `WitnessedDifference/IdentificationObstruction` | already in + duplicated | `Aleph/1.1.0.0.124.ObstructionReadings.lean:1 import WitnessedDifference.IdentificationObstruction`; `image_loop_iff`/`identification_obstructed_iff` restated in `Aleph/0.4.5.0.25.H3V7N5QFBasic` |
| `WitnessedDifference/ComponentReports` (0 Aleph refs) | rejected, overlap | DP-1 decoder/fibre-constant/collision statements overlap `Aleph.Obstruction.Factors`, `FiberDescent`, `WdpBatch4`; 17.5 KB, not bounded |
| `WitnessedDifference/DiagonalFlip` (0 Aleph refs) | **selected residue** | see below |

Nearest Aleph owners for DiagonalFlip, compared domain/codomain/hypotheses:
- `Aleph.LiftSchedules.cantor_no_surjection`
  (`0.1.5.5.0.LiftSchedules`): `∀ {P : Type u} (f : P → P → Bool),
  ∃ g, ∀ p, f p ≠ g`. Bool values only; no general `V`, no flip hypothesis,
  no `Fin c`, no sharpness fixtures.
- `self_hosting_diagonal_obstruction`
  (`1.1.0.0.34.GaussianIntQuantumReadout`): `eval : Nat → Nat → Bool` only.
- `0.4.4.0.8.Breaking`: fixed-point-free involution on a carrier, codomain
  two-cycles; no square-family/diagonal-row statement. Different statement.
- `glm_diagonal` (`LiftSchedules`): length argument over `List (Fin s)`,
  different mechanism/hypotheses.

Residue kept (no owner covers): general `V : Sort v` + fixed-point-free flip;
`Fin c`, `2 ≤ c`, explicit `flipFin`; sharpness fixtures `Unit`/`Fin 1`/
identity flip. Source theorems `self_hosting_shape` and
`diagonal_non_exhaustion_instance` deliberately omitted (duplicate the two
owners above). Owner it should join: `Aleph.LiftSchedules` Cantor owner, as
its general form; filed under `Discovery` until that merge is reviewed.
Bridge: `cantor_bool_witness` derives the owner's exact statement shape from
the general lemma (relationship: instance; verification_status: derivation +
`owner_statement_typechecks` type-ascription control against the owner).

Degenerate search before bridge claim: empty index (`empty_index_not_onto`,
non-surjectivity for an independent reason, no flip needed), singleton index
and singleton value (`Fin 1`, `Unit` onto fixtures; Python singleton Bool
cases), identity flip (diagonal equals a row). No counterexample to the
bridge; Bool case is a genuine instance, empty `P` included (witness exists,
row condition vacuous).

## Module contents (census: 2 defs + 16 theorems, 18 `#print axioms`)

Defs: `diagFlip`, `flipFin`.
Theorems: `diagFlip_apply` (independent expected behaviour),
`diagFlip_ne_row`, `exists_row_missed` (general witness form, new — source
had it only for Nat/Fin), `no_onto_family`, `empty_index_not_onto` (new
degenerate control), `not_fixed_point_free`, `cantor_bool_witness` (bridge),
`owner_statement_typechecks` (control), `flipFin_values`
(positive-detection), `flipFin_ne`, `fin_family_not_onto`,
`fin_seq_missed_row` (source `seq_uncountable` renamed; no cardinality
claim), `finite_table_control` (positive-detection, obstruction present:
table `F i j = (i+2j) % 3` on `Fin 2 → Fin 2 → Fin 3`, flipped diagonal
`(1,1)`, rows `(0,2)`, `(1,0)`), `unit_family_onto`, `fin_one_family_onto`,
`identity_flip_row_eq_diagonal`.
Import: only `Aleph.«0.1.5.5.0.LiftSchedules»` (for the bridge). No Mathlib,
no sorry/admit/axiom/native_decide/Float (grep scan clean apart from the
header sentence naming them).

holds_on Terms: `S0_lean_core_host`; flip + fixed-point-freeness are
hypotheses. Does not establish: cardinality theory, computability/halting,
physics, any ANA-668/ANA-666 claim, or rewiring of existing owners.

## Verification receipts

Assembled closure (local sources copied to `/tmp/alephB/<tc>/`, compiled
sequentially with `LEAN_PATH=<root>`, `lean --root=<root> -o …`):
`0.0.0.0.0.Mark → 0.0.0.0.1.Relation → 0.0.0.0.2.Reports →
0.0.0.0.3.Obstruction → 0.1.5.0.0.ReportCapacity → 0.1.5.5.0.LiftSchedules
→ Discovery/DiagonalFlip`. All 7 modules exit 0 on BOTH:
- `leanprover/lean4:v4.33.0` (pinned; Lean 4.33.0, commit `d8b18978…`)
- `leanprover/lean4:v4.35.0` (Lean 4.35.0, commit `eb6cafb7…`; only
  deprecation warnings in upstream `ReportCapacity`/`LiftSchedules`,
  none in the new module)

Axiom audit, identical on both toolchains, reconciled 18/18 declarations:
- axiom-free (9): `diagFlip`, `diagFlip_apply`, `diagFlip_ne_row`,
  `exists_row_missed`, `no_onto_family`, `empty_index_not_onto`,
  `not_fixed_point_free`, `cantor_bool_witness`,
  `identity_flip_row_eq_diagonal`
- `[propext]` (1): `owner_statement_typechecks` (inherited from owner proof)
- `[Quot.sound]` (1): `unit_family_onto`
- `[propext, Quot.sound]` (7): `flipFin`, `flipFin_values`, `flipFin_ne`,
  `fin_family_not_onto`, `fin_seq_missed_row`, `finite_table_control`,
  `fin_one_family_onto`
- No `sorryAx`, no `Classical.choice` in the new module.

Controls that can fail:
- Python exact control: exhaustive over all families for
  (n,c) ∈ {(1,2),(2,2),(2,3),(3,2),(3,3)} — 2/16/81/512/19683 families,
  flipped diagonal misses every row in all; identity-flip counterexample
  found (positive detection); Fin 1/Unit onto; empty/singleton cases.
  ALL PASS, exit 0. It caught a real error during development: my first
  Lean table expectation `(1,0)` was wrong, correct diagonal `(1,1)`.
- Mutation: replacing `flipFin` body by identity in a copy makes Lean
  compilation fail (exit 1; `flipFin_values` decide error first), v4.33.0.

## Fences / open

- Local estate stale vs pinned main `d97c6593`; re-run owner search +
  compile on the exact tree before merging. In particular confirm
  `LiftSchedules.cantor_no_surjection` statement unchanged there
  (`owner_statement_typechecks` will fail loudly if it drifted).
- Not added to `Aleph.lean` imports (staged only); that wiring + possible
  relocation next to `LiftSchedules` is the reviewer's call.
- Source Math module left in place; retiring it after migration is a
  separate change (other Math modules may import it — not checked here
  beyond Aleph, where refs = 0).
