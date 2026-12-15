# OWE-08 — Endogenous Sheet-Flip Holonomy Forcing and Ten-Stick Carrier Selection Beyond Minimal n = 3 (N19–N20)

- **AuthorityEffect:** None. Research packet only.
- **Status:** **NOT DERIVED.** Bounded advance below; residual named in §6.
- **holds_on:** `ten_stick_carrier_and_period_four_necessity_terms`
  (node `defines_terms` = `holds_on` = that key; incoming motivates_bridge
  inputs DER-03, DER-16040, DER-25, DER-56, all DERIVED; outgoing
  motivates_bridge OWE-10, supplies_terms DER-22).
- **Statement (node, verbatim):** "Open after DER-16040. The sheet and
  trivial lifts have identical visible traces for every initial state and
  horizon, so no trace predicate classifies hidden two-step irreflexivity.
  Three overlapping three-slot probes and a separate anchor fit in six
  slots. Independent Boolean writes to the nine probe positions and anchor
  are equivalent to slot injectivity and require at least ten slots.
  Endogenous terms forcing the hidden distinction and independent
  allocation remain open."

## 1. Owner recovery (no duplicate declarations)

Recovered sequentially via `/opt/hatch/bin/github get_file_contents`
(shard paths `dag/v2/nodes/<sha256(id)[:2]>/<id>.json`):
DER-16040, DER-03, DER-25, DER-56 node JSON; artifact docs
`visible_trace_and_component_gluing.md`, `der_16040_trace_and_gluing.md`,
`3_regime_fields.md`, and the follow-up `owe_08_probe_and_lift_selection.md`
(linked from the visible-trace doc). The fetched owner copies are not included
in this committed packet.

**Fence / gap:** GitHub returned **HTTP 429** on
`fm/lean/AnomalonCosmos/WitnessedDifference/TraceAndGluing.lean`; fetching
stopped there (hard stop). Not fetched: that Lean file,
`ProbeAndLiftSelection.lean`, `owe_08_original_terms.md`, node artifacts
`research_map.md`, `3_regime_deletions.py`, and the Rust check
`profile_preorder_and_generator_models.rs`. Atlas packet via
`omega_engine_applications/omega_codex_apps/codex_search/atlas` was not usable: no repo checkout in this
workspace, so no atlas tooling to run (3000-token budget unspent, gap
recorded). Owner theorem names/statements below are from node JSON and
fetched docs — **supplied**, not re-read from Lean source.

| Atom | Canonical owner (already proved upstream) |
|---|---|
| Trace indistinguishability, no trace classifier | DER-16040 `no_trace_classifier` (`TraceAndGluing.lean`); DER-56 `base_projection_indistinguishable_across_all_16_lifts` |
| 6-slot overlapping probes + anchor | DER-16040 `overlapping_allocation`; DER-56 `disjoint_probe_and_anchor_uniquely_forces_ten_vs_overlapping_sub10` |
| Independent writes ⇔ injectivity; ≥10 floor | DER-16040 `independent_iff_disjoint`, `independent_ten_slot_floor` |
| Period-4 ⇔ sheet-flip holonomy; n=3 stick threshold | DER-25 `period_four_iff_sheet_flip_holonomy`, `n3_minimal_single_stick_reflection_witness`, etc. |
| 16-lift classification; irreflexivity bit conditions; anchor normalization selects sheet | DER-56 `two_step_irreflexivity_uniquely_forces_sheet_flip`, `base_intertwining_lift_characterization_and_uniqueness` |
| Irreflexive witness needs ≥2 indices / symmetry floor | DER-03 `indexed_admission_requires_index_ne`, `subsingleton_image_no_irrefl_witness` |
| C4 handoff ⇔ sheet lift; joint endpoint specimen ⇒ 10 slots; named reflection ⇒ distinct starts | Follow-up `owe_08_probe_and_lift_selection.md` / `ProbeAndLiftSelection.lean` (14 theorems, supplied) |

Consequence: every sentence of the node statement except the last is
already DERIVED upstream. The only open content is the last sentence.
This stage therefore does **not** re-claim those atoms; `Owe08.lean`
reconstructs the concrete countermodels standalone (namespaced `Owe08`,
explicitly labelled reconstruction, needed because the repo modules could
not be imported under the 429 fence) and proves the new necessity
characterization in §3.

## 2. Atomized claims and evidence classes

Evidence classes: **K** = kernel-checked Lean here (4.35.0, core only);
**F** = finite exhaustive Python here; **S** = supplied owner statement
(not re-verified here); **R** = reconstruction of an S atom, kernel-checked
here but not a new owner.

1. **Trace equality / no classifier.** `trace_sheet_eq_triv` (all states,
   all horizons, induction), `no_trace_classifier` (any predicate of the
   trace function classifying `Irrefl2` on intertwining lifts is False).
   Class **R/K**; owner DER-16040/DER-56 (**S**). Python: all 16
   intertwining lifts agree on visible trace, horizons 0–16 (**F**,
   finite control only).
2. **6-slot overlap.** `slot6 = [0,1,2,1,2,3,2,3,4,5]`, `local_slot6`
   (each probe injective, distinct starts, anchor separate),
   `slot6_bounded`, `not_injective_slot6`. Class **R/K**; owner
   DER-16040 (**S**). Python: exactly 64/1024 labellings writable on
   slot6 vs 1024/1024 on slot10 (**F**).
3. **Independent writes ⇔ injectivity.** `independent_iff_injective`,
   no-conflict form (every labelling compatible), proved constructively
   without choice. Board-existence form is DER-16040's (**S**); the
   no-conflict form is what is proved here — do not conflate. Class **R/K**.
4. **≥10 floor.** `ten_slot_floor`: injective `Fin 10 → Fin n` ⇒ `10 ≤ n`,
   via a constructive Nat-list pigeonhole (`nodup_nat_bound`) avoiding
   `Classical.choice` in core's `List.Nodup.length_le_of_subset`.
   Class **R/K**; owner DER-16040 (**S**).
5. **Period form.** `sheet_period_four` (period 4, 2-step moves every
   state), `triv_period_two`. Class **R/K** (concrete); general
   characterization DER-25 (**S**). Python: exactly 2 of 16 lifts are
   2-step irreflexive, exactly those 2 have period 4 (**F**).
6. **C4 sufficiency (lift axis).** `sheet_follows_cover`,
   `triv_not_follows_cover`, `follows_cover_irrefl2`: any lift following
   the C4 handoff `(x,y) ↦ (y,¬x)` in setting coordinates
   `(sheet, visible XOR sheet)` is 2-step irreflexive. Class **R/K**;
   owner follow-up `followsCover` (**S**). Python: exactly 1 of 16 lifts
   follows C4, and it is sheet (**F**).
7. **Joint specimen (slot axis).** Python only here: over 120 consecutive-
   window layouts (starts a<b<c, board ≤12), the 20 layouts admitting the
   joint endpoint specimen `(1,0,0)` in every window all have 9 distinct
   window slots, hence ≥10 with anchor (**F**, bounded control).
   General statement owner: follow-up (**S**), not re-proved in Lean here.
8. **Corner-square necessity (NEW).** §3. Class **K**.
9. **Weakest forcing Term (NEW).** §3. Class **K**.
10. **Axis insufficiency + joint sufficiency of concrete Terms (NEW
    packaging).** `lift_only_cannot_force`, `slot_only_cannot_force`,
    `trace_local_factor_cannot_force`, `c4_and_independent_force`,
    `axis_terms_individually_insufficient`. Class **K**.

## 3. The bounded advance: exact extra Terms, necessity and sufficiency

Define `Original f slot := Intertwines f ∧ Local slot` (visible
counterpart law + local probe data: per-probe injectivity, distinct
starts, separate anchor) and
`Forces E := ∀ f slot, Original f slot → E f slot → Irrefl2 f ∧ Injective slot`.

- **Four corners satisfy Original** (`original_corners`):
  (sheet, slot10), (sheet, slot6), (triv, slot10), (triv, slot6).
  Conclusions split by axis: `Irrefl2` holds only in the sheet row,
  injectivity only in the slot10 column.
- **Necessity** (`forcing_must_separate_both_axes`): any forcing `E`
  must fail at all three bad corners. So `E` must separate sheet from
  triv **and** slot10 from slot6. Corollaries: no lift-only Term, no
  slot-only Term, and no Term factoring through (visible trace,
  local-probe summary) can force both conclusions — each is refuted at a
  named corner, assuming only non-vacuity at the good corner.
  Python control: of the 16 predicates on the corner square, exactly 1
  is forcing and non-vacuous — the singleton {(sheet, slot10)} (**F**).
- **Weakest forcing Term** (`weakest_forcing`): `E₀ = Irrefl2 ∧ Injective`
  is forcing, and every forcing `E` implies `E₀` on Original inputs.
  Hence there is **no weaker abstract predicate** to discover: the
  endogenous content is entirely the *provenance* of a non-circular rule
  supplying the two separations. Any proposed endogenous derivation that
  does not, in effect, exclude (triv, slot10) and (sheet, slot6) cannot
  close OWE-08, whatever its form.
- **Sufficiency of the two concrete axis Terms**
  (`c4_and_independent_force`): C4 handoff (lift axis) ∧ independent
  writes (slot axis) jointly force both conclusions, with no appeal to
  trace or overlap. Each alone is insufficient
  (`axis_terms_individually_insufficient`): C4 holds at (sheet, slot6)
  where injectivity fails; independent writes hold at (triv, slot10)
  where irreflexivity fails. Joint specimen / named reflection are
  alternative slot-axis Terms (follow-up, **S**/**F** here).

Two necessary separations, stated as obligations on upstream provenance:
**(T1)** a rule, derived from the reconstruction's own terms, that
excludes the trivial lift — C4 shared-setting handoff is a sufficient
form; its upstream source is the open part. **(T2)** a rule, likewise
derived, that excludes overlapping allocation — independent writes,
joint endpoint specimen on one board, or single named-reflection map are
sufficient forms; their upstream source is the open part. The controls show that neither concrete axis condition implies the other
on the Original domain. Both separations must be warranted, but one joint
rule could provide both; the proof does not require two independently
derived Terms or establish their provenance. C4 and independent writes
are sufficient examples, not uniquely necessary formulations.

## 4. Boundary check

- Concrete counterexample to "trace + local probes force sheet":
  (triv, slot10) — Original holds, trace identical to sheet at every
  horizon, `Irrefl2` false (2-step returns `(false,false)`).
- Concrete counterexample to "trace + local probes force injectivity":
  (sheet, slot6) — shared cell `slot6 1 = slot6 3 = 1`; labelling true
  only at address 3 is unwritable; 960/1024 labellings unwritable.
- Boundary of the floor: n=9 admits no injection (Lean, all maps);
  n=10 identity attains it. Boundary of C4: exactly 1/16 lifts follow it;
  relaxing to "keeps exactly one setting" admits 16/16 (follow-up, **S**)
  and forces nothing. Boundary of joint specimen: per-probe specimen
  separately is satisfiable on slot6; jointly it is not (slot 1 conflict).
- Failed implications recorded: Original ⇏ Irrefl2; Original ⇏ Injective;
  C4 ⇏ Injective; Independent ⇏ Irrefl2. A trace/local-summary
  predicate accepting the good corner cannot force the conjunction
  (Lean theorem); the individual failures follow by comparing the
  same summaries at the two separate bad corners.

## 5. Receipts (verbatim)

Lean 4.35.0 (`~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean
Owe08.lean`), core only, no Mathlib/sorry/admit/axiom/native_decide/Float.
`lean_receipt.txt`:

```
'Owe08.no_trace_classifier' depends on axioms: [Quot.sound]
'Owe08.independent_iff_injective' depends on axioms: [propext]
'Owe08.ten_slot_floor' depends on axioms: [propext, Quot.sound]
'Owe08.follows_cover_irrefl2' depends on axioms: [propext]
'Owe08.forcing_must_separate_both_axes' depends on axioms: [propext, Quot.sound]
'Owe08.lift_only_cannot_force' depends on axioms: [propext, Quot.sound]
'Owe08.slot_only_cannot_force' depends on axioms: [propext, Quot.sound]
'Owe08.trace_local_factor_cannot_force' depends on axioms: [propext, Quot.sound]
'Owe08.weakest_forcing' depends on axioms: [propext, Quot.sound]
'Owe08.c4_and_independent_force' depends on axioms: [propext, Quot.sound]
'Owe08.axis_terms_individually_insufficient' depends on axioms: [propext, Quot.sound]
```

Python (`python3 check_owe08.py`), exact ints/bools, `python_receipt.txt`:

```
lifts=16 trace_agree_horizons_0..16=all irrefl2=2 period4=2
c4_following_lifts=1
writable_labellings slot6=64/1024 slot10=1024/1024
corner_predicates=16 forcing_and_nonvacuous=[1]
consecutive_window_layouts_checked=120 joint_specimen_ok=20 (all have 9 distinct window slots; +anchor => >=10)
ALL CHECKS PASS
```

Note: upstream DERIVED status was under Lean 4.33.0 (`S0_lean_core_host`);
this stage used 4.35.0 per task. No claim that this file typechecks under
the repo's pinned toolchain or imports — it is standalone.

## 6. Not established / residual (precise)

OWE-08 is **not DERIVED** by this stage. What remains open is exactly
T1+T2 provenance: an endogenous derivation, from the reconstruction terms
upstream of N19–N20 (follow-up: countermodels exist for N05 and
N17–N20; questions are whether an upstream handoff carries the C4 shared
setting, and whether the probes can read the same endpoint specimen
together on an agreed linear layout), of rules excluding (triv, ·) and
(·, slot6). §3 proves this residual cannot be shrunk abstractly: any
closing Term must separate both axes, the weakest abstract forcing
predicate is the conclusion pair itself, and trace/local data cannot supply both separations while accepting the
good corner. Not established here: joint-specimen
forcing in Lean (Python bounded control + supplied follow-up only);
board-existence form of independent writes (DER-16040 supplied);
anything about `owe_08_original_terms.md`, `research_map.md`, the Rust
check, or atlas packet (429 / no-checkout fence, §1); DER-22's use of
these terms and OWE-10 downstream.
