# 03 — Primitive Difference, Symmetry Breaking, Cuts, and Non-Transitivity (Transcripts 03–04 & Exercises 07–09)

<!-- markdownlint-configure-file { "MD013": false, "MD033": { "allowed_elements": ["details", "summary"] } } -->

**AuthorityEffect:** None.  
**Sources Integrated:** Condensed audio discussions `03` (`../docs/pre_genesis_sources_and_listed_history.md#54-track-03--irreflexivity-the-effectual-outside-and-choice-cost`, historical path, not in current tree) and `04` (`../docs/pre_genesis_sources_and_listed_history.md#55-track-04--containerless-difference-observation-and-boundary-address`, historical path, not in current tree); teaching exercises `07_swap_the_names.md`, `08_three_castles.md`, and `09_cross_off_a_box.md`; `../../../../../fm/lean/Aleph/0.0.2.3.0.PrimDiff.lean` (historical path, retired/not in current tree); `../../../../../fm/lean/Aleph/0.0.2.1.0.PrimitiveDifference.lean` (historical path, retired/not in current tree); [`../lean4/PreGenesisOwe05Bridge.lean`](../../../../fm/lean/Aleph/Core/0.1.PreGenesisBridge.lean).

---

## Primitive Difference Matrix: Bare Assertion vs. Irreflexivity

Once bare `<>` and bare `supply` produce zero internal separations ([Chapter 01](01_containerless_ground_and_grammar.md)), the `19L57G1` (`ream`) derivation investigates the weakest formal structure capable of witnessing two distinct endpoints inside the object language.

In Audio Transcripts 03 (`lines 122–126`) and 04 (`line 176`), nine candidate readings for "primitive difference" are described as tested across a 72-cell matrix of Lean 4 checks and countermodels. In `fm/lean/Aleph/0.0.2.3.0.PrimDiff.lean` (historical path, retired/not in current tree) the candidate glossary (lines 26–34) indexes six core strata (`A1`, `A1i`, `A2`, `A3`, `A4`, `A5`). That file also contains `selfdiff_consistent`, `symm_selfdiff_consistent`, `meta_diff_without_assertion`, `no_witness_on_subsingleton`, and the `D2`/`S2` classifications named below. Its header says it restates `fm/lean/AnomalonCosmos/Genesis/PrimDiff.lean`, and that `fm/lean/AnomalonCosmos/Genesis/19L57G1/PrimDiff.lean` stated the same signatures for the declarations the two sources share:

### 1.1 Bare Witnessed Pair (`W` / `A1`) and Collapse Collisions

Candidate `W` / `A1` asserts a binary relation pair ("`a` is related to `b`") with no protective law attached:

- **`selfdiff_consistent` (verified in `PrimDiff.lean` (`../../../../../fm/lean/Aleph/0.0.2.3.0.PrimDiff.lean`, historical path, not in current tree)):** On the one-point carrier `Unit`, the relation `fun _ _ => True` satisfies `r () ()`. A bare assertion of difference is consistent with metatheoretic identity: the single point can carry both labels `a` and `b` and stand in self-difference.
- **`symm_selfdiff_consistent` (verified in `PrimDiff.lean`):** Adding symmetry (`∀ x y, r x y → r y x`) does not prevent self-difference on `Unit`. Among `{no rule, symmetry, irreflexivity}`, only irreflexivity entails metatheoretic inequality (`irrefl_witness_ne`).
- **Transcript-reported label `unit_bare`:** The condensed record of track 04 (§5.5 (`../docs/pre_genesis_sources_and_listed_history.md#55-track-04--containerless-difference-observation-and-boundary-address`, historical path, not in current tree)) refers to this one-point bare-assertion countermodel by the name `unit_bare`. That label is **transcript-reported** rather than a verified Lean theorem name in `PrimDiff.lean` (where the checked theorem is `selfdiff_consistent`).
- **Logical-overwrite collapse collisions:** Transcript 04 illustrates how a pushforward map `c` tries to merge `a` and `b` onto a single output state. Rejecting the 3D "funnel" image as a spatial cheat, Transcript 04 frames a **collapse collision** as two conflicting assignments writing to the same target state: under bare `A1`, merging `a` and `b` succeeds without error, erasing the distinction.

### 1.2 Metatheoretic Inequality (`A3`) Without Internal Witness

Candidate `A3` places the distinction in the metatheory (`a ≠ b`, or non-factorization through `Unit`, checked by `factors_through_point_iff` in `PrimDiff.lean`):

- **`meta_diff_without_assertion` (verified in `PrimDiff.lean`):** On `Bool`, the empty relation `fun _ _ => False` satisfies `false ≠ true` while `¬ r false true`. A difference known to the external reader (`a ≠ b`) is not automatically present inside the object language's relation.
- **Transcript-reported label `bool_empty`:** The condensed record of track 04 (§5.5 (`../docs/pre_genesis_sources_and_listed_history.md#55-track-04--containerless-difference-observation-and-boundary-address`, historical path, not in current tree)) calls this countermodel `bool_empty`. That label is **transcript-reported** rather than a verified Lean theorem name in `PrimDiff.lean` (where the checked theorem is `meta_diff_without_assertion`).

### 1.3 Pointed Witnessed Irreflexive Relation (`PDA` / `A1i`)

To block collapse onto a single point, the system couples a witnessed pair with **irreflexivity** (`Irrefl r := ∀ x, ¬ r x x`):

- **`no_witness_on_subsingleton` (verified in `PrimDiff.lean`):** If `Irrefl r` holds and `α` is a `Subsingleton` (at most one point), then `∀ a b : α, ¬ r a b`. A pointed witnessed irreflexive relation (`PDA`) cannot live on a one-point carrier; it requires at least two distinct elements (`irrefl_witness_ne`).
- **Connection to [`PreGenesisOwe05Bridge.lean`](../../../../fm/lean/Aleph/Core/0.1.PreGenesisBridge.lean):** Given explicit caller `Terms` (`frame = markBytes`, `receiptScope = reportScope`, carrier `X`, total readout `report : X → Bool`, and `UniqueFibers report`), `inducedRel report` satisfies `Irrefl` (`inducedRel_irrefl`), giving a `beginningBill` model isomorphic in `PtdRel` to `oneOcc` and `d2` (`licensed_models_beginning_and_iso_oneOcc`). `dropping_unique_fibers_collapses_relation` is the constant-false report on `Bool`: it fails `UniqueFibers`, and `inducedRel` holds of no pair on that report. It does not say that every failure of `UniqueFibers` empties `inducedRel`. Raw `"<>"` bytes alone cannot inhabit `beginningBill` on `Unit` (`bytes_underdetermine_occurrence`). `OWE-05` stays `OPEN`. Closing it requires an explicitly licensed interpretation from the received inscription to the occurrence structure that preserves the required distinctions. A host-constructed `(X, report, UniqueFibers report)` does not discharge that obligation.

| Candidate / Structure | Rule Included | One-Point Carrier (`Unit`)? | Object-Language Witness? | Verified Lean Check (`PrimDiff.lean` / `PreGenesisOwe05Bridge.lean`) |
| --- | --- | --- | --- | --- |
| **`W` / `A1` (bare pair)** | Asserted `r a b`, no `Irrefl` | Consistent (`()`) | Yes (can loop on `()`) | `selfdiff_consistent`, `symm_selfdiff_consistent` (transcript label: `unit_bare`) |
| **`A3` (meta-inequality)** | External `a ≠ b`, empty `r` | No (`Bool` has 2 points) | No (`r = False`) | `meta_diff_without_assertion` (transcript label: `bool_empty`) |
| **`PDA` / `A1i` (pointed irreflexive)** | Asserted `r a b` + `Irrefl r` | Excluded | Yes (`a ≠ b` forced) | `no_witness_on_subsingleton`, `irrefl_witness_ne`, `beginningBill` |

---

## Orientation, Observer Symmetry Breaking, and Nested Boundaries

Once two distinct points (`false`, `true`) exist under `Irrefl`, `PrimDiff.lean` (`bool_irrefl_witness_classification`) classifies every decidable irreflexive relation on `Bool` witnessing `(false, true)` into two non-isomorphic realizations:

1. **Oriented `D2` (`D2 x y := x = false ∧ y = true`):** A one-way edge. `D2` is **rigid** (`oriented_rigid`: every endomap preserving and reflecting `D2` is the identity), carries a self-consistent separating classifier (`oriented_classifier_exists`), and is initial in `PtdRel` (`d2_initial`, `d2_unique_endo` in `PreGenesisOwe05Bridge.lean`).
2. **Symmetric `S2` (`S2 := Sym D2`, or `x ≠ y` in `PrimitiveDifference.lean`):** A two-way relation. `D2` and `S2` are not pointed-isomorphic (`D2_not_pointed_iso_S2`; `s2_no_hom_to_d2`).

### 2.1 Collapse Blindness and Observer Symmetry Breaking

- **Collapse blindness to orientation:** At the collapse-collision level (`D2_S2_collapse_equiv` and `orientation_data_invisible_to_collapse` in `PrimDiff.lean`), `D2`, `D2rev`, and `S2` behave identically—a mapping colliding endpoints breaks them in the same way, leaving orientation invisible to collapse alone (Transcript 04).
- **Observer anchoring breaks `S2` (`symmetric_no_equivariant_classifier`):** In `S2`, swapping `false` and `true` (`Bool.not`) is an automorphism (`swap_is_S2_automorphism`). In `PrimDiff.lean`, `symmetric_no_equivariant_classifier` checks that any classifier `f : Bool → Bool` invariant under the swap (`∀ x, f (Bool.not x) = f x`) must be constant (`f false = f true`). Anchoring an observer means selecting a perspective ("standing at one end to observe the other"), which breaks the `S2` swap symmetry into an oriented distinction (Transcript 04).
- **Conceptual quarantine (Transcript 04):** Transcript 04 notes that the derivation prompt kept the generator under a strict blind quarantine—forbidding imports of named physics or topology frameworks during derivation and placing post-hoc structural comparisons in separate bridge notes (Transcript 04 cites a `bridge_provenance.md` note; in this cosmos archive, crosswalk provenance lives in `../../ANA-003-GEN/docs/provenance_crosswalk.md` (historical path, retired/not in current tree)). Note that Transcript 04's informal remark suggesting that physics is "inevitable" is a spoken host commentary; the Lean modules check only finite relational theorems on declared `Terms`.

### 2.2 Nested Boundaries, Addresses, and Unformulable Exterior

When the object language is queried about a **boundary within a side** (Transcript 04):

- **Discarding vs. recording policy:** Under a discarding policy, a nested inner hole yields nothing to the object language. Treating an inner hole as a second boundary requires a two-capability **recording policy**.
- **"Within" as a side-crossing address:** Without spatial containers, "within" at depth two cannot mean "a smaller box inside a larger box." Instead, "within" is represented as an **address**: an ordered tally of logical sides crossed, outermost first (analogous to listing which doors were crossed rather than drawing a floor plan).
- **Unformulability of the outermost boundary's outside:** Formulating an exterior to the outermost boundary requires a surrounding container or boundary outside it; within the object language's supplied primitives, no exterior to the outermost boundary is formulated (Transcript 04; see also [Chapter 04](04_cost_metrics_scaling_and_metatheory.md#6-effectual-outside-dichotomy-and-scope-of-no-outside) for `PresentationRelativity.lean`'s scope boundary).

---

## Swap the names

Fold a slip of paper in half, open it, and pencil **A** on one half and **B** on the other. Touch two places in turn. Say “same side” or “across the fold.” Try all four pairs.

| Touch first | Touch second | Your answer |
| --- | --- | --- |
| A | A | |
| A | B | |
| B | A | |
| B | B | |

**Trade the names.** Cross out each A and write B. Change each B to A. Repeat the touches in the same *physical places*. Which of your four answers changes?

<details>
<summary>Compare the two tables</summary>

The answers in order are same, across, across, same. They stay that way when the names trade places. Either side can be the one you start from. If you use 0 for same and 1 for across, the four entries are 0, 1, 1, 0. This is the two-place comparison Unpointed calls a *cut*.

</details>

**Now make both labels A.** A partner in another room receives only the two letters you touched. Give them one touch-pair that crossed the fold and one that stayed on the same side. Can they tell which is which?

<details>
<summary>Read what reached your partner</summary>

Both messages read A, A. The crease is still on your paper. Your partner’s copy has lost the distinction. Exchanging two names preserved all four answers. Giving both sides one name erased the difference in the report.

</details>

The paper supplies two places you can point to. Unpointed writes `<>` for the distinction, with neither side first. The exercise gives no way to infer an order of events, who felt something, or whether any particular encounter occurred from that sign alone. If someone says only “I am,” which two experiences, if any, have they offered to compare?

- **Lean 4 & paper references:** `PrimitiveDifference.lean` (`../../../../../fm/lean/Aleph/0.0.2.1.0.PrimitiveDifference.lean`, historical path, not in current tree) (`S2`, `counterpart`, `swap_preserves_relation`, `no_invariant_unary_separator`, `binary_difference_swap_invariant`) · [`ANA-003-GEN/paper.md`](../../paper.md) · [`../paper.md`](../../paper.md)

---

## Can three castles share a label?

Draw three sandcastles, with widths **10 cm**, **11 cm** and **12 cm**. Agree that two widths count as a match whenever they are at most 1 cm apart, including exactly 1 cm. Circle the pairs that match.

| Pair | Distance | Match? |
| --- | --- | --- |
| 10 and 11 | 1 cm | |
| 11 and 12 | 1 cm | |
| 10 and 12 | 2 cm | |

**Send one sticker per castle.** Your partner will call two castles a match exactly when their stickers are the same. Choose stickers that reproduce your three answers. Which pair gives you trouble?

<details>
<summary>Try placing the middle sticker first</summary>

Call the middle sticker blue. The 10 cm castle must be blue to match the middle one. So must the 12 cm castle. Now the end stickers agree, although the two widths differ by 2 cm. A third colour would still leave the same two matches forcing all three stickers to agree.

</details>

Each castle matches itself. Reversing the order of any pair preserves its verdict. What breaks is **transitivity**: the two matches through the middle fail to carry across to the ends. A rule can answer every pair and still resist a single grouping whose labels reproduce those answers.

**Change the terms.** Keep the widths. This time match only equal widths. What can you write on each sticker so that your partner gets every pair right, even if you add a second 11 cm castle?

<details>
<summary>Try the revised rule</summary>

Write the measured width on the sticker. The two 11 cm castles receive the same label and match. All the unequal widths receive different labels. Here the labels reproduce the comparison. There are three groups among these widths, so a single two-valued label still cannot distinguish all the groups.

</details>

- **Related references:** [`ANA-003-GEN/paper.md`](../../paper.md) · `ANA-000-PREGEN/paper_claim_ledger.md` (historical path, retired/not in current tree) (`ANA000-G3` queued band)

---

## Which box can you cross off?

You and a friend are looking for a passport. Your friend opens a box, checks inside, and sends **EMPTY** or **NONEMPTY**. For the first round they can see every compartment. Cover the last column, then write the message you expect in each row.

| Box | What is inside | Message |
| --- | --- | --- |
| A | Nothing | EMPTY |
| B | Keys | NONEMPTY |
| C | Passport | NONEMPTY |
| D | Keys and passport | NONEMPTY |

You receive NONEMPTY with the box letter rubbed off. Can you cross off the box? Would EMPTY let you cross it off?

<details>
<summary>Use the keys as a test</summary>

B and C give the same positive report and different answers about the passport. EMPTY does let you cross off the box on these inspection terms. If there were a passport anywhere in it, the search would have found something.

</details>

**Add a pocket under the lining.** Put the passport in it and leave the visible compartment empty. Your friend searches just as carefully in the visible compartment. What can you cross off now?

<details>
<summary>Read the new EMPTY</summary>

The visible compartment can be crossed off. The pocket is still in play. You have built the precise case the earlier inference ruled out: a passport present together with the report EMPTY. Recording which spaces were searched lets the recipient tell which claim the report supports.

</details>

**Try a blank attendance sheet.** Compare three envelopes. The first never arrives. The second contains the right sheet with Alice’s cell blank. The third also contains a checked entry record showing that everyone who came was marked. Which envelope lets you say “Alice was absent”?

<details>
<summary>Open the envelopes</summary>

Only the third. The first supplies no reading. The second establishes a blank in a particular cell. Alice could have attended and gone unmarked. In the third, an attendee would have left a mark. A printed instruction asking everyone to sign would still leave open whether it happened.

</details>

- **Related references:** [`ANA-003-GEN/paper.md`](../../paper.md) · `../grammar/README.md` (`../../ANA-051-PFP-SYMGAME/rewriting/ANA-000-PREGEN_README.md`, historical path, not in current tree) (separating absent input, empty word, `<>`, and `{}`)

---

## Claim-Hygiene Summary

1. **What this chapter supports:** The `PrimDiff.lean` separation between bare assertion (`selfdiff_consistent`, `symm_selfdiff_consistent`), metatheoretic inequality (`meta_diff_without_assertion`), and pointed irreflexivity (`no_witness_on_subsingleton`); the `D2`/`S2` symmetry-breaking gap (`symmetric_no_equivariant_classifier`, `D2_S2_collapse_equiv`); nested side-crossing addresses under a recording policy; and the three finite exercises (`07`–`09`) on swap invariance, non-transitive width tolerance, and scoped inspection `Terms`.
2. **What it does not support:** Treating transcript-reported labels (`unit_bare`, `bool_empty`) as verified Lean theorem names, treating spoken physics analogies as mechanized physical derivations, or closing `OWE-05` without supplied `Terms`.
3. **Narrowest defensible claim:** Without `Irrefl`, a witnessed pair can live on `Unit`; with `Irrefl`, at least two points are required, and separating them via a swap-invariant unary classifier (a map into a trivially acted-on output) requires breaking `S2` swap symmetry (`D2` orientation or observer anchoring), whereas when outputs also carry the swap action, `id` is equivariant (`nontrivial_output_action`).
4. **Next test needed:** Inspect how cost metrics ($\mu_1$, $\mu_2$), simplicial ladder scaling, and non-forcing countermodels govern multi-step expansion in [Chapter 04](04_cost_metrics_scaling_and_metatheory.md).

---

[Previous: Chapter 02 — Experience Reports and Hidden Contributions](02_experience_reports_and_hidden_contributions.md) · [Index](README.md) · [Next: Chapter 04 — Cost Metrics, Simplicial Scaling, and Metatheory](04_cost_metrics_scaling_and_metatheory.md)
