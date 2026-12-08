# 02 · Whose answer reached me? (`U1` `BypassContact` & Genesis `genesis_report_runtime`)

<!-- markdownlint-configure-file { "MD013": false } -->

Liv and Tom can share one joint "no" and still face different next answers. That comparison is the filing sheets. This chapter carries the same discriminating pair `(x, y)` into `U1` (`BypassContact`) and from there into `ANA-003-GEN` / `genesis_report_runtime`, keeping **available operations** (`compiledView`, `replayP`) strictly separate from **performed witnesses** (`Answered`, `Receipt`). [The sheets](../_archive/education_000_u0_eschaton/levels/10_does_tom_still_stand.md)

Hold a grip. Make a choice, and feel the answering pressure you expected. A second contact, on a bypass around the selected strand, stays quiet. Your partner can pull that strand. A motor on the same strand can pull it too.

Predict before you uncover the two histories. Can that pressure, with the bypass quiet, tell the named partner from the motor?

Uncover them. In one history your partner alone pulls. In the other the motor alone pulls. Both are pressure at the grip and a quiet bypass. The feeling does not separate them. Now disconnect only your partner's path, and leave the motor able to load the strand. Predict again, then look. In the partner-only row the pressure goes away. In the motor-only row it stays. If that motor-only control fails, silence after the disconnection can mean that either path was cut. A switch label does not say which.

One more prediction. Suppose the motor alone already produces the maximum reading, "pressure," and your partner pulls as well. Before and after you disconnect your partner, both histories still give pressure and a quiet bypass. Your partner may have contributed. The reading does not say so. Ask the person at the other grip which choice, if any, they took themselves to be answering. They can correct the question or pass. [The grip](../_archive/education_000_u0_eschaton/levels/06_whose_stroke_reached_me.md)

The model fixes a narrower question than the feeling. Did the named peer contribute the requested correction in response to this grip's choice at the switched sample? Keep the four roles distinct. The receiver is the grip that asks. The tester is the port that changes its tab. The sample is the switched sample of the target occasion. The release is what lets the stroke go. Ask it from each grip's position before asking what the two grips can establish together. [BypassContact.lean](../../../fm/lean/AnomalonCosmos/U1/BypassContact.lean)

A sentence below is derived only on the declared `Terms` of the cited declaration. The exercise, the sheets, and a theorem placed side by side are a comparison.

---

## Transition 2A: From `U0` to `U1` (`BypassContact`: `liveWired` vs. `servoWired`)

| Transition Field | Specification |
| --- | --- |
| **Old report** | The original grip record `(live q).original = (servo q).original` (`servo_same_grip`), returning `R(x) = R(y) = original` (`false` bypass-ignorant reading). |
| **Failed demand** | Warrant `Answered q` (did the named peer contribute the requested correction at the switched sample?) from the original grip alone. |
| **Counterexample exposing failure** | **Running pair `(x, y)` (Stage 2, `U1`):** `x = liveWired q` vs `y = servoWired q` share `R(x) = R(y) = original` (`servo_same_grip`), while `Answered q (live q)` holds (`A(x) = true`) and `¬ Answered q (servo q)` (`A(y) = false`, `servo_no_answer`). |
| **Proposed change (`Terms`)** | Supply `Terms q h` (`covered`, `bypassReported`, `named`, `current`, `releasedByChoice`), a `matched` original grip, and the bypass-flag coordinate `flag h` (`view flag h = (h.original, flag h)`). |
| **Argument that the change works** | Under `Terms q h`, `quiet_sound` and `local_warrant` warrant `Answered` whenever `matched q h.original` and `flag h = false`. `minimum_at_live` establishes for **task** = warrant `Answered` at `liveWired`, **comparison class** = supplementary maps `extra : Wired q -> S`, **cost** = distinct values on `liveWired` and `servoWired`, that the minimum is **2** values (`false` on `live`, `true` on `servo`), attained by `flag`. |

---

## The same original, two answers

`live` puts the requested stroke on the selected strand and leaves the bypass empty. The feed is current, so the flag is quiet. That selected stroke is the request, so `Answered` holds by the definition of `Answered`. `servo` puts nothing on the selected strand. It puts a motor stroke on the bypass, with the requested sample and the requested release, and the feed is current, so the flag is raised. `servo_no_answer` states that this servo is not `Answered`.

`servo_same_grip` states that the two trials have the same original grip. It and `servo_no_answer` are private lemmas in the module. The receipt's public list has eight theorems, and these two are not on it. A reader who is given only that original has one record. One history answers and the other does not.

`minimum_at_live` states that if a supplementary value warrants `Answered` at `liveWired`, that value differs on `servoWired`. A supplement which takes the same value on both histories is excluded. The shared original is one such reading. Ignoring the flag does not by itself make a supplement constant: `live` still carries the requested stroke and an empty bypass, while `servo` carries an empty selected strand and a motor on the bypass. What the original record can carry is the matched correction itself: the switched sample shows this grip's choice and the opposing force. That shared original does not warrant that the named peer contributed the request. The filing sheets are the same shape on another question. They are not this pair, and they are not `minimum_at_live`.

The plain servo is not a `LooksLive` trial. `LooksLive` requires the live flag view and a failed answer. The servo's flag is true. `minimum_at_live` states that the live flag is false and the servo flag is true. That separation is the cost in the third section. It is not `replay_and_servo`.

## What a quiet bypass uses

`quiet_sound` uses `Terms` in two steps.

The original is matched when the switched sample carries this grip's choice and the opposing force. The flag is quiet. `covered` says that a matched original loads the selected strand or the bypass. `bypassReported` says that a loaded bypass raises the flag. The quiet flag rules the bypass out, so the selected strand is loaded.

`named`, `current`, and `releasedByChoice` then apply to that selected stroke. The source is the hand of the name `peerName` assigns to this receiver. The stroke's sample is this switched sample. The release is this receiver's selection of this choice at that same sample. Those three fields are the requested stroke, so `Answered` holds.

`local_warrant` states the warrant those steps give. On a wired history, a matched original and a quiet flag warrant `Answered` for the view that keeps the original grip and the flag. The warrant may decline every other view. Inside `Wired`, the quiet matched test is sufficient for that warrant. The theorem does not say it is necessary for `Answered`, and it does not speak for a family that drops `Terms`.

For each field, the control is a matched quiet history on which `Answered` fails when that field is dropped. `replay_and_servo` states `LooksLive` for `replay`, `tapped`, and `cueStroke`. It does not say which field failed. `unaccounted_path`, `omitted_route`, and `earlier_stroke` are recorded clients in the [bypass receipt](../../../fm/lean/AnomalonCosmos/U1/bypass_contact_verification.json), not declarations of the module file. The last column is a reading of the history against the definition of `Terms`. That reading is a comparison.

| Term removed | History | Control | Fields that fail |
| --- | --- | --- | --- |
| `covered` | The live grip, with nothing loaded on either line. | `unaccounted_path` states that it looks live and is not on `Terms`. `omitted_route` states that it looks live and that neither line is loaded. | `covered` only. The bypass is empty, and there is no selected stroke, so the other four fields hold. |
| `bypassReported` | An earlier hand stroke loaded on the bypass, with the quiet value stored. The selected strand is empty. | `replay`, one of the three trials in `replay_and_servo`. | `bypassReported` only. The loaded bypass is not the request: its occasion is `earlier`, and its release is that earlier selection. `current` and `releasedByChoice` quantify over the selected strand, which is empty. |
| `named` | A motor on the selected strand. The motor keeps the requested sample and the requested release. The bypass is empty. | `tapped`, one of the three trials in `replay_and_servo`. | `named` only. |
| `current` | The named hand and the requested release stay. The stroke's sample moves to the earlier switched sample. | `earlier_stroke` states that this history looks live. | `current` only. |
| `releasedByChoice` | The named hand still strikes this switched sample. The release is `commonCue`. | `cueStroke`, one of the three trials in `replay_and_servo`. | `releasedByChoice` only. |

`cueStroke` is a current human stroke released on `commonCue`, a common-cue stroke. The declaration does not call it a cue-timed stroke.

A stored quiet value is not itself the failure. `saved_quiet_with_no_load`, in the same receipt, keeps `Terms` and `Answered` when the live stroke stays selected, the bypass is empty, and the feed stores `false`. `replay` fails because that stored quiet value sits over a loaded bypass.

The flag without the original is a different cut. `flag_alone_fails`, in the receipt, states that the flag alone does not warrant `Answered` at `liveWired`. The recorded `idle` history sets the switched force to `choice q`, leaves both lines empty, and uses a current feed. It is wired because that unmatched force makes `covered` vacuous and the other four fields hold vacuously. It is quiet because the current feed sees an empty bypass. It is not an answer because neither line carries `requested q`. `Answered` does not mention force. The force mismatch is what keeps this quiet non-answer inside `Wired` while its flag equals the live flag. `local_warrant` uses the quiet flag together with the matched original. That pair is not a sixth field of `Terms`.

The same release field fails on another control. When the receiver is not the tester, `earlier_selection_same_tab` states that the choice equals the cue, and that a stroke released by `.selection q.receiver < .target, false > q.cue` looks live. That is the baseline selection of tab `q.cue` on the unswitched target sample. The occasion is `target`, not `Occasion.earlier`. The hand, the struck sample, and the tab can match the request. Only the release sample differs. `unchanged_choice_rival`, in the receipt, applies `rival_defeats` to one such history for the right-hand receiver.

## What the repair costs

The **task** is to warrant `Answered` at `liveWired`. The **comparison class** is the supplementary maps on the wired histories `Wired q`. The **cost** is how many distinct values such a map takes on `liveWired` and `servoWired`, the two histories that share the original grip.

`minimum_at_live` states three conjuncts. Any supplementary value that warrants the answer at the live wired history differs on the servo wired history. The flag view warrants the answer there. The flag is `false` on `live` and `true` on `servo`. The bound is two values in that class. The Boolean flag attains it, with the spellings `false` and `true` already in `Bool`. The quantifier is every query, so the same three conjuncts hold with either port as the receiver.

`raised_is_ambiguous` is not that theorem. It states that some two wired histories share the flag view, one answers, and the other does not. Its proof uses a live stroke that also loads a motor on the bypass, and the servo alone. Both of those histories raise the flag. A raised flag can fit a real contribution with a loaded bypass, and it can fit a servo alone. The quiet value is the one `local_warrant` uses. The raised value is the second value the lower bound asks the report to have. It is not a second warrant.

The two values are not two fresh glyphs. The S(n) presentation grammar is another stock. Its ground token is `<>`, and a glyph is a lower-case letter or a digit. [S(n) presentation grammar](../../../atlas/papers/000_anomalon_cosmos/ANA-001-SN/education/grammar/sn.ebnf) · [Witness tower](../../../atlas/papers/000_anomalon_cosmos/ANA-003-GEN/docs/worked_examples_appendix.md) `minimum_at_live` does not state those spelling rules, and it does not state a glyph increment. Reading the tower's coloring bound as a bound on these two histories would be a further comparison.

## Whether the warrant travels (and Available Operations vs. Performed Witnesses)

Keep the live flag view, and try four other histories:
- `replay`: an earlier hand stroke on the bypass with stored `false`.
- `tapped`: a motor on the selected strand (empty bypass, current quiet feed).
- `cueStroke`: current human stroke released on `commonCue`.
- `earlier_selection_same_tab` (when receiver != tester): stroke released by the baseline selection on the unswitched target sample.

`replay_and_servo` states `LooksLive` for the first three only. `earlier_selection_same_tab` states it for the fourth. None of the four is the plain servo.

`reading_iff` is the handoff test in this module. For any family of histories, the original grip together with a supplementary value warrants `Answered` at the history in hand exactly when every history with that same original and that same value answers. If one compatible history fails, the warrant fails. If every compatible history answers, this view warrants the answer. The theorem does not mention an update word or a quotient.

`rInfinity_iff_word_kernel` has a similar shape for a different task. Two states remain together when a supplied observation agrees after every finite word of a supplied update. [FiniteDistinction.lean](../../../fm/lean/Archive/FiniteDistinction.lean) That declaration does not mention a grip, a flag, or `Answered`. Treating `reading_iff` as that quotient would be a comparison on a machine built for the purpose. It is not a reading of either theorem.

`rival_defeats` is the failure direction on a two-history family. The live trial sits at `false`. Any `LooksLive` rival sits at `true`. The flag view does not warrant `Answered` at the live index. One same-view false rival is enough.

**Available operations vs. performed witnesses:** In `U1` (`ContextProgram.lean`, `PrimitivePassage.lean`), `compiledView` and `replayP` are **available operations** that replay an event list into a state and read its compiled columns. By contrast, `Answered` and a recorded `Receipt` (such as the `bypass_contact_verification.json` enumeration of `2,017,200` rows, `13,128` on `Terms`, `16` accepted) are **performed witnesses** or recorded checks of an actual execution. A compiled view does not supply the physical contact, and a finite replay receipt does not establish `quiet_sound` for unseen histories.

## Transition 2B: Transport from `U1` to `ANA-003-GEN` (`genesis_report_runtime`)

| Transition Field | Specification |
| --- | --- |
| **Old report** | Collapsed history report `report = "forgotten"` across two `NamedHistory` runs in `genesis_report_runtime::Request`. |
| **Failed demand** | Answer `ProtectedQuestion` (`Question::HasDatum("d")`) from the collapsed report alone via a total decoder `Decision::Decoder`. |
| **Counterexample exposing failure** | **Running pair `(x, y)` (Stage 2->3, `Genesis`):** Map `liveWired` (`x`) to `hist_x` (admits datum `"d"`) and `servoWired` (`y`) to `hist_y` (omits `"d"`), both carrying collapsed `report = "forgotten"` (`R(x) = R(y)`). `ProtectedQuestion::HasDatum("d")` gives `A(x) = Boolean(true) != Boolean(false) = A(y)`. |
| **Proposed change (`Terms`)** | Run `genesis_report_runtime::evaluate` (which replays both histories via `GenesisConstruction` and invokes `factor_report`), returning `Decision::Collision` on the collapsed report, and add the separating `Fact` report (`"has_d=true"` vs `"has_d=false"`) or repair steps (`RepairAllowance`). |
| **Argument that the change works** | Under the separating `Fact` report, `factor_report` returns `Decision::Decoder`, and `genesis_report_runtime::verify(&expected, &candidate)` replays all original histories and global tasks against `source_sha256()` and `request_sha256()`, refusing any tampered or collision-hiding candidate. |

Sources: [ContextProgram.lean](../../../fm/lean/AnomalonCosmos/U1/ContextProgram.lean) · [PrimitivePassage.lean](../../../fm/lean/AnomalonCosmos/PrimitivePassage.lean) · [genesis_report_runtime.rs](../../../code/rust/wdp/genesis_report_runtime.rs) · [ANA-003-GEN paper](../../../atlas/papers/000_anomalon_cosmos/ANA-003-GEN/paper.md)

## The open bridge

The sections above are one receiver's question, repeated for the other receiver by changing the query. They do not yet say that the two grip records are one occasion.

`shared_act_suffices` states a sufficient condition for one proposed act read from two views. Each party warrants the shared claim from its own view, and a supplied binding sends that shared claim on to both parties' acts. [EncounterPerformance.lean](../../../fm/lean/AnomalonCosmos/loose_files/EncounterPerformance.lean) The binding is an extra term. The theorem does not construct it for these grips, and it does not say that the condition is the only one.

The open question is that binding. What would let both grip records be the same occasion, and let each party's warrant hold on its own reading of the named partner and of this choice? The bypass receipt records two open sentences. Establish how each participant binds the named person, the particular selection, the stroke, and a truthful bypass readout to the physical paths at its own grip. Reused tags, persons, or occasions must still be distinguished by the parties. [Bypass receipt](../../../fm/lean/AnomalonCosmos/U1/bypass_contact_verification.json) · [Work queue](../../../fm/lean/AnomalonCosmos/U1/WORK_QUEUE.md#can-my-grip-tell-that-you-answered-this-choice-here) · [Occurrence target](../../../dag/derivations/02_genesis_original_open/owe05_occurrence.md)

## Status Summary (Stage 2)

- **Preserved:** `quiet_sound`, `local_warrant`, `minimum_at_live` (2-value bound for `(task: Answered at liveWired, class: Wired supplements, cost: distinct values on live/servo)`), `reading_iff`, `rival_defeats`, and `genesis_report_runtime` `Decision::Collision` / `Decision::Decoder`.
- **Weakened / Scoped:** `local_warrant` holds inside `Wired` for `(original, quiet flag)` only; `raised_is_ambiguous` shows a raised flag is not a second warrant.
- **Refuted:** Inferring `Answered` from original grip alone (`servo_same_grip` + `servo_no_answer`), from `flag` alone (`flag_alone_fails`), or from orbit coverage alone (`orbit_coverage_does_not_entail_answered`).
- **Open:** Binding both physical grip records to one shared occasion (`shared_act_suffices` external binding) and `OWE-05`.

Next, carry `(x, y)` into multi-chart gluing (`DER-9150` / `DER-52`) and the linear cochain encoding of `ANA-004-WDP` in [when two endings agree](03_when_two_endings_agree.md).
