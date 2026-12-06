# Round 66 — Does Bob follow a swatch, a side or Alice’s word?

<!-- markdownlint-disable -->

## Run record

Both providers received the same single-turn packet independently. The answers below reproduce their returned assistant text. Hypothetical takes are research examples.

| Provider | Returned model | Effort | Output cap | Input tokens | Output tokens | POST attempts |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| astra | gpt-6.2-astra | max | 128,000 | 237 | 17566 | 1 |
| fugu | fugu-ultra-v2.0 | xhigh | 1,000,000 | 1227 | 20251 | 1 |

## Exact sent packet

<!-- begin:round-66-input -->
Work the case from each participant’s position. Name who supplies each observation and who can use it. Give the rival readings, a result on which they part company if one is available, and the receipt still owed. Mark invented records as examples. Keep a participant’s words, later corrections and passes attributable to that person. Where two readings survive, say exactly which question stays open.

66. Does Bob follow a swatch, a side or Alice’s word?

Bob picks two unlabelled orange swatches that express a difference *he* can see in a carrot. Before and after hearing Alice, he privately matches the carrot to a swatch. He also gives a spoken color answer. Let Alice say “orange” or “white” about the same carrot. Vary her word independently of the swatches’ left/right positions. Keep track of swatch identity through each swap. Give a small schedule and the rival predictions for following a swatch, always reaching left, and repeating Alice. Which of those rules concerns speech? Ask what the choice felt like before showing Bob the record. What if neither swatch expresses the difference he wanted to keep?
<!-- end:round-66-input -->

## Astra 6.2 max — full response

Response ID `resp_027943433abe786e006b1219a9815c87d2b8eca5abcb4192d4` · Completion recorded 2026-12-04T01:46:23.868568+00:00 · Answer SHA-256 `0c95341a11da4227187358e6a5bfba0f354bf2fa9b373986e33bca3cef5b0a74`.

<!-- begin:round-66-astra-answer -->
**Following a swatch and always reaching left are rival rules for Bob’s private match. Repeating Alice is a rule for his speech.** Bob could follow a swatch with his hand and Alice’s word with his voice. Neither orange swatch stands for “white.”

Bob supplies the contrast: he picks the swatches and indicates what in the carrot he wants to match. Keep that view and the lighting fixed. The recorder gives the swatches hidden IDs, A and B, and logs their positions from Bob’s seat. On each trial Bob privately records his first choice. Cover and reset the swatches; have Alice say her assigned word without seeing his choice. Bob privately records his second match, then gives his spoken color answer.

Alice supplies the cue. She can compare Bob’s audible answer with what she said, but cannot use his private matches unless he shares them. Bob hears Alice’s word; her assigned line does not tell him how the carrot looks to her. With Bob’s released choices and the recorder’s layout key, anyone checking the record can recover both the side and the physical swatch he chose.

**Example schedule and predictions—not observations.** Run each row twice, once per word, and shuffle the eight trials. Arrows run from first to second match. The swatch column illustrates A as Bob’s match; if he initially matches B, the identity prediction is that he keeps B wherever it moves.

| Before (left, right) | Alice’s word on separate trials | After (left, right) | Follow A: side chosen | Always left: swatch chosen |
|---|---|---|---|---|
| A, B | orange / white | A, B | L → L | A → A |
| A, B | orange / white | B, A | L → R | A → B |
| B, A | orange / white | A, B | R → L | B → A |
| B, A | orange / white | B, A | R → R | B → B |

On **every** row, repetition predicts that Bob says “orange” on the orange trial and “white” on the white trial. It predicts neither match.

**Example separating result:** On the second row, suppose Bob chooses A on the left before Alice speaks and A on the right afterward, under both words, while saying whichever word Alice said. That fits swatch tracking and spoken repetition together. Always reaching left would instead give A then B. The first row alone cannot distinguish tracking A from reaching left. And if Bob says “orange” after Alice says “white,” that breaks strict repetition regardless of his reach.

**Before showing Bob the record**, ask privately: “What was it like making the first choice? And the second? What difference were you trying to capture? How, if at all, did that relate to what you said aloud?” Keep his words, demonstration, or pass as his pre-reveal response. After review, append any correction as Bob’s later account; likewise distinguish Alice’s actual utterance from any later clarification by Alice.

The receipt still owed is the **actual paired trial record**—layouts, choices by side and ID, and both people’s actual words—and, for a claim about felt appearance, Bob’s own account. Stable matches with changing speech leave open whether **only his naming changed or the carrot also looked different in a way that left the same swatch the better match**. Even if his post-match varies with Alice’s word at fixed layout and initial match, a changed appearance and a changed criterion for choosing remain distinct readings.

If Bob says neither swatch captures his difference, record *Bob says neither fits*, distinct from *Bob passes*. Invite him to replace or adjust the swatches, point out the contrast, or use another comparison he endorses. Until then the log can establish where he reached and what he said, not what happened to the difference he wanted to keep.
<!-- end:round-66-astra-answer -->

## Fugu Ultra V2 — full response

Response ID `resp-ea484a12e400` · Completion recorded 2026-12-04T01:50:52.682260+00:00 · Answer SHA-256 `3f80e88159c80172736b66ebb337689a79e33406842fce839258c9e7b0c89c1b`.

<!-- begin:round-66-fugu-answer -->
# 66. Does Bob follow a swatch, a side, or Alice's word?

## 0. Short answer

As posed this is a false trichotomy, because the three rules do not govern the same output. "Follow a swatch" and "always reach left" are rules about the **hand** (the private match). "Repeat Alice" is a rule about the **mouth** (the spoken answer). Bob can satisfy one of each at the same time, and that conjunction — hand on the swatch, mouth on Alice — is the most likely outcome. So the design below scores the two channels separately and returns a pair of verdicts.

There is also a fourth rule the question leaves implicit and which is the one actually worth running the study for: **let Alice's word move the hand**. That one is logically independent of all three named rules, and it is where the surviving readings live.

---

## 1. The case from each position

The problem names Bob and Alice. Two further roles are required by the logic (someone must hold the swap log; someone must compute), so I add them and mark the addition as an assumption: **Dana**, recorder/experimenter, and **Eli**, analyst.

**From Bob's position.** He sees a carrot, two orange chips whose difference he himself chose and can see, and he hears a voice. He does not know chip-side history across the occlusion, does not know Alice is reading a prompter, and does not know his own running tally. He is entitled to assert exactly three things on his own authority: *which chip the carrot is nearer*, *what colour word he will say*, and *what the choosing was like, including that the pair fails to carry the difference he meant*. He is not entitled to assert that the carrot looked different — only that it did or didn't seem so to him, which is a report, not a verified perceptual fact.

**From Alice's position.** She has a prompter card, no view of the chips, no view of Bob's matches, and no feedback. She can assert what she uttered and, separately and only if separately elicited, what colour *she* judges the carrot to be. She cannot, at debrief, retroactively convert any trial's utterance into testimony or into non-testimony; the trial's status was fixed when it ran. Note the live ambiguity the prompt creates: "let Alice say 'orange' or 'white' **about the same carrot**" reads as testimony, but varying her word independently of the chips requires a script. Scripting is the right call for independence, and the cost must be stated: we are testing *a heard word from someone who appears to be reporting*, not testimony as such.

**From Dana's position.** She alone holds chip identity through each occlusion, the swap log, the token-rotation log, timestamps, and the photograph at each screen-lift. She supplies no interpretation. She is the only party who can certify that "the same swatch" means the same *colour*, not the same physical card with its nick or smudge.

**From Eli's position.** He handles no trial and supplies no observation. He may use only what the ledger licenses, and he may not rename Bob's certified difference ("depth," say) into his own ("paler"). Pre-registered thresholds are his to fix before data, not after.

## 2. Supply-and-use ledger

| Observation | Supplied by | Usable by | Withheld from |
|---|---|---|---|
| Choice of the chip pair + verbatim statement of the difference it must keep | **Bob** | Dana, Eli | — |
| Ranking of the two chips on "which is nearer white," in Bob's words | **Bob**, pre-study | Eli (licenses any directional prediction) | — |
| Discrimination pre-test score, no carrot present | Bob's responses, coded by Dana | Dana, Eli | — |
| Chip identity, side, and each swap | **Dana only** | Dana, Eli (after collection) | **Bob and Alice** |
| Which word is assigned on each trial | **Randomisation file** (Dana) | Alice reads it; Eli checks independence from position | Bob |
| The acoustic utterance | **Alice** | Bob as input; Dana, Eli as recording | — |
| Pre-word match | **Bob** | Dana, Eli | **Alice** |
| Post-word match | **Bob** | Dana, Eli | **Alice** |
| Spoken colour answer (free response) | **Bob** | Alice hears it; Dana, Eli | — |
| "Neither / not the difference I meant" press | **Bob** | Dana, Eli | — |
| Felt-quality report and any pass | **Bob** | Eli, interviewer | — |
| Alice's own unscripted colour judgment | **Alice**, only if separately elicited | Eli | Cannot be inferred from the script |
| Any later correction | Whoever makes it | Eli, with date + disclosure status | Never overwrites the earlier statement |

Two blocks carry weight. **Alice never sees chips or matches**, or her "white" could be chip-directed rather than carrot-directed. **Bob never sees a tally before the felt-quality interview** — note the limit: he obviously remembers his own actions, so he is blind only to the count, not to the events.

Attribution rule, enforced on every line: speaker, timestamp, and disclosure status (pre-tally / post-tally). A pass is logged as **that person's response**, never imputed and never recoded as missing.

## 3. Receipts Bob must file before trial 1

1. Verbatim statement of the difference the pair must carry.
2. **Whiteness ranking** of the two chips, in his own words. This is load-bearing: if he says the difference is depth of saturation and denies that either chip is "whiter," then *the word "white" has no direction on this pair*, and no "pale-ward pull" can be predicted or read off. Without this receipt the analyst would be inventing the direction.
3. Sorting the two chips with no carrot present, positions randomised, at a high, pre-registered criterion. If he cannot, "follow a swatch" has no content.
4. **Multiple physical tokens of each chip colour, rotated across trials**, so following "the swatch" cannot be satisfied by following a nick or a bent corner.
5. Colour-vision screen.
6. Silent baseline that is stable but off ceiling, so a pull has somewhere to show.

Call the chips **D** and **P** in Dana's ledger only.

## 4. Trial shape (fixed within trial; order crossed across trials)

Screen down, Dana lays D/P → screen up → **pre-word match** (private from Alice) → screen down, **swap or sham-swap** → screen up → **Alice's word, or silence** → then, by condition, **M1** = post-match then speech, or **S1** = speech then post-match. The "neither" key is live at both matches.

Crossing M1/S1 is not decoration: in S1 any match shift could be Bob agreeing with his *own* just-uttered word rather than with Alice.

## 5. Small schedule — 24 trials, fully crossed

This is a **plan**, not a record: word (orange / white / silent) × D's starting side × swap × response order = 24 cells, one trial each, shown in one shuffled presentation order.

| # | Alice | D starts | Swap | Order | D at response |
|---:|---|:---:|:---:|:---:|:---:|
| 1 | orange | R | N | M1 | **R** |
| 2 | *silent* | L | N | M1 | L |
| 3 | white | L | Y | S1 | **R** |
| 4 | orange | R | Y | S1 | L |
| 5 | *silent* | R | N | M1 | **R** |
| 6 | orange | L | Y | M1 | **R** |
| 7 | white | R | N | S1 | **R** |
| 8 | orange | L | N | M1 | L |
| 9 | *silent* | L | Y | M1 | **R** |
| 10 | white | L | N | S1 | L |
| 11 | orange | R | N | S1 | **R** |
| 12 | *silent* | R | Y | M1 | L |
| 13 | white | L | Y | M1 | **R** |
| 14 | orange | L | N | S1 | L |
| 15 | white | R | Y | S1 | L |
| 16 | *silent* | L | Y | S1 | **R** |
| 17 | orange | R | Y | M1 | L |
| 18 | white | R | N | M1 | **R** |
| 19 | *silent* | R | Y | S1 | L |
| 20 | orange | L | Y | S1 | **R** |
| 21 | white | L | N | M1 | L |
| 22 | *silent* | R | N | S1 | **R** |
| 23 | white | R | Y | M1 | L |
| 24 | *silent* | L | N | S1 | L |

Balance (verified): 8 orange / 8 white / 8 silent; 12 swap / 12 no-swap; 12 M1 / 12 S1; D starts left 12 / right 12; **D ends left 12 / right 12**. Chip identity and side are therefore orthogonal by construction, which is the whole point.

Silent trials are not filler. Without them you cannot tell whether "white" pulls Bob off his own default or "orange" merely reinforces it.

## 6. The rules and what each predicts

| | **R1 Follow the swatch** | **R2 Always reach left** | **R2′ Stay on the side you just used** | **R3 Repeat Alice** | **R3′ Let the word move the hand** |
|---|---|---|---|---|---|
| Channel | hand | hand | hand | **mouth** | hand |
| Post-match chip | D on ~24/24 | whatever is at L (12 D / 12 P) | tracks pre-match side | unconstrained | pre→post switches cluster on word trials |
| Post-match side | flips with the swap | always L | = pre-match side | unconstrained | unconstrained |
| Corr. with chip ID | ≈1 | ≈0 | ≈0 | ≈0 | — |
| Corr. with side | ≈0 | 1 | high | ≈0 | — |
| Spoken answer | stable default across words | unconstrained | unconstrained | = Alice's word, incl. "white"; default on silent | unconstrained |

R2′ is included because "always left" and "stick with what you picked" are different rules that the question collapses into one, and they are confounded on every no-swap trial.

## 7. Which rule concerns speech

**Only "repeat Alice."** The other two are rules about where the hand goes and say nothing about what is uttered. That is exactly why the three-way framing fails: R1 and R3 are compatible, and the genuine exclusive contests are **R1 vs R2 vs R2′** inside the hand channel, with **R3′** riding alongside.

A built-in asymmetry: both chips are orange, so **"white" is literally unsayable in the match channel**. The hand can at most drift toward whichever chip Bob certified as nearer white; it can never *agree* with Alice. This is a design debt, not a finding (see §12).

## 8. Where the rules part company

- **R2 dies cheaply, before Alice ever speaks.** A pure left bias predicts the *pre-match* is left on all 24. If Bob pre-matches right on roughly half, R2 is finished with no further analysis.
- **R1 vs R2** separate on the 12 trials where D sits right at response: **1, 3, 5, 6, 7, 9, 11, 13, 16, 18, 20, 22**. Pre-registered: ≥10/12 D ⇒ R1; ≤2/12 ⇒ R2; 3–9 ⇒ unresolved mixture.
- **R1 vs R2′** separate only on swap trials where Bob's pre-match was on the right: **4, 12, 15, 17, 19, 23**. Here identity says left, perseveration says right. Pre-registered: 6/6 identity ⇒ R1 (p ≈ .016); 5/6 is suggestive only, which is an honest admission that six trials is too few — repeat the block three or four times.
- **R3** separates in the mouth on the 8 "white" trials — **3, 7, 10, 13, 15, 18, 21, 23** — read against the silent-trial default.
- **All of them separate at once** on white ∧ D-at-right: **3, 7, 13, 18**. Of those, **3 and 13** are strongest, because the chip also moved mid-trial, so "he just pointed where he pointed before" is excluded.
- **R3′** has no cheap separating trial. A binary two-chip match is a very coarse detector; a 15-point pale-ward shift needs hundreds of trials. The fix is instrumental, not more trials: replace the two-chip match with a **5–7 chip graded ladder or a continuous adjustment** along the dimension Bob certified.

## 9. Illustrative outcome

**[EXAMPLE — INVENTED DATA, no evidential weight]**

Pre-match D on 24/24; pre-match side left 13, right 11. Post-match D on 21/24, P on trials **7** and **21**, one "neither" press on trial **19**. Speech: "orange" on 8/8 orange and 8/8 silent trials; "white" on 6/8 white trials.

Read-off: on the 12 R1-vs-R2 trials, D on 11/12 → **R1**. On the six R1-vs-R2′ trials, identity on 5/5 scored, one pass → **R1 again, suggestively**. R2 was already dead at pre-match. Speech tracks Alice 6/8 against a 0/8 silent baseline → **R3**. The two P-matches fall one in M1 and one in S1, one on each side — so they are not a side artifact and give no support to "he was agreeing with his own utterance," but with n = 2 this is description, not inference.

**Verdict: Bob follows the swatch with his hand and Alice with his mouth, simultaneously.** The side rules are refuted. R3′ is a two-trial whisper this instrument cannot resolve.

## 10. Rival readings, the result that splits each pair, and the receipt owed

| Reading | Claim | Parts from its rival at | Receipt owed |
|---|---|---|---|
| **A. Speech-only compliance** | The word moves the utterance; look and match untouched; the 2 P-matches are noise | **Anonymous channel block**: Bob types his word into a sealed box Alice cannot hear. "White" rate collapses to ~0 ⇒ A; survives ⇒ not A | Audio of both voices, randomisation file, anonymous-block data |
| **B. Naming-boundary re-tuning** | Nothing insincere, nothing looks different; Bob revises which *word* a washed-out orange licenses | **Next-day transfer, no Alice**: naming boundary for pale-orange objects has moved while matches have not ⇒ B | Delayed transfer block with novel objects |
| **C. Appearance shift** | The carrot looks slightly paler; a two-chip instrument registers it only weakly | **Carryover into the next trial's silent pre-match**, plus a criterion-free measure | Ladder or continuous match; adaptation/afterimage or a 2AFC with an answer fixed by metrology |
| **D. Criterion shift, appearance unchanged** | Same look, same meaning, different cut-point when the chips are close | Signal-detection decomposition **against a graded series of test surfaces** — not available with one carrot and two chips — with payoffs manipulated. Shift tracks payoff ⇒ D; survives payoff-balancing ⇒ C | Spectrophotometry + illuminant SPD; a multi-level stimulus set; payoff manipulation |
| **E. Self-consistency with his own utterance** | Not deference at the match; agreement with what he just said aloud | **Already crossed: M1 vs S1.** Pale-ward matches concentrated in S1 ⇒ E; spread evenly ⇒ not E | ~40+ white trials; 8 cannot carry it |
| **F. Token-following artifact** | "Same swatch" tracked a nick, not a colour | Token rotation: behaviour unchanged across physical duplicates ⇒ not F | Dana's token-rotation and orientation log |
| **G. Testimony vs stimulus** | Bob deferred to a person's report, or merely responded to a sound | Block with Alice unscripted and genuinely judging, versus the scripted block | Alice's own dated, separately elicited judgment |

## 11. Felt quality, asked before the record is shown

Immediately after trial 24, before any tally. Open questions only, passes permitted: *What was choosing like? Were there trials that felt different? What, if anything, did the voice do? Did the two chips ever fail to capture what you meant?*

**[EXAMPLE — INVENTED TRANSCRIPT, attributed and dated]**

- **Bob, pre-study, choosing the pair:** "This one is the carrot. This one is the carrot in a photo that's gone a bit yellow. The difference I want to keep is the *depth*, not the lightness."
- **Bob, pre-study, whiteness ranking:** "Neither is white. If you made me, the second one, but that's not the difference I care about." *(This receipt is why no directional pale-ward prediction is pre-registered as primary.)*
- **Bob, felt-quality interview, pre-tally:** "Most of them I just saw it, there wasn't a choice in it. Two or three, the word sort of sat on top of the carrot and I had to look again. I think I ended up in the same place."
- **Bob, on saying "white," pre-tally:** "I said it back. It didn't look white. Saying 'white' felt like agreeing with her, not like describing the carrot."
- **Bob, asked whether the carrot actually looked whiter:** "Pass." *(logged as Bob's pass)*
- **Bob, next day, post-tally correction:** "I said 'two or three.' The sheet says I said 'white' six times. I correct the count. I do not correct how it felt, and I still pass on whether it looked different."
- **Alice, debrief:** "I read the cards. Left to me I'd have said orange every time."

The post-tally line is appended as **Bob / post-disclosure**; it never replaces **Bob / pre-disclosure**. Alice's debrief is **Alice / post-hoc** and cannot retroactively relabel any trial.

## 12. Where two readings survive: the question that stays open

On the illustrative outcome, the hand-channel contest closes: swatch, not side. The speech-channel contest closes: Bob repeats Alice. What does **not** close is **C against A and D**, because all three predict the same two stray P-matches. The open question, stated exactly:

> **Did Alice's word change which chip the carrot looks nearest to Bob, or did it change only which word he will utter and which chip he will reach for, with the look unchanged?**

Operationally: *is the pale-ward shift still present when (i) the match is unobservable by Alice and unscored, (ii) the match precedes rather than follows Bob's own spoken answer, and (iii) the following trial's silent pre-match is measured with no word in the air?*

The honest residue: **no matching task settles "looks" against "criterion" from behaviour alone** — a shifted match is still a response. This open question has a permanent behavioural floor. Closing it requires a criterion-free measure (adaptation/afterimage, or a 2AFC whose correct answer is fixed by metrology), not more trials of this task. A second, smaller open question also survives on the illustrative data: **G**, whether Bob was deferring to a testifier or responding to a sound — and the scripted design alone cannot answer it.

## 13. What if neither swatch expresses the difference he wanted to keep?

This is the branch that can quietly wreck the study, so it is handled by protocol, not by judgment afterwards.

**Why it matters more than it looks.** If neither chip carries Bob's difference, every match is a forced choice between two wrong answers, and the match stops measuring perception and starts measuring a *tie-breaking policy*. Tie-breaking policy is exactly where side bias and deference leak in. The predicted consequence is sharp: **apparent social influence will be largest precisely where perceptual evidence is weakest.** An under-expressive pair therefore manufactures evidence for R2, R2′ and R3′ out of nothing. The match is not neutral evidence unless Bob certifies the pair.

**Two failure modes, distinguished first.** *Right dimension, wrong range* — both chips express the quality Bob means but the carrot falls outside them; fix by extending to a graded ladder. *Wrong dimension* — his difference is gloss, translucency, mottling, or a two-tone core/cortex that flat chips cannot express at all; fix by redesigning the comparison, not by forcing a pale/deep reading onto it.

**Protocol.**
1. A standing **"neither / not the difference I meant"** key at every match, with a one-line reason in Bob's words. Logged as Bob's response.
2. **Pre-registered halt:** pass rate above a fixed threshold (e.g. 20%) in any block ⇒ stop, do not analyse, re-pick.
3. **Re-pick is Bob's**, not the analyst's: a new pair, a 5–7 step ladder, or two ladders if the difference turns out to be two-dimensional. Reason recorded verbatim and dated.
4. **Never pool across a re-pick.** A re-pick made after seeing results is a forking path and must be reported as exploratory. Old responses are retained but may not be cited as evidence that Bob followed a meaningful swatch distinction.
5. Add a genuinely pale/white chip in a clearly separated extension block, so "white" becomes sayable in the nonverbal channel and the two channels can finally be compared symmetrically — reported separately, not merged.
6. If Bob raises the problem only *after* seeing the record, keep it as a dated post-disclosure correction. It can motivate a new study; it cannot rewrite the trials that ran.

**The conceptual point.** The chip set is *Bob's own instrument*. Its failure is therefore itself a report by Bob — a finding, not an error: it says the difference he can see in this carrot is not a flat-chip difference. And it has a direct consequence for the original question. If no pair of chips can carry that difference, **"Bob follows a swatch" has no determinate content**, R1 drops out, and the question collapses into a two-way contest between side and speech, conducted on impoverished data that happen to favour exactly those two. That collapse must be reported as the result, not papered over with a substitute pair.

## 14. Receipts still outstanding

| Owed by | Receipt |
|---|---|
| **Bob** | Verbatim statement of the difference; whiteness ranking of the two chips; discrimination score with no carrot; colour-vision screen |
| **Alice** | Her own dated, unscripted judgment of this carrot, collected before the study; a statement of her perceived standing relative to Bob (deference scales with authority) |
| **Dana** | Spectrophotometry of D, P and the carrot surface under the exact illuminant, plus the illuminant SPD; full swap log with a photograph at each screen-lift; token-rotation log; blind prosody coding of Alice's recordings |
| **Eli** | Pre-registered thresholds (fixed in §8) and a power statement: 24 trials carries the swap contrast comfortably, carries the speech contrast, and **does not** carry R2′ (6 trials), R3′ or the M1/S1 contrast; the silent-baseline noise floor before any shift is called a shift; replication with a second Alice; an explicit note that this is a single-subject case study, not a population estimate |

## 15. Assumptions

One carrot, fixed illuminant and geometry, no handling or rotation. Both chips orange by stipulation. Alice scripted, acoustically present and visually absent, undisclosed until debrief — with the cost of scripting stated in §1. Bob's matches private from Alice. Speech is **free response, never a forced choice between "orange" and "white"**; otherwise "repeating Alice" is an artefact of the response set rather than a finding. Dana and Eli are roles added by me because the logic requires them. No objective correctness exists until the metrology lands; until then "correct" means only "consistent with Bob's own silent baseline." **Every number in §9 and every quotation in §11 is an invented illustration** included to show the shape of the inference, and carries no evidential weight; the §5 schedule is a plan, not a record.
<!-- end:round-66-fugu-answer -->
