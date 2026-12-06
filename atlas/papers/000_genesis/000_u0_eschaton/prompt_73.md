# Round 73 — Can Alice learn Bob’s distinction in one direction only?

<!-- markdownlint-disable -->

## Run record

Both providers received the same single-turn packet independently. The answers below reproduce their returned assistant text. Hypothetical takes are research examples.

| Provider | Returned model | Effort | Output cap | Input tokens | Output tokens | POST attempts |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| astra | gpt-6.2-astra | max | 128,000 | 194 | 15659 | 1 |
| fugu | fugu-ultra-v2.0 | xhigh | 1,000,000 | 1168 | 17021 | 1 |

## Exact sent packet

<!-- begin:round-73-input -->
Work the case from each participant’s position. Name who supplies each observation and who can use it. Give the rival readings, a result on which they part company if one is available, and the receipt still owed. Mark invented records as examples. Keep a participant’s words, later corrections and passes attributable to that person. Where two readings survive, say exactly which question stays open.

73. Can Alice learn Bob’s distinction in one direction only?

Bob uses two private swatch names. Alice can predict his choice in familiar lighting. Have Bob choose a new, reachable comparison and make predictions in both directions before either reveals a choice. Construct a mapping that permits Alice to predict one of Bob’s distinctions while erasing one of her own. State what a successful held-out comparison would establish between them. What would be required to conclude that the carrot looks the same to both, and what if either person says that this particular comparison misses their experience?
<!-- end:round-73-input -->

## Astra 6.2 max — full response

Response ID `resp_0a256c56123dfafb006b121fd56e9487d2b89e23a4bae462b4` · Completion recorded 2026-12-04T02:12:56.413689+00:00 · Answer SHA-256 `d0110936acf962c23839b4e659a5cd2f5345f8c114f54574f92ed4825c681d29`.

<!-- begin:round-73-astra-answer -->
**Yes—Alice can learn to predict Bob’s swatch choice without Bob’s choice specifying hers.** Bob can indicate which swatch he picks; call his two responses \(B_0\) and \(B_1\) without assuming what either looks like to him. Both can observe the carrot and the lighting. Each can use their own impression to make a match. Once the choices are revealed, Bob supplies the check on Alice’s forecast, and Alice supplies the check on Bob’s. Both can inspect those checks; neither observes the other’s impression.

**Example only.** Suppose Alice uses three match marks, \(p,q,r\), and two rules fit the familiar trials: “repeat Bob’s old name for each carrot” and “translate Alice’s current match by \(f(p)=f(q)=B_0,\ f(r)=B_1\).” This carrot’s old Bob-name was \(B_1\).

Bob chooses the held-out comparison: move this carrot under the other table lamp and match it to their respective swatches against three unused backing cards in turn. Alice commits to \(f\). For a reverse forecast using just his swatch name, Bob commits to guessing \(p\) for \(B_0\) and \(r\) for \(B_1\). Each privately writes down both a match and a forecast for every card before either reveals a choice.

| Backing | Alice’s slip: my match; my forecast of Bob | Bob’s slip: my match; my forecast of Alice |
|---|---|---|
| 1 | \(p;\ B_0\) | \(B_0;\ p\) |
| 2 | \(q;\ B_0\) | \(B_0;\ p\) |
| 3 | \(r;\ B_1\) | \(B_1;\ r\) |

On card 1 the old-name rule predicts \(B_1\), whereas Alice predicts \(B_0\); Bob’s recorded choice would favor Alice’s rule. Across cards 1 and 3 she predicts his distinction. Across cards 1 and 2 the translation erases hers: no single answer to “which Alice mark goes with \(B_0\)?” can be right on both. The loss is in the translation, not necessarily in Bob’s vision.

Such a result would establish that Alice’s advance forecast worked on Bob’s new comparison, not just on the familiar examples. **The receipt still owed for a reliable skill** is actual, repeated success on fresh comparisons, including cases that separate the translation from familiar cues. Whether Bob could predict Alice’s \(p/q\) split using information *besides* his swatch name remains open.

If “looks the same” means “matches the same reference,” both can supply matches under an agreed criterion. Literal sameness of felt colour would require an independently justified way to distinguish **the same look** from **different looks yielding these very choices**. Even perfect forecasts both ways would not do that. The open question is whether this carrot in this light has the same colour quality for Alice as for Bob.

If either says the comparison misses their experience, keep the qualification with its speaker. For example, append *Alice, later: “\(q\) was only the nearest swatch”* to Alice’s original choice; if Bob declines a match, record *Bob: pass*, with no Bob choice to score on that trial. A forecast can correctly predict a choice without vindicating the comparison. Invite the person who objects to propose a better reachable comparison, with fresh forecasts, or to pass. Neither person’s objection or assent speaks for the other.
<!-- end:round-73-astra-answer -->

## Fugu Ultra V2 — full response

Response ID `resp-d1a4e6776a81` · Completion recorded 2026-12-04T02:17:03.777141+00:00 · Answer SHA-256 `55fe5740769a6484d3b12d717654a315ee54f45627de9d0d2c9c5c557ac67245`.

<!-- begin:round-73-fugu-answer -->
# 73. Can Alice learn Bob's distinction in one direction only?

**Answer in three parts, because "one direction only" is three different claims.**

1. **Map-level (trivially yes, by construction).** The translation Alice learns is many-to-one, so it has no inverse. This is guaranteed, not discovered, and it is an asymmetry between *vocabularies*, not between *people*.
2. **Person-level (empirically testable, not yet established).** That Alice passes a forward test while Bob fails a *matched* reverse test requires its own experiment: same response space, same chance level, same training, enough trials to bound Bob's accuracy. Nothing about the mapping pays this.
3. **Capacity-level (not establishable by any finite protocol).** "Bob *cannot* learn it" is a null claim; the best available is an equivalence bound plus threshold data, and perceptual learning makes even threshold results defeasible.

The common error in this case is reporting (1) as though it were (2) or (3). The rest of the case is built to keep them apart.

---

## 1. Participants and standing

| Participant | Authoritative on | Not authoritative on |
|---|---|---|
| **Bob** | What he calls a swatch; that something feels missed by a test | Whether his prediction was scored correctly; what Alice sees; whether his vocabulary exhausts his own discrimination |
| **Alice** | Her own calls; what cue she was attending to | Whether her cue is Bob's basis; what Bob sees |
| **Chris (referee)** | Seals, timestamps, randomization, illuminant, spectrophotometry, scoring | Anything about either person's experience — Chris supplies no phenomenal data at all |

Chris is structurally necessary, not a convenience: "predictions in both directions **before either reveals**" is unenforceable without a third party holding the seals.

---

## 2. Observation ledger — who supplies, who may use

| Observation | Supplied by (only) | May be used by, for what | May **not** be used for |
|---|---|---|---|
| Bob's `kell`/`mard` call | Bob | Training calls → Alice, to fit a rule. Sealed test calls → Chris, as scoring targets | Alice may not see a test call before committing; not evidence about Alice |
| Bob's gloss ("kell has a weight to it") | Bob | Chris, as a hypothesis generator; Alice, as a hint | Not scorable until it implies a *differing call* on some reachable comparison |
| Bob's selection of the held-out set + reachability certification | Bob | Chris, to build and randomize the run | Bob may not see Alice's sealed rule before selecting |
| Alice's fine discriminative cells | Alice (responses); Chris (reliability estimate) | Chris, to build the mapping; Bob, as reverse-test training | Not usable by Bob to recover the rationale of his own boundary |
| Alice's public colour names | Alice | Chris, Bob | — |
| Each person's sealed prediction of the other | the predictor | Chris, scored post-reveal | Not revisable after reveal; not visible to the other pre-reveal |
| Each person's sealed *stated cue* | the speaker | Chris, to design the cue-stripping condition | Not authoritative that the stated cue is the operative one |
| Pass / confidence declaration | the person passing | Chris, under a pre-registered scoring rule | Cannot be reclassified as an error or a correct call after reveal |
| Discrimination thresholds | each, for self | Chris | Neither person for the other |
| A demurral ("this misses my experience") | the demurring person, **about themselves only** | Chris, to open a new round | Never against the other's score; never to characterise the other's experience |
| Spectra, illuminant, seals, seed, scores | Chris | Both, for audit | Carries no phenomenal content |

**Governing rule:** first-person authority covers *what I called it* and *that something was missed for me*. It does not reach *what you underwent* or *whether I scored correctly*.

---

## 3. The mapping: predicting one of Bob's distinctions at the price of one of Alice's

> **`[EXAMPLE — invented record]`** 36 matte swatches S01–S36, uniform sheen, blank backs, oranges→browns→olives, D65 booth, fixed surround, 60 s adaptation.
> Alice's paired-comparison sorting yields **12 cells** a1–a12 (3 swatches each), retest κ = .94. Her public names: *orange* = a1–a4, *brown* = a5–a8, *olive* = a9–a12.
> Bob's calls: **kell** = {a1, a2, a5, a6, a9, a10}; **mard** = {a3, a4, a7, a8, a11, a12}. Constant within every one of Alice's cells (36/36), retest κ = .91.

Let `f_A : S → {a1…a12}`, `f_B : S → {kell, mard}`. Define **`M : {a1…a12} → {kell, mard}`** by the table above, so that `f_B = M ∘ f_A` on the tested domain.

| Property | Content | What it does |
|---|---|---|
| **Well-defined** | `M` exists iff Alice's partition refines Bob's here | This is the empirical finding, not a stipulation — it is what "Alice can predict his choice in familiar lighting" amounts to |
| **Surjective** | Both names hit | Alice acquires the whole distinction, not a fragment |
| **Many-to-one** | \|M⁻¹(kell)\| = 6; no `g` with `f_A = g ∘ f_B` | "One direction only," at map level |
| **Erasure by design** | Within each of Bob's names: 2 orange, 2 brown, 2 olive cells | See below |

**The erasure, exactly.** Because each fibre is balanced across her public categories, `P(orange | kell) = P(orange | mard) = 1/3`, and likewise brown and olive. So **MI(Bob's name ; Alice's public name) = 0 bits exactly** under uniform sampling. For the fitted table, `H(B | A) = 0` and `H(A | B) = log₂6 ≈ 2.58` bits. Restricted to Bob's vocabulary, Alice's orange/brown/olive scheme is not blurred — it is annihilated.

> `[EXAMPLE — invented record]` Given only Bob's name and asked to recover the public name, Alice scores 4/12 = chance (1/3).

**Two honest qualifications.** (a) The entropy figures describe the *fitted table*; Bob's κ = .91 means his actual calls are not noiseless, so `H(B|A) = 0` is an idealisation of a near-deterministic relation. (b) **The erasure is in the output of `M`, not in Alice.** She does not lose or stop seeing the distinction; she declines to express it when speaking Bob's language. Any reading on which Alice "pays" by losing a capacity is a misreading of the construction.

---

## 4. The held-out comparison — Bob chooses, both predict, sealed order

**Sealing order (pre-registered):**

1. Alice's **rule** is sealed with Chris — in a phenomenal form and a Chris-checkable form — *before* the held-out set exists. Without this, "projectible" is unverifiable.
2. **Bob** selects the held-out items and certifies **reachability**: (i) physically constructible and presentable to both under the agreed illuminant; (ii) both will commit a call; (iii) Bob's call is stable on repetition; (iv) its relation to the trained domain is declared — *interpolation* or *projection*.
3. Chris randomises order and presentation; Bob does not handle the items at test.
4. Both seal, pre-reveal: **own calls**, **predictions of the other**, **confidence or a declared pass**, **stated cue**.
5. Reveal and score. Then **blind retest of Bob's own calls** among distractors; an item scores only if his re-call matches.

**Why Bob chooses:** it removes Alice's control over difficulty and kills the "she picked easy items" objection. **Its cost:** he could pick items where his own call is noise — hence step 5 — or items outside any domain a claim was made about — hence the reachability declaration.

**Scoring with passes (fixed in advance, not after).** Primary analysis: **passes count as errors** (conservative). Secondary: accuracy on committed items, with coverage reported. Criterion ≥ 11/12 primary, one-tailed binomial *p* = 13/4096 ≈ **.0032**; a clean 12/12 is *p* ≈ .00024.

### The matched reverse test — the part that actually carries the asymmetry claim

The forward task is **binary** (kell vs mard, chance .5). A reverse task in which Bob guesses Alice's **12-way cell** (chance 1/12) or her **3-way public name** (chance 1/3) is *not* matched and cannot ground an asymmetry claim.

The matched reverse test is **within-fibre and binary**: *shown only `kell` items, is this one Alice's orange or her olive?* Chance .5, same response space, same trial count — and it targets precisely the distinction `M` erases. It must follow **training exposure comparable to Alice's**.

**Powering a null.** To claim "Bob fails," pre-register an equivalence bound. At an observed 50%, you need ≈ **70 trials** to put the upper 95% bound below 60%, and ≈ **270 trials** to put it below 55%. Twelve trials bound nothing; the 95% CI on 6/12 runs roughly .21–.79.

---

## 5. Illustrative records — attributed, timestamped, never overwritten

> All records below are `[EXAMPLE — invented]`.

- **Bob, session 1:** "Kell is just a shade of orange, really."
- **Bob, session 3 — correction, logged separately, session 1 not overwritten:** "I withdraw that. Three things I call kell, Alice calls olive. Kell isn't a shade of anything she names."
- **Alice, session 4:** "I think I'm just reading the undertone."
- **Alice, session 6 — correction, pre-reveal:** "That was wrong for T07 — the undertone looked *mard* to me and I still said *kell*. I can't say why."
- **Alice, session 6, item T09, pre-reveal: PASS.** "I'd be guessing."
- **Held-out set T01–T12** (desaturated red-browns and khakis, declared a *projection*), Bob's blind retest: 12/12 stable.
- **Alice, unspeeded (session 5):** commits 12, correct 12 → *p* ≈ .00024.
- **Alice, speeded + cue-stripped (500 ms masked, session 6):** commits 11, one pass (T09), correct 11/11 committed → **primary score 11/12**, *p* ≈ .0032. Criterion met.
- **Bob predicting Alice's 3-way public name:** 9/12 (chance 4/12) → *p* ≈ **.004**. Above chance.
- **Bob predicting Alice's 12-way cell:** 3/12 (chance 1/12) → *p* ≈ .07. Not significant.
- **Matched within-fibre reverse test:** *not yet run.*

**Read the 9/12 correctly.** It is significantly above chance, so Bob is **not** globally unable to predict Alice — he sees the swatch, not just his own word. Whatever asymmetry exists is localised to the within-fibre discrimination, and that is exactly the test still outstanding. Treating the non-invertibility of `M` as if it had already settled this is the error the case is designed to expose.

**T07** is a live discrepancy between Alice's stated rule and her call and is owed an account; it shows a stated cue need not be the operative cue. **T09** is a pass, not an error, and is scored as pre-registered.

---

## 6. What a successful held-out comparison would establish — and would not

**Would establish, on the tested region only:**

1. Bob's calls are **rule-governed** — not noise, not post-hoc confabulation (blind retest).
2. Bob's partition is a **coarsening of Alice's measured partition** there; her space is at least as fine.
3. Alice holds a **projectible, perceptually-grounded** function from her own states onto his names — the rule, not the memorised extension (held-out region separates rule from lookup; speeded cue-stripping separates perception from deliberate inference).
4. The spaces are **alignable in one direction** over that region; every remapping of her cells that would break `M` there is excluded.

**Would not establish:** that Bob can never learn her distinction; that Alice has lost a distinction; that Bob's vocabulary exhausts his discrimination; that Alice's perceptual basis is Bob's; that speed proves perception rather than automatised inference; that Alice undergoes Bob's contrast; anything outside the tested stimuli and viewing conditions; **anything about the carrot**.

**Pre-registered informative failure:** if Alice passes on familiar items and fails on Bob's held-out ones, then no single function from her cells onto his names holds across the region — meaning Bob discriminates something she does not, and the asymmetry *reverses*.

---

## 7. Rival readings, and where a parting result exists

**Fork 1 — map-level vs person-level asymmetry. *A parting result is available.*** The matched, adequately powered within-fibre reverse test. If Bob reaches criterion after comparable training, the asymmetry is between vocabularies only. If he is bounded near chance, a person-level asymmetry is established *for this domain and this training regime* — still not a capacity claim.

**Fork 2 — operational (L1) vs acquaintance (L2) learning.**
- **L1:** Alice has learned the distinction iff she has a projectible, perceptually-based function delivering Bob's calls on comparisons Bob chose. There is nothing further to have.
- **L2:** Learning requires undergoing the contrast; a predictor, however good, is a surrogate.

***A parting result is available for a neighbouring fork, not for this one.*** The perceptual-learning battery — visual-search slope reduction for kell-among-mard, Stroop-style interference with her public naming, transfer of adaptation aftereffects across the boundary, unprompted spontaneous report (`[EXAMPLE]` Alice, session 8, unprompted: "They've split. It pops now.") — genuinely separates *Alice computes Bob's calls* from *a contrast is doing perceptual work for Alice*. Automatised inference does not reliably produce search-slope reduction or aftereffect transfer. But **it does not part L1 from L2**: L2 concedes that *a* contrast was acquired and denies it is *Bob's*. The battery measures that a contrast is perceptual; nothing in it measures whose.

**Fork 3 — structural sufficiency (S1) vs character beyond structure (S2).**
- **S1:** No phenomenal difference without structural-plus-functional difference.
- **S2:** Structure fixes relations, not relata; two rigid isomorphic spaces can differ in character.

***No parting result is available, and this is demonstrable rather than merely unachieved.*** S1 and S2 assign identical probabilities to every sealed call on every reachable comparison. The only candidate fork — structure matches yet behaviour diverges — is not clean, since by S1's own lights a behavioural divergence *is* a structural divergence. The question is open not because the protocol is underpowered but because the readings are empirically equivalent over the whole space of reachable comparisons.

---

## 8. What would be required to conclude the carrot looks the same to both

There are **two separate gaps**, and only one of them is closable.

**Gap A — domain transfer (closable in principle).** The protocol ran on matte swatches, blank-backed, fixed sheen, D65, fixed surround, 60 s adaptation. A carrot is glossy, textured, three-dimensional, usually under a different illuminant with a different surround and adaptation state. Nothing established on the swatch set transfers to it automatically. Closing this means re-running the protocol *on the carrot*, under controlled and matched conditions.

**Gap B — the inference from structure to character (not closable here).**

| # | Condition | Status |
|---|---|---|
| 1 | Same stimulus, illuminant, surround, geometry, adaptation | Reachable |
| 2 | Agreement in calls on the carrot | Reachable — and **necessary but nowhere near sufficient** |
| 3 | Matching JND/threshold structure in the carrot's neighbourhood | Reachable |
| 4 | Matching similarity structure: metric, unique hues, opponent axes, ordering | Reachable |
| 5 | **Rigidity** — the measured structure admits no non-trivial structure-preserving permutation | Reachable, with caveats below |
| 6 | Matching realizer (cone fundamentals, macular pigment, opponent weights, downstream profiles) | Approximately reachable; **required only on theories that demand it** — exact match is unobtainable |
| 7 | **Bridge principle:** same structure + same functional role + same realizer ⇒ same character | **Not measurable. A commitment, not a finding.** |

**Caveats on rigidity (condition 5).** Colour space really is asymmetric — unequal discriminable-step counts between unique hues, warm/cool asymmetries, lightness–hue entanglement — which is the strongest available anti-inversion argument. But: (a) rigidity excludes only permutations preserving *the structure you actually characterised*; adding or dropping relations changes the automorphism group; (b) a compensating distortion restoring structure after inversion is hard to exclude without exhaustive characterisation; (c) even a *unique* isomorphism fixes relational role, not intrinsic character — which is precisely why condition 7 is still needed.

So: **1–6 measured, 7 asserted.** Without 7 the conclusion is unavailable. Condition 7 is not a gap in the data; it is the entire content of the S1/S2 dispute.

The only route resembling direct comparison converts the interpersonal question into an intrapersonal one — one subject comparing two channels (one eye filtered, sequential adaptation, a hypothetical shared channel). `[EXAMPLE — illustrative strategy, not a record]` Even fully successful, that gives one subject a comparison of two of their *own* perspectives. It never gives Alice Bob.

---

## 9. If either says "this comparison misses my experience"

> `[EXAMPLE — invented records]`
> **Bob, session 7, post-reveal:** "She got them all, but she's not seeing what I'm seeing. Kell has a weight to it. She's reading a dullness."
> **Alice, session 7, post-reveal:** "Something's off from my side too: my 'dusty' is doing work his 'heavy' isn't. The comparison catches where we agree, not what we're each going on."

Both are **demurrals, not score disputes.** Neither contests Chris's tally. That is the shape of the residue.

**Protocol:**

- **Timestamp and attribute.** A **pre-reveal** demurral has full force; a **post-reveal** one is marked post-hoc and analysed separately. Both above are post-hoc and must be labelled so.
- **It narrows, it does not void.** The 11/12 stands for the boundary *as sampled*. It does not stand for whatever has now been named. State the narrowing in those words; never rescore retrospectively.
- **The demurrer owes a specification**, and the fork turns on which kind it is:
  - **(i) It implies a different call on some reachable comparison.** Testable: specify it *before* reveal, build it, seal both directions, run it. The earlier result remains valid for its original domain.
  - **(ii) It implies no different call on any reachable comparison, even in principle.** Then it is a **standing demurral**: logged permanently, marking exactly where S1 and S2 separate. S1 counts an in-principle-untestable residue as no residue; S2 counts it as the whole point.
- **Do not cap what may be *reported*.** Cap instead the number of **confirmatory** follow-up rounds; later proposals are run and labelled **exploratory**. If demurral is unlimited and confirmatory, the hypothesis becomes unfalsifiable — and *that is itself the finding*: you have arrived at the fork, not found an error.
- **No cross-adjudication.** Bob is authoritative that *he* finds something missed; not that Alice is not seeing it. Alice is authoritative about what she attended to; not that her cue fails to match his basis. This **symmetric lack of standing** is the structural reason the fork survives — not an accident of this protocol.

---

## 10. Receipts still owed

**Bob owes:** sealed held-out calls with selection rationale and reachability certification; the blind retest (supplied in the example); his **matched within-fibre reverse predictions after training comparable to Alice's**, with enough trials to support an equivalence bound; forced-choice threshold data on within-fibre pairs (the capacity claim is unpaid without it); and, after his session-7 demurral, a **named type-(i) comparison** or an on-record statement that none exists.

**Alice owes:** her rule, sealed before the held-out set was drawn; an account of **T07**, where stated rule and call came apart; the restricted-vocabulary erasure test; the perceptual-learning battery; and the same type-(i)-or-standing election.

**Chris owes:** spectrophotometry and illuminant calibration, seal timestamps, randomisation seed, the pre-registration document (including the pass rule and the equivalence bound), and — for the carrot — the **automorphism survey** of the shared similarity space on which condition 5 rests.

**Anyone claiming a genuine asymmetry of capacities owes:** the matched, powered reverse test. **Non-invertibility of `M` does not pay this receipt.**

**Jointly owed and unpayable by this protocol:** the bridge principle (§8, condition 7). The correct handling is for both parties to **sign that it is unpaid**, rather than letting a clean 12/12 stand in for it.

---

## 11. Exactly which questions stay open

Three tiers, kept distinct:

**Settled by a clean run.** `M` is a total, projectible, many-to-one surjection from Alice's measured cells onto Bob's names, holding on Bob-chosen held-out items under speeded, cue-stripped viewing — with `MI(Bob's name ; Alice's public name) = 0` bits, so the translation erases that distinction in its output.

**Open question A — empirically approachable.** *Can Bob learn the within-fibre distinction, given training comparable to Alice's and a matched binary task?* Not yet run; the one reverse result on record (9/12 on her public names, *p* ≈ .004) shows he is **not** globally blind to her partition. Until this is run and powered, the only established asymmetry is between vocabularies.

**Open question B — empirically approachable, narrowable, not closable by the scoreboard.** *Does Alice's "it pops now" report describe a newly acquired perceptual contrast, or a newly automatised inference?* The perceptual-learning battery narrows this substantially; it shows that *a* contrast is doing perceptual work, not that the contrast is Bob's.

**Open question C — the one that stays open no matter what.** Suppose every receipt above is paid: `M` verified as projectible on Bob-chosen held-out items under cue-stripped viewing; Bob bounded near chance on the matched reverse test; the two quality spaces measured isomorphic; the shared space measured rigid; realizers matched; and the whole protocol re-run on the carrot itself under matched conditions.

> **Does it follow that the quality Alice undergoes on the carrot is the quality Bob undergoes? Equivalently: is "no phenomenal difference without structural-plus-functional difference" true?**

No comparison in the protocol discriminates its truth from its falsity, because S1 and S2 assign identical probabilities to every sealed call on every reachable comparison. A clean pass settles the direction of the mapping, the exact price Alice pays in her own vocabulary, the projectibility of her rule, and — if the matched reverse test is run and powered — the localisation of the asymmetry. It leaves question C exactly where it started. The honest finding is to say so in those terms rather than let the scoreboard stand in for it.
<!-- end:round-73-fugu-answer -->
