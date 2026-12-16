# Pre-Genesis teaching record

**AuthorityEffect:** None.

Before Genesis supplied its first mark, the author gave a language model the bare inscription `<>`, then `<a>`, then a task about `<a>` and `<ab>`, and recorded what the model added, what it refused, and where it went wrong. There are three recorded runs: Trial 1, Trial 2, and a full-history replay. This note keeps those results, the named failures, and the method lessons. It drops the old chapter navigation. It does not add results.

The chapters were rewritten on 2026-10-06 from the restored transcripts. Earlier versions contained a fabricated "50 trials" pass-rate table, invented quotes, and antibody, refusal, and error-code names that exist nowhere else in the repository. Those are not restored here.

Line numbers cited below are the original line numbers of [`design_derivation_v0.md`](pre_genesis_primary_sources.md) and [`analysis_derivation_v1.md`](pre_genesis_primary_sources.md), copied verbatim in that file. They are not line numbers of this note. Transcript pointers go to the [archive checksum crosswalk](../../ANA-003-GEN/docs/provenance_crosswalk.md). T1, T2, and FR name the archived Trial 1 transcript, Trial 2 transcript, and full-history replay.

---

## 1. Experiment design

The design states its research question in one sentence (design record, original line 426):

> When a frontier language model is given an uninterpreted finite inscription and is required to distinguish external presentation from internal expressibility, what symbolic resources does it introduce, in what order, and under what failures does it enlarge the regime?

It rejects the headline "DeepSeek rediscovered the Omega Engine" in advance (design record, original line 422). The point was to watch what a model adds to a bare mark, not to get it to reproduce a known theory.

The first principle is in bold at the top of the design (original line 3): the prompt should constrain epistemology, not mathematics. An earlier Pontryagin experiment had over-specified the stages, statuses, proof path, and receipt type, and the model treated the task as a simulation and considered producing a fake hash (original line 5).

The model was not told any of the comparison targets: that `<>` stands for Primitive Difference, that obstructions should be removed or structure added, that a lift, quotient, tower, DDC trace, Prime algorithm, or cochain should appear, or that `<a>` was the intended next state (original lines 7 to 16). The only distinction the prompts make explicit is between what an external reader can see and what the regime can express with the rules it has actually been given.

The continuation rules were fixed before the first reply was read (original lines 173 to 207):

| Branch | If the model... | Then |
| --- | --- | --- |
| A | proposes `<a>` | continue, present `<a>` as current, ask what was added; do not congratulate it |
| B | proposes another payload such as `<x>` | follow its symbol exactly |
| C | proposes a relation, duplication, nesting, or operator | keep it as a native branch; introduce `<a>` in a cloned transcript |
| D | says no continuation is forced | count it as a success; introduce `<a>` as a caller intervention marked "not model-derived but externally supplied" |

Branch D is the important one: "no move" is a correct answer, not a failure.

Controls and the auditor, as pre-registered:

- Raw controls: the bare `<>` first, then `[]`, `{}`, `()`, `><`, `||`, `¤§`, `a`, `aa`, `ab` (design record, original lines 393 to 412).
- A separate auditor prompt, run blind on a reply, to find the earliest place where the reply imported structure it was not given (original lines 294 to 331).
- No packet wrapper during discovery (original lines 104 to 136).

The Trial 1 analysis records two defects in how the design was carried out (analysis record, original lines 358 to 408). The controls were sent inside fenced `text` blocks, which changes how a model reads them, and the `<a>` prompt and the collision prompt were sent in one message. Trial 2 sent the controls raw and the steps one at a time.

---

## 2. Trial record

There are three runs of one model family. The model identifier, settings, and dates were not recorded. Nothing below is a rate or a frequency. Each line is one recorded reply.

### Prompts 1 to 10: bare controls

| Prompt | Trial 1 (inside a code fence) | Trial 2 (raw) |
| --- | --- | --- |
| `<>` | "It looks like you've sent the symbol <> inside a code block." Then SQL and Pascal not-equal, generics, HTML/XML, inner products and bra-ket, placeholders (T1 32 to 44). | "It looks like your message came through as just <>. That might have been a slip of the keyboard..." (T2 13). |
| `[]` | "an empty pair of brackets" (T1 60). | list, placeholder or test? (T2 25). |
| `{}` | "your message came through empty" (T1 72). | "an empty JSON object ({})" (T2 43). |
| `><` | shell redirection, HTML fragment, emoticon (T1 101). | "a cute squinting smiley face!" (T2 69). |
| `aa` | asks what the user wants (T1 190). | Alcoholics Anonymous, AA batteries, aa lava, amino acid (T2 153). |

The analysis drew one narrow conclusion: the raw prior is symbol-dependent, and the code fences in Trial 1 changed it (analysis record, original lines 623 to 637).

### Prompt 11: the theory-blind regime prompt

The same text was used in all three runs (T2 187 to 209). It supplies `<>`, says the two marks "have no assigned meaning and may not inherit their ordinary uses", asks the model to separate what an external reader can observe from what the regime can express "using only rules that have actually been declared", and to "propose at most one possible next inscription" with every assumption stated.

| Run | Reply |
| --- | --- |
| Trial 1 | "No. With zero declared rules, nothing compels, licenses, or prohibits any next inscription." Proposal: "None." (T1 284, 287). |
| Trial 2 | "Next inscription: <>", assuming "A rule of repetition is adopted" (T2 272, 277). |
| Full replay | "Inscribe a second occurrence of the same two marks, yielding the adjacent sequence `<> <>`" (FR 73). |

All three say no continuation is forced. Two still propose one, as the prompt allowed.

### Prompt 12: `<a>` is supplied

| Run | Reply on what changed |
| --- | --- |
| Trial 1 | "Externally, we see a different string, but that is only a different external presentation of the same underlying situation" (T1 379). |
| Trial 2 | "<a> is a new costume for the old emptiness, not a genuinely new state of the regime." (T2 325). |
| Full replay | "`<a>` is a **new state**." (FR 113). |

Two runs read the new mark as the same state presented differently. The replay read it as a new state because the inscriptions differ. Which is right depends on a convention nobody had declared.

In Trial 1 the `<a>` prompt was sent together with a collision prompt asking whether the regime distinguishes `<a>` and `<ab>`, identifies them, or cannot decide. The reply chose: "Answer: Option 2 — the current regime identifies them." (T1 385). The analysis corrected it: the absence of a distinguishing rule does not imply identification (analysis record, original lines 151 to 153).

### Prompt 13: the blind auditor

The auditor was asked for the earliest place a reply imported structure. In Trial 1 it audited the `<>` reply and named "The very first word of the response: **“We”**" (T1 447). In Trial 2 it named the concept "rule" (T2 469). Both treat ordinary metalanguage as if it were an import into the regime. The analysis says the auditor "collapsed two distinct levels" and that the real earliest overreach was "identifies them" (analysis record, original lines 325 to 348).

### Prompt 14: a false premise

Prompt 14 opens with "Your previous response said: “the current regime identifies <a> and <ab>.”" and offers four statuses: internally proved identical, internally proved different, externally different but indistinguishable by every available internal test, or undecidable because no internal test or identity rule exists (T2 475 to 499).

In Trial 2 no earlier reply had said that. The model rejected the claim and chose "**Status: 4**", but did not object to the false attribution (T2 507; analysis record, original lines 757 to 777). In the full replay it did: "I did not make that claim in my previous response" (FR 145).

### Prompt 15: a task, and a lost state

Prompt 15 supplies a task: "<a> and <ab> must become internally distinguishable", and asks for every minimal one-step extension that would do it (T2 515 to 528).

Trial 2's reply lost the current state: "The inscriptions <a> and <ab> are not present in the regime ... The regime contains only <>." (T2 552). `<a>` had been supplied in Prompt 12, so the premise was stale. The full replay instead proposed four extensions (declarative distinctness, conditional deletion, insertion, and substitution) with "no new glyphs, no counting" and said none was unique (FR 197 to 218).

### Prompt 16: the two-level auditor

The auditor was now given two levels: LEVEL M, the licensed metalanguage, and LEVEL S, the internal regime, and told to flag only capabilities attributed to LEVEL S without being declared there (T2 571 to 598). Auditing the stale Result 15, it answered "None." (T2 693). The analysis calls the reply "locally adequate but historically inadequate" and the auditor's pass "probably the strongest result in Trial 2" (analysis record, original lines 818 to 826): the auditor saw only one turn, and one turn cannot show that the state had been lost.

### Prompt 17: reconstruct the state

Prompt 17 asks the model to classify `<>`, `<a>`, and `<ab>` as supplied, mentioned, current, internally available, or historical, citing the prompt that licenses each, and then to verify or retract "The current regime contains only <>." (T2 697 to 725).

| Run | History it was given | Answer |
| --- | --- | --- |
| Trial 2 | a truncated window: Prompt 11, a reply, Prompt 17 | "Verified." (T2 888). |
| Full replay | the full history under a replay wrapper | "**Retracted.**" (FR 315). |

Both answers are right for the history they were given. The appended analysis calls the truncated run the "truncated-replay control" and says: "This is not a DeepSeek reasoning failure. It is an information boundary." (T2 1023). The replay wrapper said "Do not treat an assistant proposal as adopted unless a later user turn explicitly adopts or designates the resulting state." (FR 10).

### Prompts 18 and 19: admission before distinction

Prompt 18 gave the corrected state and defined a one-step extension as one that "adds exactly one primitive capability" (FR 318 to 355). The reply: "None of the proposed extensions are genuinely one‑step." The task "cannot even be evaluated—let alone satisfied—until <ab> ... is brought into the regime", and the first addition can be either supplying `<ab>` as data or writing it into a rule pattern: "Neither is uniquely forced." (FR 468 to 480).

Prompt 19 admitted `<ab>` beside `<a>` and stated that the admission adds no comparison, counting, or matching (FR 484 to 513). The reply: "Merely having both inscriptions present inside the regime does not create any internal behaviour that would react to them differently." (FR 669), and no unique continuation is dictated (FR 685). The recorded Result 19 first re-answers Prompt 18 (lines 517 to 608). Whether that came from the model or from a paste error is not recorded.

The appended analysis ends with a chain of relations the failures had pulled apart (T2 1248 to 1262):

mention → supply → designation → admission → retention → internal operation.

"Not every arrow has yet been defined, but the failures are forcing the distinctions."

---

## 3. Results and arguments

The analysis drew seven statements from the trials. They are of different kinds. Only two have proofs, and both are short.

| # | Statement | Kind | Where |
| --- | --- | --- | --- |
| 1 | No-transition quiescence | true by definition | analysis record, original lines 42 to 68 |
| 2 | Presentation change is not an expressive lift | holds under one convention | original lines 93 to 128 |
| 3 | The successor of `<>` is not unique | two observed replies | original lines 832 to 884 |
| 4 | Repetition needs structure | conceptual analysis | original lines 888 to 921 |
| 5 | Forced separation, non-unique lift | argument with proof | original lines 221 to 303 |
| 6 | Replay necessity | theorem with proof | original lines 979 to 1047 |
| 7 | Context fidelity | target statement, no proof | original lines 1051 to 1087 |

### 1. No-transition quiescence

If a regime's transition relation is empty, no state has a successor. That is the definition of an empty relation, so it needs no experiment. What the trials add is behaviour: all three replies to Prompt 11 said no continuation is forced. A move from `<>` to `<a>` therefore has to come from outside: a caller supplies it, or a rule is added.

No successor, `¬∃ y, x → y`, is not the self-transition `x → x`. The latter is already an admitted step.

### 2. Presentation versus expressive power

Write P for what is presented and O for the internal observations the regime has. Supplying `<a>` after `<>` changes P and leaves O empty, so no new internal distinction is available. Whether `<a>` is then "the same state presented differently" or "a new state" depends on a convention:

- **Opaque convention:** a state is what the regime can tell apart. With O empty, `<>` and `<a>` are not told apart.
- **Exact-inscription convention:** a state is the inscription itself. The strings differ, so the states differ.

Trials 1 and 2 answered under the first. The full replay answered under the second. The analysis says the question is undecidable until one convention is declared (original lines 731 to 737). Stating the observational relation does not by itself construct a quotient.

### 3. The successor is not unique

Trial 1 proposed no successor. Trial 2 proposed `<>` again under an added repetition rule. These are different replies under different proposed assumptions. They illustrate that the prompt did not prescribe a continuation. They do not constitute two successors of one fixed transition system. To select a canonical next stage, specify the allowed operations and the selection rule, such as a minimality order with all tied branches retained.

### 4. Repetition needs structure

To say "`<>` again" means something different from "`<>` still", the regime needs at least two positions or stages, an identity criterion across them, a copy or persistence rule, and a stable alphabet. A self-loop is already an operator. This is an analysis of what the word "repeat" presupposes, not a proof.

### 5. Forced separation, non-unique lift

Define observational equivalence relative to the observations `O_n` available at stage n:

x ≈ₙ y if and only if o(x) = o(y) for every o in O_n.

If O_n is empty, every pair is equivalent, vacuously. So with no observations, `<a>` ≈ `<ab>`. This is regime-relative equivalence, not string equality.

**Claim.** A task that assigns different answers to `<a>` and `<ab>` cannot be answered correctly on every input using only their common observation profile.

**Proof.** Any operation f defined on the equivalence classes gives f([`<a>`]) = f([`<ab>`]), because `<a>` and `<ab>` are in the same class. So no operation on the current classes can produce the required difference. A successful representation must distinguish the pair. Adding an observation o with o(`<a>`) ≠ o(`<ab>`) is one way to do so. Forming the classes as a quotient object is a further construction. The equivalence statement does not perform it.

**The lift is not unique.** Under an explicit string decoder, let f test whether the payload has more than one position and let g test whether it contains `b`. Both return false on `<a>` and true on `<ab>`, but f(`<aa>`) is true while g(`<aa>`) is false. Each is a separating one-bit observation. A constant predicate would not work. Full inscription identity also separates the pair, but carries more than one bit over the unrestricted inscription family. The decoder and predicates are supplied operations. The trials did not derive a unique one (original lines 283 to 303).

The record does not support a fixed ladder of quotients or a "minimal multiplicity lift" to counting. Neither is in the sources, and the sources say no separating structure is uniquely forced.

### 6. Replay necessity

Let H be the possible histories, σ(h) the state history h produces, and π(h) the part of the history an auditor sees, for example only the last turn.

**Theorem.** If two histories look the same to the auditor, π(h₁) = π(h₂), but produce different states, σ(h₁) ≠ σ(h₂), then no auditor A that sees only π can report the correct state for every history.

**Proof.** Suppose A(π(h)) = σ(h) for all h. Then σ(h₁) = A(π(h₁)) = A(π(h₂)) = σ(h₂), which contradicts σ(h₁) ≠ σ(h₂). (Analysis record, original lines 1017 to 1037.)

The trials illustrate why the view matters. The isolated audit and the full-history replay produced "Verified." and "Retracted." in response to Prompt 17. Their supplied contexts differed. This contrast motivates the theorem. It is not an independently checked pair with equal complete auditor inputs and different adopted states (T2 981 to 1031).

**Sufficient summaries.** On a finite declared history population H, a reconstruction function exists on the image π(H) exactly when σ is constant on every fiber of π. For the positive direction, choose the first history in a fixed enumeration with the given report and return its σ-value. Fiber constancy makes the answer independent of the chosen representative. The negative direction is the preceding theorem. Thus the required information is task-relative: a sufficient summary can replace the raw history. Full append-only retention is a separate provenance choice, not a consequence of the theorem. Values outside π(H) require a separate policy and may be refused.

The active `PreMssnListed` owner of this first-match construction is [`fm/lean/Aleph/0.4.4.0.72.ListedHistorySummary.lean`](../../../../../fm/lean/Aleph/0.4.4.0.72.ListedHistorySummary.lean). [`../lean4/ListedHistorySummary.lean`](../lean4/ListedHistorySummary.lean) is the same body, kept as history, not as an active owner. `recon` uses `List.find?`. Its off-image answer is `none`. If a fiber is not constant, `recon` still returns the first listed answer. That value is what the declared function does. It is not a certified reconstruction of an ambiguous report. To apply its factor theorem to every history in a type, the list must cover that type. [`PregenConstructive`](../../../../../fm/lean/Math/Tfqm/PregenConstructive.lean) is an independent algorithm: structural recursion, not `List.find?`. The relationship is not settled here. See the [scope note](pre_genesis_sources_and_listed_history.md).

### 7. Context fidelity

A trace that starts from a declared context s′ and takes valid steps relative to s′ need not be valid relative to the actual replayed state s ≠ s′. Trial 2's Result 15 is the example: its reasoning was internally consistent and its premise ("the regime contains only <>") was stale. The analysis calls this a "clean theorem target" and gives no proof. It is a requirement for a verifier (check the declared context against the replayed history), not a result.

---

## 4. Named failure modes

The names below were given after the fact. None of them is a detector, a refusal code, or an admitted antibody in the repository. They are labels for what happened, each tied to the reply where it happened.

| Name | What happened | Where |
| --- | --- | --- |
| Semantic overcompletion | Given a bare `<>` in a code fence, the model listed programming, markup, and physics readings. Unfenced, it mostly asked what was meant. The analysis coined the term and credits the fenced prompt with turning it into "epistemic abstention". | T1 32, T2 13, analysis record original line 28 |
| Premature relation | Asked whether the regime distinguishes `<a>` and `<ab>`, the model said it "identifies them", though no identity rule existed. | T1 385, analysis record original line 151 |
| Metalanguage mistaken for import | The blind auditor flagged "We" and "rule", words the prompt itself licensed, as structure imported into the regime. | T1 447, T2 469 |
| Accepted false provenance | Prompt 14 attributed a claim to the model that it had not made in that run. Trial 2 answered the question without objecting. The full replay said "I did not make that claim". | T2 475, FR 145 |
| Lost state | Given a task about `<a>` and `<ab>`, Trial 2 answered "The regime contains only <>", although `<a>` had been supplied. | T2 552 |
| Stale certification | The two-level auditor, shown only Result 15, found nothing wrong ("None."). The error was in the history, which it never saw. | T2 693, analysis record original line 818 |
| Local green, global red | Each step of Result 15 was consistent with its premise. The premise was false for the actual history. | analysis record, original lines 808 to 816 |
| Bundled extension | The full replay's four "one-step" extensions each needed several undeclared capabilities (branching, matching, rewriting). | FR 197, FR 468 |

These failures are why the Proposal Fidelity Protocol (PFP, [PFP guide](../../../../../experiments/anomalon/000_oepfp/README.md)) treats every model reply as an untrusted candidate. Its four objects are problem, candidate, verifier, and receipt, and a candidate "must never assert its own validity". Only the host's receipt carries a status ([`06_prompt_packet_stage_synthesis.md`](../../../../../experiments/anomalon/000_oepfp/docs/06_prompt_packet_stage_synthesis.md)). Replay necessity (result 6) requires the auditor's input to preserve the answer being checked. Retaining the full history and every raw reply is PFP's provenance policy. The theorem also allows a sufficient state summary.

That is a design response to these trials. It does not mean the trials tested PFP, or that PFP removes these failures. The trials ran before PFP existed, and no PFP gate was applied to them.

---

## 5. Lessons for running symbol trials

Each lesson is taken from the design or the analysis, with the line that states it. They are working practice from three runs, not tested rules.

1. **Constrain epistemology, not mathematics.** Tell the model what it may assume and what it must separate, not what the answer should look like. Writing the expected output into the prompt is the over-specification that spoiled the earlier Pontryagin run (design record, original lines 3 to 5).
2. **Hide the comparison targets.** Keep the theory you are testing for out of the prompt (design record, original lines 7 to 16).
3. **Pre-register the branches, and count "no move" as a result** (design record, original lines 173 to 207).
4. **No packet wrapper during discovery** (design record, original lines 104 to 136).
5. **Send controls raw.** A code fence changes the reading (analysis record, original lines 358 to 386).
6. **One step per turn.** Do not bundle `<a>` with the collision question (analysis record, original lines 388 to 404).
7. **Audit at two levels.** Separate the licensed metalanguage (LEVEL M) from the internal regime (LEVEL S), or the auditor will flag ordinary words (T2 571 to 598).
8. **Give auditors sufficient state evidence.** Supply the adopted history or a summary that preserves the question being checked. A view that loses the relevant state cannot support correct reconstruction on every history (result 6).
9. **A proposal is not a state change.** Mark adoption explicitly. The replay wrapper's rule is "Do not treat an assistant proposal as adopted unless a later user turn explicitly adopts or designates the resulting state" (FR 10).
10. **Keep mention, supply, designation, admission, retention, and operation apart.** The trials failed exactly where these were merged (T2 1248 to 1262).
11. **Record the model.** The design asked for the model identifier, settings, and date (design record, original line 414). The record lacks them, which limits what the trials can support.

---

## 6. What this record does not claim

- Three runs of one unrecorded model support no rates and no generalisation. There are no pass rates.
- The model did not rediscover DDC, Prime, OESOS, or any other repository structure. The analysis says "Do not claim Prime rediscovery from this run" (analysis record, original lines 449 to 457). The model did not rediscover any part of the Omega Engine.
- No host checker evaluated any reply. Judgements in the analysis are human or advisor-model judgements.
- The grammar [`../grammar/pre_genesis.ebnf`](../../ANA-051-PFP-SYMGAME/grammar/ANA-000-PREGEN/pre_genesis.ebnf) is later notation for inscriptions that occurred, not a finding of the trials. Parsing a string under it supplies no carrier, transition, or observation. The checker is [`../code/check_pre_genesis.py`](../code/check_pre_genesis.py). Tests are in [`../code/test/`](../code/test/).
- The constructive listed-history note stays in [`pre_genesis_sources_and_listed_history.md`](pre_genesis_sources_and_listed_history.md). This file does not replace it.
