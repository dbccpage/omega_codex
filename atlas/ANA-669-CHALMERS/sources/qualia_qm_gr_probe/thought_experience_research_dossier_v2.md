# From witnessed difference to thought and lived enactment

## Lived experience, shared presentations, and a minimal research programme

Completed research dossier for Jeremy Carroll · 20 November 2026

### Purpose and status

This document consolidates the supplied scenario review and Jeremy's subsequent corrections. It replaces the earlier treatment of his “adverbial qualia” as merely “sensing redly.” Here the intended distinction is between **qualitative appearing** and **lived enactment**: this green as it appears, and the standing, attending, judging, questioning, or answering through which an encounter is lived. These are two aspects to investigate, not two independent hidden variables supplied by definition.

The project starts from a chosen non-transfer axiom. It then asks what can be established about thought, reasoning, and learning through witnessed distinctions and their consequences. A named subject, a global state, a container of experiences, and a universal clock are not foundational premises. Local mathematical bookkeeping is permitted when explicitly declared.

The immediate deliverable is a focused question about what the formal account leaves unspecified, followed by a minimal construction or decisive obstruction suitable for a small Codex experiment. The primary query in section 10 precedes the narrower revision exercises: those exercises are not presumed to exhaust the target. The QM–GR–colour scenario remains a downstream application. The axiom, finite calculations, empirical hypotheses, and broader conjectures are kept distinct. No human experiment or new apparatus experiment has been performed. The finite Python checks in this dossier have been executed; the inspected Codex Lean source has not been compiled in this review.

## 1. The starting axiom

**NT — Non-transfer of lived occurrence. CHOSEN.**

> In every admitted act of reporting, remembering, modelling, translating, or agreeing, the presentation of an occurrence does not itself transfer that occurrence's lived appearing or enacting. Agreement between presentations does not, by itself, certify identity of their lived character. Composing such presentations does not supply that certification.

This is an axiom schema: apply it wherever an actual comparison or translation is admitted. It does not require a global set containing every possible experience or a witness outside all perspectives. Its scope is universal in that no class of participants, including machines or a person's own remembered past, receives an automatic exemption.

Examples motivate the choice without pretending to prove it:

- Agreement on the word GREEN does not itself certify identity of the green that appears.
- A present account of Jeremy in 1987 or 1999 does not reproduce that earlier lived occurrence by identifying it.
- Describing standing does not itself perform the standing being described.
- A system's human-like conversation does not, by itself, certify or disqualify an internal experiential life.

The imagined red/green inversion is an illustration of the identification problem, not a claim that every simple inversion preserves all human psychophysical relations. Calibration can constrain models while NT remains the declared limit on what agreement alone certifies.

The rule for inference is:

> From equality or agreement of records, infer the equivalences licensed for those records. Do not silently promote them into certified identity of lived occurrence.

The first-person motivation is the lived encounter itself: Jeremy's standing, seeing, and judging are his starting admission. The public calculus begins with offered witnesses and declared comparisons. It does not claim to derive that encounter from a report, or to certify its lived character to another party. No named owner or universal inventory of experiences is supplied by this admission.

NT is not the assertion that every mathematical map loses information. Identity maps and bijections can preserve their declared records exactly. The boundary concerns substituting a presentation for lived occurrence and certifying experiential identity from agreement. Nor does NT introduce a hidden “qualia bit,” a numerical residue, or a list of entities that possess experience.

The programme accepts this axiom and works forward. Its job is not to repeatedly demand that the axiom first be established by the very transfer it excludes.

## 2. What can still be known

Agreement remains substantial. Participants can establish a shared colour classification, check a spectral prediction, discover a mistranslation, revise a decision, and show that one retained presentation supports more questions than another. Those achievements need not certify identical experience to be useful or correct.

Three different residuals must remain separate:

| Residual | What is missing or unsettled | Appropriate response |
| --- | --- | --- |
| Task information | A retained presentation cannot answer a permitted query | Seek another witness, preserve a finer distinction, or change the query |
| Model identification | Several admitted models fit the available comparisons | Find a discriminating intervention or retain their equivalence on those terms |
| Non-transfer of lived occurrence | Shared presentation does not itself enact or certify the lived occurrence | Retain NT; additional agreement alone does not discharge it |

Only the first is automatically an information deficit. The second can persist after every currently available test. The third is the chosen boundary of this programme, not a defect to conceal in a fitted parameter.

“Fact” should therefore carry its comparison terms. A detector receipt, an appearance report, an agreement, and a justified forecast have different warrants. A participant's saying or retracting “green” is itself an occurrence in the evidence; it is not dismissed as meaningless because it is a report. Correctness still depends on the question being answered.

Operational participation can be investigated through a contribution that changes an admitted comparison or correction. Felt participation is covered by NT. A conversation can establish responsive roles and continuity of contributions without thereby certifying an enduring experiential subject behind either role. “We constitute the conversational role together” and “we create an experiencing subject” are different claims.

## 3. The actual Codex starting point

The following sources were inspected at commit `2d9e538604425a3b33457a32b17a4748a39a98b3` of `dbccpage/omega_codex`:

- [PrimitiveDifference.lean](https://github.com/dbccpage/omega_codex/blob/2d9e538604425a3b33457a32b17a4748a39a98b3/lean4/PrimitiveDifference.lean)
- [DER-01 manuscript](https://github.com/dbccpage/omega_codex/blob/2d9e538604425a3b33457a32b17a4748a39a98b3/dag/derivations/01_pregenesis/der_01_n03_n09_primitive_difference.md)
- [Symmetric difference without a preferred participant](https://github.com/dbccpage/omega_codex/blob/2d9e538604425a3b33457a32b17a4748a39a98b3/dag/derivations/01_pregenesis/der_01/evidence/symmetric_primitive_difference.md)

This is a concrete existing anchor, not a claim to have identified the final foundational primitive throughout the entire Codex. A subsequent trace also located the occurrence-first construction, which is closer to the requested beginning:

- [DER-333: one occurrence with unglued ends](https://github.com/dbccpage/omega_codex/blob/2d9e538604425a3b33457a32b17a4748a39a98b3/dag/derivations/06_wdp/notes/wdp_beginning.md)
- [WitnessedDifference/Beginning.lean](https://github.com/dbccpage/omega_codex/blob/2d9e538604425a3b33457a32b17a4748a39a98b3/lean4/WitnessedDifference/Beginning.lean)
- [The first mark and its admissions](https://github.com/dbccpage/omega_codex/blob/2d9e538604425a3b33457a32b17a4748a39a98b3/education/0_start_here/toys/01_the_first_mark.md)

DER-333 takes one supplied occurrence token and the unglued-ends representation of DER-331. It establishes initiality in a named class of pointed witnessed relations, support, and invariance under injective re-housing. It explicitly says that a token is a term of a supplied sort, not a claim that an occurrence happened or was witnessed. A next step is not forced. In the note's words: “No occurrence from inside. The token is supplied; nothing here produces one.” It also states: “No operational specification and no performed witnessing.”

These are declared boundaries of that construction, not defects in its proofs. They locate the present question precisely: what connects the formal role of occurrence or witness with enactment? The construction is not claimed to be an absolute minimum; its initiality is relative to its specified objects and maps. The exact phrase “nodeless edge” was not located, so the occurrence-first construction is identified by its actual source name.

The inspected module supplies:

```lean
def S2 (x y : Bool) : Prop := x ≠ y
def difference : Bool → Bool → Bool := Bool.xor
def reject (c : Bool → Bool) : Bool := decide (c false = c true)
```

Its `recordRefusal` writes the checked collapse result to a register. Its `static_relation_does_not_force_refusal` exhibits that the same static relation can coexist with an always-no-refusal policy. The companion document explicitly separates:

1. a supported relation;
2. an obstruction to identifying its distinguished positions;
3. an added detector and registered response.

The model also admits its host types, equality, relation, and evaluator. It does not claim that the static relation performs an act by itself. A concrete revision experiment can begin after registered refusal. The prior enquiry is broader: whether enactment, significance, or reflective self-identification requires a different bridge than another registered response.

## 4. The smallest next question

The leading enquiry is: **Have we described the products and constraints of distinguishing while leaving the activity that makes distinctions unaccounted for?** This is a question about explanatory scope, not a proof that formal explanation is impossible.

Three possible obligations should be compared rather than fused:

| Possible gap | Question |
| --- | --- |
| Enactment | What connects a formal occurrence or transition with something being performed? |
| Significance | Can a distinction change the conditions under which further distinguishing is possible, without an externally assigned reward or a pre-given beneficiary? |
| Reflective self-identification | Can a mark be used in identifying and revising an account of the very activity that produces or uses it? |

The strongest candidate proposed here is a relation between distinctions and the conditions enabling their continuation. It may provide a route to operational significance or agency; it does not automatically supply experiential life. A feedback regulator may already satisfy a weak version. The direction, normative criterion, access relation, and any continuity claim must be exposed.

The cave-drawing image motivates the third question: an activity can produce a mark that subsequently participates in how that activity is understood. The image is not evidence that cave art created experience, that an animal lacks subjectivity, or that naming a self establishes personal continuity. Immediate lived activity, reflective identification, and a narrative of past and future are separate targets.

It is also possible that the requested missing item is a relation between specification and realization, not another component in the specification. Saying that a description does not perform what it describes does not, by itself, establish a limit on explanation. The research task is to identify exactly which capacity or claim is undetermined and what could settle it.

The following narrow candidate remains useful as a test case, not an answer to the whole enquiry.

**CANDIDATE:** What additional structure would let a registered response be revised because its indicated warrant changes, rather than merely because another mark was copied?

Call this candidate role **witness-sensitive revision**. The name specifies a target for investigation; it is not a definition that makes every qualifying switch into human thought.

An initial test should distinguish:

| Role | Required comparison |
| --- | --- |
| Registration | Does an admitted result get recorded? |
| Responsiveness | Does a changed input change a response? |
| Witness-sensitive revision | Does a relevant warrant change alter the response, while an irrelevant copied mark does not? |
| Retention | Can the corrected distinction still be used through a specified later dependency? |
| Learning | Does a correction support improved performance on a declared new comparison? |
| Lived enactment | What is it like to be doing this? NT forbids certifying identity by report agreement alone. |

These roles need not be six mechanisms or six substances. The point is to stop a success at one level from silently certifying the next.

The question is deliberately small. A thermostat, lookup table, or finite transducer may satisfy a weak candidate. Such a countermodel tells us what has actually been captured. It is useful evidence for deciding whether the next term should concern warrant, retained correction, transfer, or something else.

## 5. A four-packet diagnostic

**CHOSEN FINITE TERMS.** Let a local experimental packet be `(x,z)`, where:

- `x` is an independently checked obstruction status of the presented candidate: `1` means obstruction, `0` means no obstruction;
- `z` is a carried refusal mark, which may be stale or mistaken;
- `f(x,z)` is the new binary verdict: `1` refuse, `0` continue.

These are analyst's labels for four admitted packet configurations. They are not a universe of hidden experiences. Calling `x` “checked” incurs a real obligation: identify the witness, candidate map, validation rule, and access to the check. If `x` is merely an unvalidated message, selecting it over `z` only selects one report over another.

The local rewrite menu contains:

```text
R(x,z) = (1-x,z)    replace the checked case; keep the carried mark
N(x,z) = (x,1-z)    change the carried mark; keep the checked case
```

`R` and `N` are admitted experimental comparisons. Their availability is not derived from primitive difference. They need not be read as consecutive instants on a global clock. The classification of `R` as relevant and `N` as irrelevant is also an explicit task term.

There are 16 binary policies on four packets. Impose the following conditions in order:

```text
Relevant change:       f(R(p)) = 1-f(p)
Irrelevant-mark change: f(N(p)) = f(p)
Licensed anchor:       f(0,0) = 0
```

**PROVED AND CHECKED:**

| Conditions | Surviving policies |
| --- | ---: |
| None | 16 |
| Relevant change | 4 |
| Relevant change and irrelevant-mark invariance | 2 |
| Those conditions plus the licensed anchor | 1 |

Proof: relevant-change sensitivity determines the two `x=1` outputs from the two freely chosen `x=0` outputs, leaving four policies. Invariance under changing `z` identifies the two free outputs, leaving `f=x` and `f=1-x`. The anchor selects `f=x`.

The selected verdict table is:

| Checked obstruction x | Carried mark z | Warranted verdict f | Blind flag copier z |
| ---: | ---: | ---: | ---: |
| 0 | 0 | 0 | 0 |
| 0 | 1 | 0 | 1 |
| 1 | 0 | 1 | 0 |
| 1 | 1 | 1 | 1 |

This establishes a specific distinction between following an independently checked obstruction and following a carried mark. Responsiveness plus invariance alone does not settle which orientation is licensed; the anchor matters.

It does **not** establish thought, learning, or lived experience. The selected function itself has a four-entry lookup implementation. NT remains unchanged whether the public function is implemented by a person, a circuit, or a table. This diagnostic is an exact guard against a premature definition of thought, not a claim of a new foundational Codex theorem.

## 6. Retention and learning: the next obligation

The four-packet test is a static capacity comparison. To investigate retention, one must supply a local link between a correction and a subsequent accessible presentation. “Subsequent” here means a declared dependency or composition, not a preinstalled universal time. To investigate learning, one must specify what performance changes on an additional comparison and what information remains available.

A useful minimal proposal would contain only:

1. one corrective receipt whose warrant can be checked;
2. one matched irrelevant receipt;
3. one new comparison where the correction can matter;
4. a stated access restriction that prevents simply rereading the answer;
5. a finite success criterion and a passing machine countermodel.

This is a research request, not yet a completed derivation of learning. A changed answer is insufficient: the input may simply have changed. A repeated correct answer is insufficient: a fixed lookup may supply it. Transfer must be defined on the admitted task family and compared under matched access terms.

“Reason” also needs a warrant relation: what makes one revision appropriate? That relation may be experimentally calibrated or formally specified. It must not appear for free inside the adjective “correct.” The primitive search should identify exactly which further term does work beyond the Codex's existing obstruction and response.

## 7. The existing presentation-memory result remains useful

The earlier eight-packet result is retained as a downstream benchmark. Let `(p,g,c)` encode preparation, gravitational-phase setting, and actuator-label mapping. Let `q=p xor g xor c` be the current recommendation.

Packets `000` and `110` both have `q=0`. Resetting `p:=0` leaves the first recommendation unchanged and changes the second. Thus the current answer alone cannot support both revised answers.

For exact deterministic retained records with no further source of information:

| Admitted questions and operations | Minimum distinguishable retained records |
| --- | ---: |
| Current recommendation | 2 |
| Current recommendation and reset of p | 4 |
| Current recommendation and independent reset of any coordinate | 8 |

For the four-record case, `(q,g xor c)` suffices. For the eight-record case, current parity plus the three single-coordinate-reset readouts recover all three bits. The bound includes arbitrary repeated resets because the stated encodings update under them. An external ledger or renewed query changes the access terms and can distribute the required information.

This is a recoverable task-information residual. It is not a measurement of the experiential residual in NT. Nor is its entire eight-case carrier asserted to be an ontic global state.

## 8. Preserve the QM–GR experiment as an application

The best combination remains the original Astra docking narrative, the stricter Astra quantitative calibration protocol, and the original Kimi controls. The later Kimi attachment is an unfinished draft. Its proposed surface/aperture colour modes and context-sensitive comparison gains do not capture Jeremy's intended lived standing and judging.

### 8.1 Three linked studies

**Presentation and transport.** Keep the two people together for ordinary conversation. Place the clocks or quantum memories on different controlled worldlines. Record emitted spectrum/code, received spectrum, private appearance match, inferred source code, and chosen action separately. Matching colour words is a public achievement with specified terms; it is not experiential identity.

**Joint forecast.** Supply complementary evidence about preparation and proper-time phase. Record private forecasts, questions, objections, revised warrants, agreement or explicit disagreement, and the final choice before the quantum outcome is available. Preserve an unrestricted-discussion arm separately from the strict binary-ballot arm; their decision-channel assumptions differ.

**Correction and transfer.** Introduce a checked correction after a matched conversational prefix. Compare a live partner, a fixed recording, an adaptive software partner, and a one-way accurate update channel. The last two controls prevent “human participation” from being defined as the sole route to success. Record each participant's authorization; a deadline fallback is not achieved consensus.

Standing, supported standing, and sitting can be experimental conditions. Record balance, effort, access, correction behavior, and first-person descriptions. Do not identify a posture measurement with the lived activity, or interpret altered posture as a direct measure of gravitational qualia. Vary active inspection, external-ledger access, and reciprocal correction to investigate embodied, enactive, extended, and social contributions.

### 8.2 Physical terms retained from the audit

For static Schwarzschild laboratories, `alpha(r)=sqrt(1-r_s/r)`. At `r_U=100r_s/19` and `r_L=16r_s/7`, the lapses are `9/10` and `3/4`, giving a lower-to-upper proper-time rate `5/6` and upward wavelength factor `6/5`. Hence 540 nm becomes 648 nm in this idealized arrangement. Both platforms require station keeping. This is a statement about transported spectra, not an automatic transformation of a decoded colour word or an identification of experienced hue.

For the stated single-excitation clock superposition, a calibrated readout can have:

```text
theta = phi + omega*(tau_A-tau_B) + theta_control
P(K=+1 | theta) = (1 + V*cos(theta))/2
```

Preparation, propagation, transport, local oscillators, and readout contributions belong in the calibration. Quantum-clock literature supplies possible mechanisms [1–4]. The experiment uses quantum theory on a classical spacetime; it does not derive quantum gravity. A programmed phase in a simulator is not a measurement of gravity.

For the strict circular-orbit example at `r_A=16m`, `r_B=8m`, `m=GM/c²`, use `d tau/dt=sqrt(1-3m/r)`. Both radii exceed the Schwarzschild ISCO `6m`. Its approximately `0.1108195120` differential rate and compensated decision contrast `2.351245674` belong to its specified phase and independently calibrated reporting model. Free dialogue does not automatically preserve that model. The raw apparatus test and the communicating human decision remain distinct.

### 8.3 One decision-linked conditional law

Let the balanced bits `p,g,c` specify preparation phase, calibrated proper-time phase, and final label exchange. Let `K` be the delayed apparatus sign and `J=(-1)^c K` the scored cradle sign. Assume:

```text
E[K | p,g,c] = v*(-1)^(p xor g),  v=V*cos(epsilon),  v>0
S = (-1)^(p xor g xor c)    ideal forecast sign
C = E[D*S]
```

If the committed decision `D` and outcome `K` are conditionally independent given the settings and controlled nuisance terms, then:

```text
P(D=J) = (1+v*C)/2.
```

This follows by averaging the identity `1[D=J]=(1+D*J)/2`: the success indicator equals one half of one plus the product of the chosen sign and realized target sign. Condition on the settings and use the calibrated mean of K.

For optimal-sign choice probability `r`, `C=2r-1`. The illustrative values `V=9/10`, `epsilon=0`, `r=9/10` give success `43/50`. Dephasing to `v=0` yields chance success even for a correct policy. An independent balanced input bit missing from every information channel likewise yields chance success. Varying visibility or phase across settings requires the setting-wise conditional formula, not one common product.

The binary phase table is classically simulable. Appropriate additional device measurements must establish nonclassicality. The test does not infer human experiential status from a Bell statistic or from successful joint prediction.

### 8.4 Errors excluded from the finished protocol

The reviewed drafts' following claims are not retained: spacelike separation erases outcomes; delayed choice rewrites an established record; singlet disagreement implies low fidelity; a massive observer occupies a null orbit; relative clock rates alone produce local urgency; interference selects a consciousness-collapse interpretation; a local marginal acquires a distant interferometer's coincidence fringe. The stricter Nemotron millisecond exchange is incompatible with its own separation, whose light-travel scale is about 296 seconds. Its timeout effect also survives replacement by classical bits. The strict DeepSeek contrast needs correction for report-cell prevalence and its changed-analyzer calculation.

## 9. Philosophical orientation

The non-transfer axiom is this programme's choice. It should not be attributed as a theorem proved by Chalmers. His 1995 paper distinguishes functional explanation from explaining experiential character and proposes further principles [5]. That is relevant background, not a requirement to settle his whole framework before studying reasoning.

Thompson's treatment of sensorimotor subjectivity addresses the relation between lived bodily activity and the organism described scientifically [6]. Zahavi distinguishes experiential content from its first-person mode of givenness, and interprets the latter as a minimal self rather than a separately existing owner [7]. His interpretation need not be imported into a project that is still investigating what subjecthood requires.

The practical vocabulary is therefore: **appearing, enacting, reporting, checking, revising, retaining, and learning**. Statements about these roles must identify whether they concern lived character, an admitted operation, or an observable report. “Nothing,” “everything,” and “the same self” are not primitive explanatory shortcuts. No appearance report is not the same proposition as no experience, and a unified reported field is not possession of all facts.

## 10. The primary query, then four small nudges

Supply this dossier once. Give **one prompt at a time**, preserving the reply for the next. Each reply should label claims ASSUMED, DEFINED, PROVED, CHECKED, CONJECTURE, or OWED. A negative result is acceptable. Every minimality claim needs a declared comparison class and size measure: states, table entries, operations, or admitted terms are different measures. Do not request an omnibus theory or another black-hole scenario during this stage.

### Primary query — What have we failed to specify?

> Read the pinned Codex sources in section 3, including DER-333's occurrence-first construction and PrimitiveDifference's registered refusal. Begin with what they actually establish. A formal witness is not automatically performed witnessing; the repository itself marks this boundary.
>
> Accept NT: reporting, remembering, modelling, and agreement do not themselves transfer lived occurrence or certify identical lived character.
>
> We can describe standing, judging, correcting, remembering, and drawing a self indefinitely. Have we described the products of distinguishing while leaving the activity that makes distinctions outside the account? What, if anything, have we failed to specify?
>
> Separate three possible gaps: **enactment**; **a distinction having consequences for the conditions of further distinguishing**; and **a mark being used to identify the activity that produces or uses it**. Do not assume these are the same gap or stages in a chronology.
>
> Test this candidate: consequences return through the relations enabling further distinctions, so preservation and failure have significance without an external evaluator. Does this earn anything beyond regulation? Where does its norm come from? Do not assume a pre-existing someone whose survival matters.
>
> Introduce no global state, background time, container of experiences, or persisting subject without declaring it as an additional term. Local composition and bookkeeping may be admitted explicitly. Do not infer an impossibility of explanation merely because a description does not enact its subject.
>
> Choose the **single strongest missing relation or mistaken demand**. Give one tiny construction or countermodel, every additional admission, and one precise result that would defeat your proposal. Declare a size measure before claiming minimality. If the existing structure underdetermines the answer, identify the exact bridge it leaves open; do not stop at saying “consciousness is mysterious.”
>
> Use the cave drawing only as an illustration. Do not assume art created selfhood or that an unreflective animal lacks experience. Label claims by status. Maximum 700 words. End with one next query of at most 60 words. Stop before QM and GR.

Run the following narrower nudges only if they address the obligation identified by that reply. Do not force a deeper problem into a flag-update task merely because the latter is easy to formalize.

### Nudge 1 — Immediately after registered refusal

> Accept NT as chosen. Begin with the pinned Codex detector and registered refusal in section 3; do not reinvent primitive difference. Propose ONE additional operation or relation that could distinguish revising a refusal for an indicated reason from copying its flag. Do not assume a subject, global time, or memory container. Name every imported equality and warrant test. Give one tiny supporting example and one counterexample. Do not define thought as whatever passes. Maximum 300 words. Stop before QM and GR.

### Nudge 2 — Find the smallest defeating mimic

> Attack the proposed addition using the four-packet audit in section 5. Construct a finite flag copier, lookup table, or transducer that passes its tests; declare a size measure before claiming minimality. State exactly which claim this defeats and which survives. Propose at most ONE additional comparison that could separate the mimic from the intended capacity. If the admitted comparisons cannot separate them, establish that limit. Do not infer either presence or absence of lived experience. Maximum 250 words, plus a small exact checker if needed.

### Nudge 3 — Retain one correction

> Add the least structure needed to retain and reuse one correction. Supply one checked corrective receipt, one matched irrelevant receipt, and one new comparison. Distinguish changed input, retained revision, and improved performance. Use a declared local dependency relation, not global time or a persisting subject by assumption. Give a finite success criterion and a mechanism that passes without resolving NT. State whether a fixed lookup remains sufficient. Maximum 350 words and one small table. No physics yet.

### Nudge 4 — What did the construction earn?

> Audit the surviving construction against both targets: qualitative appearing and lived standing/judging. Identify exactly what is established about registration, revision, retention, learning, and operational participation. Do not let successful prediction certify lived identity, and do not use NT to dismiss operational success. Name ONE remaining bridge obligation and the smallest comparison or theorem that could address it. If no public test under these terms can settle that obligation, state the limitation without inventing a hidden variable. Maximum 250 words.

The model's label or apparent sophistication is not evidence. Compare the replies by their explicit imports, countermodels, proof obligations, and usable next step. None of these prompts has been sent to an external model by this review.

## 11. Claim and term ledger

| Item | Status | Consequence or remaining term |
| --- | --- | --- |
| NT | CHOSEN AXIOM SCHEMA | Governs interpretation of reports and agreement |
| Appearance and lived enactment are distinct investigative targets | CHOSEN SCOPE | No independence of hidden variables assumed |
| Existing Codex distinguishes relation, obstruction, and registered response | SOURCE-VERIFIED | Lean source read; no new Lean build claimed |
| Static relation alone supplies thought | NOT ESTABLISHED | Existing response-policy countermodel already blocks the shortcut |
| Four-packet counts 16/4/2/1 | PROVED AND CHECKED | Finite policy family, rewrite menu, and anchor supplied |
| The selected policy establishes human thought | NOT ESTABLISHED | Four-entry lookup implements the same public function |
| Eight-packet memory counts 2/4/8 | PROVED AND CHECKED | Exact retained record; no fresh information |
| Conditional decision success law | PROVED AND CHECKED EXAMPLE | Specified physical channel and conditional independence |
| Revised judging primitive | CANDIDATE | One constructive addition and adversarial audit needed |
| Retained correction yields learning | OWED | Explicit transfer comparison and controls |
| Posture, active inquiry, or reciprocity improves the task | EMPIRICAL HYPOTHESIS | Controlled trials needed |
| A machine's experiential status follows from dialogue | NOT LICENSED BY NT | No assignment supplied by this protocol |
| QM, GR, and thought descend from one deeper theory | CONJECTURE | Explicit maps, preserved structure, and discriminating consequence |

The finite host, equality tests, obstruction checker, admissible rewrites, access restrictions, and licensed anchor are chosen terms. The finite consequences are forced under those terms. Physical realization, psychophysical calibration, transfer, subject continuity, and any broader explanatory connection remain owed where they are used.

NT alone fixes no public response policy. This is a useful limit: the axiom sets the interpretation boundary, while the next construction must earn the capacities of reasoning and learning.

## 12. Reproducible exact checks

The following standard-library Python checks the policy census, the missing-bit control, the illustrative decision law, and the retained-record counts. It does not test experience or human cognition.

```python
from fractions import Fraction as F
from itertools import product

packets = tuple(product((0, 1), repeat=2))
policies = tuple(product((0, 1), repeat=4))

def value(policy, packet):
    return policy[packets.index(packet)]

responsive = [f for f in policies if all(
    value(f, (1-x, z)) == 1-value(f, (x, z)) for x, z in packets)]
stable = [f for f in responsive if all(
    value(f, (x, 1-z)) == value(f, (x, z)) for x, z in packets)]
anchored = [f for f in stable if value(f, (0, 0)) == 0]
if (len(policies), len(responsive), len(stable), len(anchored)) != (16, 4, 2, 1):
    raise RuntimeError('Policy census failed')
if anchored != [(0, 0, 1, 1)]:
    raise RuntimeError('Wrong anchored policy')
copier = tuple(z for x, z in packets)
if copier in responsive:
    raise RuntimeError('Blind copier unexpectedly passed')

X = tuple(product((0, 1), repeat=3))
def q(x):
    return x[0] ^ x[1] ^ x[2]
def sign(b):
    return 1-2*b
def reset(x, i):
    y = list(x)
    y[i] = 0
    return tuple(y)

V, r = F(9, 10), F(9, 10)
accuracy = C = F(0)
for p, g, c in X:
    ideal = sign(p ^ g ^ c)
    for d in (-1, 1):
        pd = r if d == ideal else 1-r
        C += F(1, 8)*pd*d*ideal
        for k in (-1, 1):
            pk = (1+V*k*sign(p ^ g))/2
            if d == sign(c)*k:
                accuracy += F(1, 8)*pd*pk
if accuracy != F(43, 50) or accuracy != (1+V*C)/2:
    raise RuntimeError('Decision law failed')

for omitted in range(3):
    for outputs in product((-1, 1), repeat=4):
        acc = F(0)
        for x in X:
            seen = tuple(x[i] for i in range(3) if i != omitted)
            d = outputs[2*seen[0]+seen[1]]
            acc += F(1, 8)*(1+V*d*sign(q(x)))/2
        if acc != F(1, 2):
            raise RuntimeError('Missing-bit control failed')

counts = []
for menu, expected in [((), 2), ((0,), 4), ((0, 1, 2), 8)]:
    signatures = {tuple([q(x)]+[q(reset(x, i)) for i in menu]) for x in X}
    if len(signatures) != expected:
        raise RuntimeError('Retained-record count failed')
    counts.append(len(signatures))
print('Policy counts: 16, 4, 2, 1')
print('Decision success:', accuracy, '; policy correlation:', C)
print('Missing-bit controls: all passed')
print('Retained-record counts:', counts)
```

## References and source limits

The direct Codex sources are pinned in section 3. The following primary sources ground the physical mechanisms and philosophical context; none proves NT. Physics sources were consulted at abstract/publisher-summary level in the scenario review. The philosophical sources were consulted directly for the distinctions used here. This is not a full literature review.

1. Borregaard, J. & Pikovski, I. (2025). *Testing quantum theory on curved spacetime with quantum networks*. Physical Review Research 7, 023192. [Primary preprint](https://arxiv.org/abs/2406.19533).
2. Roura, A. (2020). *Gravitational Redshift in Quantum-Clock Interferometry*. Physical Review X 10, 021014. [Publisher](https://journals.aps.org/prx/abstract/10.1103/PhysRevX.10.021014).
3. Gündoğan, M., Barzel, R. & Rätzel, D. (2026). *Gravitational time dilation in quantum clock interferometry with entangled multi-photon states and quantum memories*. Quantum Science and Technology 11, 045047. [Primary preprint](https://arxiv.org/abs/2601.02470).
4. Zych, M., Costa, F., Pikovski, I. & Brukner, Č. (2011). *Quantum interferometric visibility as a witness of general relativistic proper time*. Nature Communications 2, 505. [Primary preprint](https://arxiv.org/abs/1105.4531).
5. Chalmers, D. (1995). *Facing Up to the Problem of Consciousness*. Journal of Consciousness Studies 2, 200–219. [Author's text](https://consc.net/papers/facing.html).
6. Thompson, E. (2005). *Sensorimotor subjectivity and the enactive approach to experience*. Phenomenology and the Cognitive Sciences 4, 407–427. [Author's manuscript](https://evanthompson.me/wp-content/uploads/2012/11/sensorimotor-subjectivity.pdf).
7. Zahavi, D. (2011). *The Experiential Self: Objections and Clarifications*. In *Self, No Self?*, pp. 56–78. [Author-hosted proof](https://cfs.ku.dk/staff/zahavi-publications/The_Experiential_Self_-_Zahavi.pdf).

Source provenance: the supplied compilation `Pasted text(5).txt`, the earlier two scenario attachments, the subsequent incomplete Kimi draft, and Jeremy's latest clarification. The early “sensing redly” framing is superseded. The finished task is a research dossier and a sequence of bounded probes; a primitive of lived experience has not been declared solved.
