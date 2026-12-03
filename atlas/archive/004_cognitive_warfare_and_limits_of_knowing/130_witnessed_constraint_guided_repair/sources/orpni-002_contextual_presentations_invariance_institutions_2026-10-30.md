# ORPNI-002 — Contextual Presentations, Scientific Invariance, and Institutional Knowledge

**Date:** 2026-10-30  
**Programme:** Omega Engine / Witnessed Difference Programme (WDP) / Projection–Obstruction (PO) / Local Green, Global Red (LGGR) / observer completion / institutions that can know  
**Document kind:** Research discussion archive, mathematical working notes, evidence ledger, and future-review agenda  
**Companion:** `observer_relative_presentation_nonidentifiability_2026-10-30.md` (ORPNI-001, already in the Library under `/Omega Engine/`)  
**Research status:** Empirical observation reported by one user; elementary finite logical consequences; candidate extensions and philosophical interpretations not established. No assertion of mathematical novelty or of knowledge of DOWN's backend.

## 0. Scope, custody, and interpretive rule

This document extracts the **presentation, observation, witness, identifiability, scientific invariance, epistemology, and institutional/economic reasoning** developed in the conversation on 2026-10-30. Dating-app specifics are retained only when they establish the experiment, highlight a logical error, or supply an example of invalid inference. The document is not a transcript, independent validation, diagnosis of particular people, or a product-engineering audit.

**Custody rule:** Separate (a) verbatim user-reported interaction, (b) derived mathematical claims with explicit assumptions, (c) causal hypotheses, (d) normative product judgments, and (e) research conjectures. A sentence spoken in a discussion is evidence that the sentence was proposed, *not* evidence of its external referent.

The underlying conversation contains evolving ideas and corrections. Later, narrower claims supersede earlier overstatements. For example, two **sampled** presentations do not prove a family contains only two possibilities; altering one's settings does not prove another person's settings changed; a finite proof is not a novel theorem merely because it is formalized.

### Status legend

- **OBS (reported):** Participant reported a directly perceived UI event. Independent repeat/receipt is missing.
- **DEF:** Mathematical definition or modeling convention. It is neither an empirical discovery nor automatically an adequate model.
- **DERIVED:** Logical result within explicitly stated assumptions; proof can be checked separately.
- **HYP:** Empirical or explanatory hypothesis needing discrimination against alternatives.
- **OPEN:** Research problem, not yet established.
- **PHIL:** Interpretive or philosophical thesis.
- **NORM:** Product or institutional design recommendation, not a discovered fact.

## 1. The initiating DOWN experiment: precisely what was reported

### 1.1 Reported sequence [OBS]

The user described browsing DOWN with a `Group Play` option:

1. Group Play enabled: profiles displayed group-play labels, including `Has Male Partner`, even where other fields might read `Single` or mention a relationship change.
2. Group Play disabled by the viewer: other people's group-play preference fields ceased to be displayed.
3. The user concluded that *his* selection affects the presentation of *other people's* stated attributes.

An important progression in the conversation was **first observing apparently ubiquitous Group Play labels**, then performing the toggle and noticing those labels disappear. The first observation by itself could reflect a different set of selected profiles, a matching filter, or a presentation mode. The second is stronger evidence for conditional field visibility, but it still needs a same-profile, same-session controlled replay.

### 1.2 What the report does *not* prove

- It does **not** prove the other people changed their preferences or accounts.
- It does **not** prove that a fixed target profile remained constant throughout each comparison unless target identity and timestamps were recorded.
- It does **not** establish how or whether a different user sees the first user's profile.
- It does **not** establish all users, all profiles, or all app versions behave identically.
- It does **not** establish why the UI was designed this way or whether the intended product contract promises static fields.
- It does **not** make `Single` and `Has Male Partner` logically contradictory: they can refer to different relationship scopes, though their precise app meanings require confirmation.

### 1.3 Unresolved alternative models [HYP]

| Model | Potential mechanism | What would discriminate it? |
| --- | --- | --- |
| H1 | The viewer's toggle changes which *profiles* are selected | Record stable target IDs across modes; compare returned cohorts. |
| H2 | Toggle changes which *fields* are rendered on an unchanged profile | Compare the same target under ON/OFF/ON with consistent field values. |
| H3 | Toggle changes access/permission/visibility policy | Compare UI and authorized API behavior if lawful and permitted; inspect product specification. |
| H4 | Cache, app version, latency, or concurrent edits create apparent change | Repeat rapidly and across sessions; timestamp, version, and network/cache state. |
| H5 | A mixture of the above | Factorially vary selection, target, and app context. |

**Core observation:** A variable in the viewer's context covaries with fields visible about another account. **Causal attribution** to the toggle itself demands controls.

## 2. Formal object: observer-relative presentations

### 2.1 Typed minimal presentation schema [DEF]

Use observers `J` (Jeremy) and `S` (Samantha), mnemonic names only. Their direction of observation must remain typed:

- `C_J`, `C_S`: presentation contexts/settings available to each observer.
- `Y_{S|J}`: outputs that present S *to* J.
- `Y_{J|S}`: outputs that present J *to* S.
- `P_{S|J}(c_J; u)` and `P_{J|S}(c_S; v)`: outputs of observation/presentation procedures. The nuisance inputs `u,v` may include target account state, app state, time, permissions, caching, and experiment conditions.

The notation is deliberately **presentation-relative** rather than asserting independently known underlying objects. If a particular implementation model adds latent account-state spaces `X_J`, `X_S`, it must say so as an additional model assumption, not smuggle these spaces into the experimental evidence.

With two *sampled* viewer contexts, `c_J^0` (on) and `c_J^1` (off), observations are:

```text
y_0 = P_{S|J}(c_J^0; u_0)
y_1 = P_{S|J}(c_J^1; u_1)
```

The report includes a distinguishable change in visibility. Since `u_0` and `u_1` were not fully controlled, the strongest immediate result is `y_0 != y_1` at the observed field. To claim `P_{S|J}(c_J^0;u) != P_{S|J}(c_J^1;u)` for the **same fixed** `u`, produce a controlled replay.

### 2.2 The user's two-family insight [DEF / correction]

The discussion proposed a presentation family for J and another for S, each initially described as containing “two and only two” nonidentical presentations. Corrected construction:

```text
F_{S|J}^{sample} := { y_0, y_1 }     (two recorded/sampled presentations)
F_{J|S}^{sample} := unknown          (no S-side evidence supplied)
```

These are **not** an enumeration of all possible presentations of either person, and `F_{S|J}^{sample}` is a family of *views of S received by J*, not a family of presentations witnessed by S. Likewise, J's own two local setting screens and J's views of S should not be conflated.

The user asked whether Samantha sees `P_J`, `P'_J`, some `P''_J`, or something else. **Answer:** A J-side transcript alone does not select any S-side output. No symmetry or reciprocity has been witnessed.

### 2.3 Witnessed difference and irreflexivity [DEF]

For a specified witness/comparison procedure `w`, let `D_w(y,z)` mean `w` distinguishes `y` from `z`. If `D_w` is the strict, fixed-procedure notion of distinguishability:

```text
for all y:  not D_w(y,y)                  (irreflexive)
D_w(y_0,y_1)                           (reported visible-field difference)
```

The user briefly questioned whether distinguishable presentations defeat irreflexivity. They do not: irreflexivity concerns comparing **an item with itself**, whereas the positive witnessed relation is between two different presentations. Nevertheless, the chosen comparator, resolution, and context must be fixed. Not all general notions of observational differentiation are automatically irreflexive without a definition.

### 2.4 Representation and transition are not the same claim

Write a local context transition `T_J:c_J^0 -> c_J^1` (the user switched a setting). It may have caused a change in visible `P_{S|J}`; the observation is the before/after difference, not evidence of a global map acting on Samantha's own preferences. The statement “when Jeremy changes, Samantha changes” must be replaced with “Jeremy observed a different presentation of Samantha after changing his viewer context.”

## 3. Finite observer-relative non-identifiability

### 3.1 Model class and evidence [DEF]

Let `E_J` denote J's finite observation transcript, including the two viewer contexts and observed outputs. Let `M(E_J)` contain admissible models consistent with that transcript. Fix a reverse-view query `q` such as “what does S see about J in a specified S context?” and a common output type `Y_{J|S}`.

For a model `M`, write `O^M_{S <- J}(q)` for the answer to that reverse-view query. Define the *compatible-output set*:

```text
R_{S <- J}(E_J;q) := { O^M_{S <- J}(q) : M in M(E_J) }
```

This is a set-valued epistemic residual; no cohomological or physical claim follows merely from its existence.

### 3.2 Tiny countermodel [DERIVED]

Fix in both models J's forward transcript:

```text
J context 0 -> S's group field VISIBLE
J context 1 -> S's group field HIDDEN
```

Let the reverse S-side output type be `{u,v}`. Model `M0` gives S the view `u` in both conditions. Model `M1` gives S `u` in the first and `v` in the second. Both satisfy the **same** `E_J`, while disagreeing about reverse-view behavior. Thus J's evidence cannot uniquely identify S's view *without an additional coupling constraint or S-side receipt*.

This is an elementary finite underdetermination argument, not proof of universal impossibility, nor a discovery of what DOWN internally does.

### 3.3 Candidate observer-completion problem [OPEN]

Choose:

- a class of permitted additional witnesses or receipts `W`;
- an observational-equivalence relation `~` on reverse outputs;
- an explicit cost `cost(W)` (queries, account access, time, privacy, computation, etc.);
- the exact reverse-view query `q` and admitted model class.

Ask for:

```text
W* in argmin_W cost(W)
subject to | R_{S <- J}(E_J union W;q) / ~ | = 1
```

If no admissible witness family can make the quotient singleton, show that **relative impossibility** rather than claiming metaphysical unknowability. For two specified finite alternatives, a distinguishing binary receipt may suffice. General lower bounds, minimal receipts, and observer-completion criteria remain open.

## 4. Scientific inquiry: invariance, distinguishability, and interventions

### 4.1 The user's proposed insight [HYP/PHIL]

The user suggested that scientific inquiry seeks what remains stable no matter how observers change their own presentations or settings; the DOWN toggle is a small example motivating controlled interventions. The discussion then refined the thesis:

**It is not necessarily the raw output that remains unchanged; it can be a common relation recoverable from different outputs.**

### 4.2 Calibrated invariance [DEF]

Let `I` be a specified family of observers, `C_i` tested contexts for observer `i`, and `P_{x|i}(c)` the view of subject `x` obtained by `i` in context `c`. Calibrated extraction maps `Q_i` may target a common comparison space `Z`.

A candidate relation `r(x,c)` is empirically supported as stable across a **tested domain** when:

```text
Q_i(P_{x|i}(c)) = r(x,c)
```

for the specified and tested `i,c`, with known calibration and acceptable uncertainty. A stronger invariant under a controlled transformation `tau` would satisfy a stated compatibility condition, possibly involving transformed labels or coordinates:

```text
Q_j(P_{x|j}(tau(c))) = T_tau(Q_i(P_{x|i}(c)))
```

where `T_tau` is the explicitly given correspondence on extracted outcomes. This accommodates **covariance/equivariance**, not merely literal equality. If the claim is strict invariance, require `T_tau = identity`.

**Quantifier discipline:** Finite observations support results only over observed/tested contexts unless justified extension assumptions are supplied. “No matter how anyone changes anything” is an unbounded universal claim and is *not* established by a few toggles.

### 4.3 Why invariance alone is inadequate [DERIVED]

The constant map `Q_i(P)=0` is perfectly invariant but destroys all differences. Therefore repeatability alone is insufficient for informative scientific knowledge. Add at least:

1. **Controlled stability** under specified transformations.
2. **Discrimination:** measurements or predictions separate specified competing models where the task requires separation.
3. **Receipt/provenance:** explicit experimental domain, method, calibration, and recorded deviations.
4. **Falsifiability within the model class:** identify outcomes which would refute the proposed relation or necessitate a revised family of models.

This is an operational research program; it is not a proof that the classical notion of truth is wrong.

### 4.4 Controlled DOWN replay as an actual scientific experiment [OPEN]

- Compare one stable target account under a randomized or counterbalanced `ON -> OFF -> ON` (and later `OFF -> ON -> OFF`) sequence.
- Fix or log app version, platform, permissions, location/matching state, timestamps, target identity, and field-level differences.
- Repeat on multiple consenting or otherwise legitimately visible accounts; avoid collecting unnecessary personal data.
- If possible, use a consenting second account to obtain an *independent reverse-side* receipt; do not infer the second observer's screen from the first.
- Pre-register `H1` (selection), `H2` (rendering), `H3` (permissions), `H4` (cache/time); report what the observations rule out, not merely what they seem to illustrate.

## 5. Presentation, claims, facts, and truth: epistemic discipline

### 5.1 Practical observation from dating profiles [OBS as reported, generalization conditional]

Another part of the conversation concerned sparse or extravagant profile statements: the mere appearance of language on a screen does not certify the speaker's identity, intentions, wealth, sincerity, or behavior. A rendered claim is a **presentation of a claim**, not self-certifying evidence for its content.

Example schema:

```text
Display(profile_id, text)             <- observed representation
Claim(text expresses proposition p)   <- interpretation
Support(p, receipts)                  <- separately required
Authorize(action | p, policy)         <- another distinct operation
```

An authentic account may make a false claim; a clear profile may be inaccurate; an ambiguous profile need not be fraudulent. **Clarity is an admission criterion, not a truth certificate.**

### 5.2 The user's philosophical challenge [PHIL]

The user questioned whether an ontological “bucket of truth” exists, whether a cell is anything more than an abstraction, and even whether metaphysics is a useful category. A formulation from the conversation was:

> Truth may not be a primitive; claims can instead be evaluated by witnessed relations and whether distinctions survive transformations.

This should remain an explicit **philosophical/modeling position**, not an empirical finding that “no facts exist.” A biological cell is an explanatory/operational object supported by many observations; recognizing model-dependence does not negate those observations. One can reject a primitive external truth oracle in the formal starting assumptions without proving there is no observer-independent reality.

### 5.3 LGGR and authority [DEF / candidate application]

Map the institutional pipeline as:

```text
Presentation -> Witness/receipt -> Claim -> Evaluation -> Authorization
```

At each arrow: specify which distinctions are kept, which are projected away, and what obligations or residuals remain. A locally accurate UI card can invite a globally unauthorized inference if the context of conditional visibility is omitted. That is an **LGGR candidate**; calling the real product defective requires its specified display contract and a demonstrated misinterpretation or violation.

## 6. Institutions and the economics of preserving distinctions

### 6.1 Research intuition [OPEN]

The discussion moved from observer-dependent dating-app information to institutions (courts, governments, universities, markets, AI councils) and asked:

> What work or cost is required for an institution to maintain enough distinguishability to issue defensible decisions, and what happens when it compresses observations too aggressively?

This is a proposed connection between information economics, governance, witness acquisition, and institutional reliability. It is not yet a distinctive empirical economic law or publishable originality claim.

### 6.2 Elementary compression/decision incompatibility [DERIVED]

Let `P` be a finite presentation set for a specified decision task. Let `Q:P -> D` compress presentations into institutional decision-input classes. For each `p`, let nonempty `A(p) subseteq Actions` designate actions permitted under the modeled constraints. An institution restricted to a deterministic policy `a:D -> Actions` can satisfy all presentations in a fiber `Q^{-1}(d)` **if and only if**:

```text
intersection_{p in Q^{-1}(d)} A(p) is nonempty
```

for each nonempty fiber. Necessity: one selected `a(d)` must lie in all `A(p)` in that fiber. Sufficiency: choose any member from each nonempty intersection. This theorem is elementary and its content depends on how `P`, `Q`, and `A` are justified.

A special two-presentation case is:

```text
p_1 != p_2,
Q(p_1) = Q(p_2),
A(p_1) intersect A(p_2) = empty.
```

No policy based only on `Q(p)` can select an action valid for both. **A compression can be locally convenient while globally removing distinctions required for a task.**

Extensions must handle abstention/deferral, costs of wrong decisions, noisy receipts, probabilistic actions, and whether action constraints are themselves known or disputed. None follows automatically from the elementary theorem.

### 6.3 Candidate cost problem [OPEN]

Let witness actions `w` have costs `c(w)`. An institution selects measurements or receipts `W`, a resulting compression `Q_W`, and a policy `a_W` while respecting decision-safety, coverage, and authorization constraints. A preliminary objective is:

```text
minimize  sum_{w in W} c(w) + cost_processing(W) + cost_delay(W)
subject to: each decision class has a permissible action,
            or an explicitly authorized abstention/appeal path.
```

This may be studied as an information-design, observation-selection, or constrained decision problem. For novelty one must compare with Blackwell informativeness, statistical decision theory, information acquisition, mechanism design, bounded rationality, formal epistemology, and Ostrom-style institutional analysis. Merely using WDP terminology does not distinguish a theorem from predecessors.

### 6.4 Potential institutional failure mechanism [OPEN]

Hypothesis: institutions minimize evidence-handling costs by collapsing distinctions that are not visibly expensive at first, but these distinctions later become indispensable for appeal, correction, legitimacy, or sound decision-making. Candidate measurable outcomes include reversible-error rates, time to detect inconsistency, appeal success, false authorization rates, and minimal verification expenditures. Causal tests would require explicit comparison groups, environments, and confound controls.

## 7. Claim ledger — prevent overstatement

| ID | Claim | Status | Evidence or required condition |
| --- | --- | --- | --- |
| O-01 | A local Group Play toggle was followed by visible changes to labels on other profiles | OBS (reported) | Conversation report; controlled screen receipts missing. |
| O-02 | The *same target* changes field display when only local context changes | HYP | Fixed-target ON/OFF/ON with controls. |
| O-03 | The other person changed their preferences | NOT SUPPORTED | Would require target-side or backend evidence. |
| O-04 | The other person sees a corresponding change in J | NOT SUPPORTED | Independent S-side witness/receipt. |
| M-01 | Strict distinguishability `D_w` is irreflexive | DEF | Fixed procedure, `not D_w(y,y)`. |
| M-02 | One-sided evidence cannot identify an unconstrained reverse map in general | DERIVED | Two compatible finite countermodels. |
| M-03 | A minimal-cost completion receipt always exists | OPEN / not generally guaranteed | Model class, admissible witnesses, equivalence, cost assumptions. |
| S-01 | Calibrated relations can be stable across tested observers and contexts | DEF + empirical target | Repeated, controlled experiments. |
| S-02 | Invariance alone guarantees knowledge | FALSE | Constant compression counterexample. |
| E-01 | A policy can select a valid action for a compressed fiber iff its permitted-action intersection is nonempty | DERIVED | Finite, fully specified deterministic decision model. |
| E-02 | Institutions exhibit the hypothesized compression-cost failure in practice | OPEN | Operationalized empirical test with confound controls. |
| P-01 | Truth is not an ontological primitive | PHIL | Modeling choice; not experimentally proved. |
| N-01 | The formal framework is novel relative to prior information economics and epistemology | OPEN | Literature review and specific distinct theorem/test. |

## 8. Failure modes, antibodies, and recurrence checks

| Code | Failure mode | Proposed system change | Testable recurrence-prevention condition |
| --- | --- | --- | --- |
| AP-01 | Equating an interface field with target's unconditional property | Require `observer`, `subject`, `context`, `display_time` tags for each presentation receipt | Checker rejects unqualified cross-context equivalences. |
| AB-01 | Treating two sampled states as exhaustive family | Preserve `sampled=true` vs `enumerated=true` provenance | Proof intake rejects `|F|=2` from two samples without completeness certificate. |
| AB-02 | Assuming observational reciprocity | Separate typed forward and reverse maps; demand coupling law | Automated two-model counterexample produced for claims that infer reverse views from forward alone. |
| AP-02 | Promoting correlated before/after change to causal claim | Require intervention log and confound report | Review flags causal language when only observational receipts exist. |
| AB-03 | Treating invariance as sufficient information | Include constant-map/indiscriminability negative control | Candidate knowledge certificate fails if all task-relevant alternatives collapse. |
| RL-01 | Equating Lean consistency with true premises | Label assumptions and real-world evidence separately | Proof receipt never upgrades empirical claim without an independent measurement receipt. |
| AB-04 | Naming an epistemic set a proved obstruction | Type residual as compatible-output set until obstruction calculus applies | Obstruction claim rejected without permitted repairs and a no-repair proof. |
| HP-01 | Separating proposal, evaluation, authorization | Require explicit authority and unresolved debt record at transition | Authorization without matching evaluation receipt is flagged. |

Codes use the research programme's vocabulary: `AP` antipattern, `AB` antibody, `RL` rule, `HP` helpful pattern. They are proposals, not already-installed engine behavior.

## 9. Implementation sketch: finite model and receipt schema

A possible cross-language, test-first data object:

```yaml
experiment_id: ORPNI-2026-10-30-001
app: DOWN
report_source: user_conversation
subject_ref: pseudonymous_target_01
observer_ref: J
sampled_contexts:
  - context: group_play_on
    timestamp: unknown
    visible_group_field: true
  - context: group_play_off
    timestamp: unknown
    visible_group_field: false
same_target_controlled: false
app_version: unknown
second_observer_receipt: null
observation_status: user_reported_unverified
claim_authorized: context_correlated_visibility_change_only
outstanding_debt:
  - controlled_replay
  - confound_control
  - independent_reverse_view
```

Model test targets:

1. Forward transcript parity: `M0` and `M1` yield the same J-side observed output.
2. Reverse-view disagreement: chosen S-side query differs between models.
3. Admission filter: if `E_J` is all the evidence, reverse query remains non-identifiable.
4. Add a permitted S-side receipt that discriminates these two models; verify the ambiguity class shrinks.
5. Add irrelevant receipts; verify they do **not** spuriously shrink the residual.
6. For the institutional fiber theorem, enumerate all finite `Q`, nonempty action sets, and witness both iff directions using exhaustive small cases.
7. Implement in Python first; make equivalent Lean 4 definitions/proofs for mathematical properties, without treating Lean proof success as app-side validation.

## 10. Deliberate long-horizon audit route

The user expressed an intention to examine the entire Omega Engine system and related code over approximately 24 months or longer. Treat this as a **research horizon**, not an automated schedule or guarantee of work occurring independently.

Recommended order when the user resumes:

1. **Witness inventory:** locate canonical WDP/PO/LGGR definitions; assign stable IDs to presentations, contexts, receipts, and claims.
2. **ORPNI experiment:** run an independently auditable, privacy-preserving UI replay, differentiating changed cohort from changed fields.
3. **Finite mathematical core:** prove typed non-identifiability and counterexample first; refine observer-completion's admissible query family and costs.
4. **Knowledge certificate:** test nontrivial invariance, discrimination, and residual reporting across observer/context transformations.
5. **Institutional decision model:** identify precise domains where decision-relevant compression destroys the existence of a common defensible action.
6. **Prior art and novelty:** compare existing statistical experiment comparison, epistemic logic, causal transport/invariance, information design, and institutional economics.
7. **Code/Lean/prose parity:** for each promoted claim, require an English statement, formal theorem including assumptions, executable test, and replayable external evidence where applicable.
8. **Adversarial review:** test local-green/global-red failures, countermodels, overclaiming, and the absence of purported truths from merely asserted facts.

### Questions for the next session

- Is a presentation defined as a typed output, an equivalence class under a witness, or an actual relation between observers? Which is primitive?
- Does the programme need to posit `x` as a stable underlying object, or can empirical content be expressed as equivalences among traces alone?
- What is the minimal cross-observer coupling relation and can it be independently witnessed?
- Can two different contexts be proven comparable without presupposing a common representation container?
- Which invariances are epistemically sufficient when the constant-map counterexample is excluded?
- How should an institution represent “unknown whether the evidence is sufficient” without silently authorizing a decision?
- What is the correct mathematical object for uncertainty: set of compatible presentations, quotient class, probability distribution, interval, obstruction, or something else?
- What does minimal observer-completion mean under limited witness access, positive measurement costs, privacy, and adversarial observers?

## 11. Research positioning and publication caution

The local observation may be an excellent illustrative **case study**. The finite non-identifiability claim is real *as mathematics under its assumptions* but is an elementary form of underdetermination. Its prospective contribution lies, if anywhere, in (i) precise typing of observer-relative receipts, (ii) minimum-cost completion with explicit obstruction/debt certificates, (iii) institutional decisions under witness-preservation costs, or (iv) new falsifiable predictions. These require proof and comparison with predecessors.

**Do not claim:** experimental verification of app implementation; access to other users' perspectives; ontology disproved; scientific truth settled; unique novelty; institutional-economic publication readiness.

**Do preserve:** the distinction between observed presentation and target state, non-reciprocity without coupling, the countermodel, the need for nontrivial invariant discrimination, and the fiber action-intersection criterion.

## 12. Compact research anchors

> Changing a viewer's context can change what is displayed about another participant without evidence of a change in that participant.

> One-sided presentations do not fix reverse presentations unless an additional relation or witness couples the directions.

> Invariance without discrimination admits the trivial constant compression.

> An institution cannot safely choose one action for a compressed class if that class contains presentations with no shared permissible action.

> A presentation of a claim is not a certificate that the claim is true; a proof from assumptions is not evidence that those assumptions describe the world.

**End of ORPNI-002.** The companion ORPNI-001 should remain unchanged as the narrowly scoped first note; this file records the broader conceptual development and operational next steps.
