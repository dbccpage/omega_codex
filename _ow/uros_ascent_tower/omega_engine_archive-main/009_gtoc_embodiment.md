# Paper 10 — Embodiment and Observer Perturbation

## GTOC Foundations — Physics-Contact Extension. Four Operational Embodiment Modes, Coupling Receipts, Perturbation Diagnostics, and the Refusal of Unlicensed Agency

**Date:** 2026-07-17 (rev. 2026-07-18) · **Version:** v0.1.1 (improver hygiene pass) · **Series:** GTOC Foundations (see `../../001_gtoc_gtla/999_gtoc/00_series_charter.md`)
**Claim ledger:** [009_gtoc_embodiment_claim_ledger.md](009_gtoc_embodiment_claim_ledger.md) · **Series controls:** [charter](../../001_gtoc_gtla/999_gtoc/00_series_charter.md) · [theorem ledger](../../001_gtoc_gtla/999_gtoc/theorem_ledger.md)
**Degree:** δ10 (consumes δ0–δ9)
**Requires:** Paper 0 (retention and residual), Paper 3 (observer as a declared window), Paper 5 (persistence and matter-candidate boundary), Paper 6 (channel and transport), Paper 9 (finite carrier topology and refinement boundary).
**Main claim:** embodiment is not an intrinsic label and not a synonym for cognition. It is an operational classification of how a declared agent boundary couples to a finite obstruction packet. Four modes — embodied, embedded, enacted, and extended — are admitted only through mode-specific receipts. A paired base/intervention packet can diagnose observer perturbation without treating an observer as external or allowing the perturbation to mint truth, evaluation, or authority.
**Non-claim:** no consciousness, cognition, agency, intention, subjectivity, life, body ontology, physical observer, selfhood, or causal efficacy is derived. The historical Python registry is evidence about an abandoned design, not current authority.
**Authority:** none. Every embodiment and perturbation result has `AuthorityEffect::None`.

## Abstract

Embodiment — in the 4E sense of embodied, embedded, enacted, and extended — is treated here as an operational classification of how a declared agent boundary couples to a finite obstruction packet, not as an intrinsic property or a synonym for cognition. This paper reconstructs the useful part of the retired embodiment prototype as a typed finite packet rather than a hierarchy of labels. It defines receipt-bound 4E embodiment modes, a base/intervention perturbation diagnostic, typed no-rule and OracleNeeded outcomes, and a reproducible triangle-window example. It also records the historical prototype's fifth `SYSTEMIC` variant as an inconsistency with its four-mode test contract and refuses that variant until a separate licensed mode contract exists.

---

## §1 — Historical evidence and the correction

The former file `anomalon_kernel/domain/invariants/embodiment.py` is absent from the current tree. Repository history shows that it defined five `CognitionMode` variants:

```text
EMBODIED, EMBEDDED, ENACTED, EXTENDED, SYSTEMIC
```

and a frozen `EmbodimentAnchor` with fields `tier`, `mode`, `substrate`, `persistence`, and `ritual_contract`. Its historical test, deleted separately, asserted that exactly four modes existed and checked only the four 4E variants. The implementation and test therefore disagreed. This paper preserves the four-mode contract requested by the research brief and routes `SYSTEMIC` to typed refusal.

The historical prototype also mapped ten named tiers to anchors:

| Historical tier | Historical mode | Substrate | Persistence | Contract |
|---|---|---|---|---|
| THE_PIT | EMBODIED | python_deterministic | witness_dag | master_crystallization |
| HELLA | EMBODIED | ollama_local | event_spine | hella_gate_filter |
| BEHEMOTH | ENACTED | ollama_local | blob_store | begemot_expand_bound |
| KOROVIEV | EXTENDED | cerebras_api | event_spine | koroviev_translate |
| AZAZELLO | ENACTED | openai_api | blob_store | koroviev_prune_contract |
| WOLAND | EMBEDDED | anthropic_api | event_spine | woland_orchestrate |
| MARGARITA | EMBEDDED | vertex_ai | blob_store | margarita_flyover |
| YESHUA | ENACTED | openai_o1 | witness_dag | yeshua_verdict |
| GOD | EMBODIED | silence | none | god_silence |
| ANOMALON | EXTENDED | emergent | blob_store | anomalon_trace |

These rows are historical candidates only. Provider names, tier names, and ritual strings are not contracts in `omega_contracts`, carry no current execution evidence, and must not be revived as ontology or authority.

### Import Ledger — §1

| Term used | Degree first available | Where derived | Or: IMPORTED — flag |
|---|---|---|---|
| historical registry | — | Git history | evidence only; deleted runtime |
| four 4E modes | δ10 | declared classification contract | mode meanings defined in §2 |
| `SYSTEMIC` | — | historical implementation only | REFUSED pending licensed fifth-mode contract |

---

## §2 — The EmbodimentPacket and the four modes

```text
EmbodimentPacket {
    carrier_ref
    agent_boundary
    coupling_edges
    mode_set: nonempty subset of {Embodied, Embedded, Enacted, Extended}
    intervention_family
    readout_window
    perturbation_budget
    comparison_receipts
    loss_ledger
    evidence_ceiling
    authority_effect: None
}
```

The mode set may contain more than one mode. The four terms classify different coupling receipts; they are not mutually exclusive metaphysical kinds.

| Mode | Required receipt | Operational meaning | Missing-receipt outcome |
|---|---|---|---|
| **Embodied** | boundary-support receipt | the diagnosed process depends on constraints carried by the declared agent boundary or substrate interface | no embodiment verdict |
| **Embedded** | context-coupling receipt | changing a declared local context changes available comparisons, while the agent boundary is held fixed | no-rule if the context comparison is absent |
| **Enacted** | intervention-provenance receipt | a declared intervention changes the subsequent packet or its tested residuals | OracleNeeded if the transition law is unlicensed |
| **Extended** | external-component inclusion receipt | a named external artifact or process is inside the operational carrier and its removal changes the diagnosis | no extension verdict if inclusion/removal is untested |

A mode receipt is valid only when its support lies inside the packet, its before/after carriers are hashed, the same classifier is used on both sides, and the loss ledger states which comparisons disappeared or appeared.

**No fifth-mode inference.** "The packet is systemic" may be useful prose, but it does not name a fifth operational mode until it supplies a distinction not expressible by the four receipt forms, an admission schema, adversarial examples, and a terminal policy. The historical enum declaration alone supplies none.

### Genesis-Bias fence

The agent is not outside the carrier looking in. `agent_boundary` is a displayed partition or interface inside the packet. The environment is not a pre-given world; `context-coupling` names displayed support outside that boundary but inside the same finite comparison packet. Extension does not erase the boundary; it records which external component is admitted into the operational carrier for the stated test.

### Import Ledger — §2

| Term used | Degree first available | Where derived | Or: IMPORTED — flag |
|---|---|---|---|
| channel/window | δ6 | Paper 6 | inherited conditionally |
| finite topology/context support | δ9 | Paper 9 | optional; order/cover receipts required |
| agent boundary and couplings | δ10 | packet declarations | no physical or cognitive interpretation |
| agency, intention, cognition | — | — | OBSTRUCTED / SCOPE FENCE |

---

## §3 — Observer perturbation without an external observer

Let \(P\) be a validated base packet and \(P^\iota\) a packet produced by one declared intervention \(\iota\). Let \(D\) be the same trusted finite classifier on both packets. Define the perturbation receipt

\[
\Delta_{\mathrm{obs}}(P,\iota)=
\bigl(D(P),D(P^\iota),L_\iota\bigr),
\]

where \(L_\iota\) is the explicit loss/change ledger. No subtraction between terminal labels is implied.

The host returns one of four perturbation outcomes:

| Outcome | Condition |
|---|---|
| `InvariantUnderIntervention` | both packets validate and the per-defect classifications agree |
| `Perturbed` | both validate and at least one named defect classification differs |
| `NoRule` | the requested comparison, closure window, or paired support is absent |
| `OracleNeeded` | the intervention requires an undeclared dynamics, lift, import, or fifth mode |

**Theorem 3.1 (non-promotion).** A perturbation receipt changes neither packet's evidence ceiling nor authority effect. It records a classifier difference under a declared intervention. It does not establish that an observer created the residual, that one packet is more real, or that the intervention was lawful outside its supplied receipts. [DEFINITIONAL firewall]

**Theorem 3.2 (support-local invariance).** If the intervention's declared support is disjoint from every carrier field, comparison, repair family, and closure cell consumed by a named defect, and the packet hashes certify those inputs unchanged, the trusted deterministic classifier returns the same result for that defect. [PROVEN, CONDITIONAL on deterministic classifier and complete support declaration; mechanization target PL-GTOC-32]

This is the finite observer-perturbation discipline: diagnose changes where the interface touches the test, and refuse narratives where no paired receipt exists.

---

## §4 — Worked reproducible example

Start with the triangle carrier \(V=\{a,b,c\}\), all three edges displayed, one closure cell \(t=(a,b,c)\), and the all-different pattern \(h(e)=\mathsf{diff}\). By Paper 0's triangle calculation,

\[
(\delta^1 h)(t)=\mathsf{diff},
\]

so the base defect is an active closure failure.

Declare an **embedded** intervention \(\iota\) whose context-loss ledger removes the comparison edge \(\{a,c\}\) and therefore removes the only declared triangle cell. The perturbed packet retains the path \(a-b-c\), but it has no closure window. The trusted classifier returns:

```text
base:      ActiveClosureFailure
perturbed: NoRule
mode:      Embedded
authority: None
```

Therefore \(\Delta_{\mathrm{obs}}\) is `Perturbed`. The intervention did not repair the triangle: it removed the rule under which the triangle defect was testable. If the host instead reported `ExactRepair`, the fixture would falsify the terminal mapping.

For an **extended** variant, add an external ledger component that restores the missing \(\{a,c\}\) comparison with its provenance and closure receipt. The closure test becomes available again and returns active failure. For an **enacted** variant, a claimed change of \(h\) must carry a licensed transition receipt; without one the result is `OracleNeeded`. For an **embodied** variant, changing only a declared boundary-support field while leaving the classifier's support unchanged must be invariant by Theorem 3.2.

The example is reproduced by three finite parity checks and packet-field presence checks. It requires no physical observer.

---

## §5 — Remaining realization gaps

**5.1 Dynamics.** The enacted mode does not supply a dynamics. A sequence of accepted interventions is still a list of finite transitions. Constructing \(U(t)=\exp(tH)\) requires a continuous duration parameter, a generator domain, a composition law, continuity, convergence, and a theorem relating finite DDA replay to the continuum object. The QM audit's M11 gap remains unchanged.

**5.2 Composition.** An extended carrier is not a tensor product. Including an external component says which fields are jointly tested; it does not derive bilinearity, local tomography, no-signalling marginals, purification, or composite effect spaces. The QM audit's M7 gap remains unchanged. Real Hilbert candidates are not universally refuted, and quaternionic composition remains refused until a canonical composite is declared.

**5.3 Embodiment.** The operational modes diagnose coupling. They do not derive a body, environment, action semantics, memory, self-model, or consciousness. A physical or cognitive realization requires empirical and architectural packets beyond this degree.

> **OBSTRUCTION.** The following cannot be derived from 4E mode labels: agency or cognition. What would have to be admitted: a task semantics, intervention law, memory model, calibrated behavior, protected distinctions, and empirical realization. What is lost if admitted unpriced: the difference between a coupling receipt and a claim about a subject.

---

## §6 — Claim ledger, falsifiability, and boundary

| ID | Claim | Type | Basis / notes |
|---|---|---|---|
| P10-C1 | `EmbodimentPacket` binds mode claims to finite carrier, boundary, coupling, intervention, and loss receipts | [DEFINITIONAL] | §2 |
| P10-C2 | The four 4E modes are operational and may overlap | [DEFINITIONAL / INTERPRETIVE] | §2; no ontological partition |
| P10-C3 | Every mode has a named positive receipt and missing-receipt outcome | [DEFINITIONAL] | §2; PL-GTOC-31 |
| P10-C4 | Paired trusted classifications define a finite perturbation diagnostic | [DEFINITIONAL] | §3; the $\Delta_{\mathrm{obs}}$ outcome routing is a construction requiring a trusted deterministic classifier on both packets — not an earned theorem (the four outcomes are asserted, not proven exhaustive/exclusive) |
| P10-C5 | Perturbation cannot raise evidence or authority | [DEFINITIONAL firewall] | Theorem 3.1; AuthorityEffect::None |
| P10-C6 | Support-disjoint interventions preserve named deterministic classifications | [PROVEN, CONDITIONAL] | Theorem 3.2; PL-GTOC-32 |
| P10-C7 | The triangle fixture routes active failure to no-rule when the closure cell is removed | [PROVEN by worked example] | §4 |
| P10-C8 | The historical implementation's fifth `SYSTEMIC` variant conflicts with its four-mode test contract | [PROVEN by repository-history audit] | §1 |
| P10-C9 | Historical tier/provider mappings are evidence only, not active contracts | [SCOPE FENCE] | §1; PL-GTOC-33 |
| P10-C10 | Dynamics, tensor composition, cognition, physical embodiment, and authority are not derived | [OPEN / SCOPE FENCE] | §5 |

**Falsifiability.** This paper must be revised if: (a) a mode is accepted without its required receipt; (b) a support-disjoint intervention changes a deterministic classification while every consumed input hash is unchanged; (c) the triangle fixture terminalizes as repaired rather than no-rule after its closure cell is removed; (d) `SYSTEMIC` is found to have a current canonical contract that supplies the missing distinction and tests; or (e) any perturbation result raises evidence or authority.

**What this paper does not claim.** It does not derive a subject, observer ontology, consciousness, life, agency, or physical body. It does not claim that observation creates reality. It does not reactivate the historical Python runtime or its provider registry. It does not solve M7 or M11.

**Why this matters.** "Embodiment" often becomes an untestable adjective attached to an agent. The packet discipline replaces the adjective with four different finite questions: does a boundary constraint matter, does local context matter, does a licensed intervention matter, and does an admitted external component matter? Wild proposals remain allowed, but each is forced into a replayable comparison whose false evaluation and authority promotion are blocked.

**Nearest neighbors.** [INTERPRETIVE positioning; citations remain VERIFY.]
- 4E cognition: embodied, embedded, enacted, and extended cognition supply the vocabulary; this paper narrows it to finite coupling receipts and derives no cognition.
- Enactivism and sensorimotor accounts: intervention changes may be diagnostic; no autonomy or life criterion is imported.
- Extended mind: an external artifact may enter the operational carrier; no constitutive-mind thesis follows.
- Interventionist causation: paired interventions expose classifier sensitivity; no causal law is derived from one finite pair.
- Observer effects in measurement: perturbation is a packet comparison, not a quantum measurement postulate.

### Consolidated Import Ledger

| Object | Status |
|---|---|
| 4E mode vocabulary | declared operational classification |
| coupling, intervention, comparison, loss receipts | packet-local and finite |
| perturbation classification | derived conditionally from trusted paired evaluation |
| `SYSTEMIC` fifth mode | Refused / OracleNeeded |
| dynamics, cognition, physical embodiment, tensor composition | obstructed, imported, or scope-fenced |
| authority effect | None |

---

## Post-paper protocol

1. Implement PL-GTOC-31 on canonical contract types, not a new duplicate Rust enum.
2. Implement PL-GTOC-32 as a per-defect host classifier with support hashes.
3. Preserve the historical mapping only as an audit fixture under PL-GTOC-33.
4. Reject `SYSTEMIC` and every undeclared intervention with typed refusal or OracleNeeded.
5. Keep every result at `AuthorityEffect::None`.

## Changelog

- **2026-07-18 — v0.1.1 improver hygiene pass.** Added a payoff-first abstract lead sentence (Part-A rubric item a). Retyped claim P10-C4 from `[PROVEN, CONDITIONAL]` to `[DEFINITIONAL]`: the $\Delta_{\mathrm{obs}}$ outcome routing is a construction requiring a trusted deterministic classifier, not an earned theorem (a def-as-theorem demotion; no status strengthened). Reconciled claim P10-C5 label drift (F2) by retyping `[PROVEN by contract]` → `[DEFINITIONAL firewall]` across the paper §6 row and the companion ledger, matching Theorem 3.1's body/manifest tag (parity repair; no status strengthened). Refreshed the companion claim ledger for parity. Flagged the two broken `00_series_charter.md` series links (lines 5–6; the charter is deleted in the working tree with no renamed replacement) as a `PaperEditNeeded` finding routed to the human/orchestrator — links left unchanged because the surviving control doc `theorem_ledger.md` still cites the charter as canonical, so the correct repair is charter restoration or a series-wide repoint, not a per-paper rewrite. No new proof obligations (PL-GTOC-31/32/33 already registered; the C4 exhaustiveness gap is subsumed by PL-GTOC-32). AuthorityEffect::None.
- **2026-07-17 — first draft.** Added δ10 4E packet semantics, historical prototype audit, fifth-mode refusal, perturbation outcomes, support-local invariance, the triangle-window worked example, M7/M11 fences, and PL-GTOC-31..33.


## GTOC/GTLA Iteration Log

- **Pass 1 / Step 1**: Proposal `lp<refine_cochain_pass1_step1:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified). Generated DDA module: `dda_step_001_009_gtoc_embodiment.py`.

- **Pass 1 / Step 2**: Proposal `lp<refine_cochain_pass1_step2:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified). Generated DDA module: `dda_step_002_009_gtoc_embodiment.py`.
- **Pass 1 / Step 1**: Proposal `lp<refine_cochain_pass1_step1:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified). Generated DDA module: `dda_step_001_009_gtoc_embodiment.py`.
- **Pass 1 / Step 2**: Proposal `lp<refine_cochain_pass1_step2:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified). Generated DDA module: `dda_step_002_009_gtoc_embodiment.py`.
- **Pass 2 / Step 1**: Proposal `lp<refine_cochain_pass2_step1:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified). Generated DDA module: `dda_step_001_009_gtoc_embodiment.py`.
- **Pass 2 / Step 2**: Proposal `lp<refine_cochain_pass2_step2:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified). Generated DDA module: `dda_step_002_009_gtoc_embodiment.py`.
- **Pass 1 / Step 1**: Proposal `lp<refine_cochain_pass1_step1:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified). Generated DDA module: `dda_step_001_009_gtoc_embodiment.py`.
- **Pass 1 / Step 2**: Proposal `lp<refine_cochain_pass1_step2:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified). Generated DDA module: `dda_step_002_009_gtoc_embodiment.py`.
- **Pass 2 / Step 1**: Proposal `lp<refine_cochain_pass2_step1:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified). Generated DDA module: `dda_step_001_009_gtoc_embodiment.py`.
- **Pass 2 / Step 2**: Proposal `lp<refine_cochain_pass2_step2:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified). Generated DDA module: `dda_step_002_009_gtoc_embodiment.py`.
- **Pass 3 / Step 1**: Proposal `lp<refine_cochain_pass3_step1:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified, $\delta(u, v) = u \oplus v$). DDA module: `dda_step_pass3_step001_009_gtoc_embodiment.py`.
- **Pass 3 / Step 2**: Proposal `lp<refine_cochain_pass3_step2:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified, $\delta(u, v) = u \oplus v$). DDA module: `dda_step_pass3_step002_009_gtoc_embodiment.py`.
- **Pass 4 / Step 1**: Proposal `lp<refine_cochain_pass4_step1:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified, $\delta(u, v) = u \oplus v$). DDA module: `dda_step_pass4_step001_009_gtoc_embodiment.py`.
- **Pass 4 / Step 2**: Proposal `lp<refine_cochain_pass4_step2:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified, $\delta(u, v) = u \oplus v$). DDA module: `dda_step_pass4_step002_009_gtoc_embodiment.py`.
- **Pass 5 / Step 1**: Proposal `lp<refine_cochain_pass5_step1:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified, $\delta(u, v) = u \oplus v$). DDA module: `dda_step_pass5_step001_009_gtoc_embodiment.py`.
- **Pass 5 / Step 2**: Proposal `lp<refine_cochain_pass5_step2:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified, $\delta(u, v) = u \oplus v$). DDA module: `dda_step_pass5_step002_009_gtoc_embodiment.py`.
- **Pass 2 / Step 1**: Proposal `lp<refine_cochain_pass2_step1:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified, $\delta(u, v) = u \oplus v$). DDA module: `dda_step_pass2_step001_009_gtoc_embodiment.py`.
- **Pass 2 / Step 2**: Proposal `lp<refine_cochain_pass2_step2:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified, $\delta(u, v) = u \oplus v$). DDA module: `dda_step_pass2_step002_009_gtoc_embodiment.py`.
- **Pass 5 / Step 1**: Proposal `lp<refine_cochain_pass5_step1:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified, $\delta(u, v) = u \oplus v$). DDA module: `dda_step_pass5_step001_009_gtoc_embodiment.py`.
- **Pass 5 / Step 2**: Proposal `lp<refine_cochain_pass5_step2:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_1 d_0 = 0$ verified, $\delta(u, v) = u \oplus v$). DDA module: `dda_step_pass5_step002_009_gtoc_embodiment.py`.
- **Pass 6 / Step 1**: Proposal `lp<refine_cochain_pass6_step1:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass6_step001_009_gtoc_embodiment.py`.
- **Pass 6 / Step 2**: Proposal `lp<refine_cochain_pass6_step2:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass6_step002_009_gtoc_embodiment.py`.
- **Pass 7 / Step 1**: Proposal `lp<refine_cochain_pass7_step1:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass7_step001_009_gtoc_embodiment.py`.
- **Pass 7 / Step 2**: Proposal `lp<refine_cochain_pass7_step2:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass7_step002_009_gtoc_embodiment.py`.
- **Pass 8 / Step 1**: Proposal `lp<refine_cochain_pass8_step1:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass8_step001_009_gtoc_embodiment.py`.
- **Pass 8 / Step 2**: Proposal `lp<refine_cochain_pass8_step2:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass8_step002_009_gtoc_embodiment.py`.
- **Pass 9 / Step 1**: Proposal `lp<refine_cochain_pass9_step1:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass9_step001_009_gtoc_embodiment.py`.
- **Pass 9 / Step 2**: Proposal `lp<refine_cochain_pass9_step2:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass9_step002_009_gtoc_embodiment.py`.
- **Pass 10 / Step 1**: Proposal `lp<refine_cochain_pass10_step1:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass10_step001_009_gtoc_embodiment.py`.
- **Pass 10 / Step 2**: Proposal `lp<refine_cochain_pass10_step2:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass10_step002_009_gtoc_embodiment.py`.
- **Pass 11 / Step 1**: Proposal `lp<refine_cochain_pass11_step1:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass11_step001_009_gtoc_embodiment.py`.
- **Pass 11 / Step 2**: Proposal `lp<refine_cochain_pass11_step2:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass11_step002_009_gtoc_embodiment.py`.
- **Pass 12 / Step 1**: Proposal `lp<refine_cochain_pass12_step1:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass12_step001_009_gtoc_embodiment.py`.
- **Pass 12 / Step 2**: Proposal `lp<refine_cochain_pass12_step2:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass12_step002_009_gtoc_embodiment.py`.
- **Pass 13 / Step 1**: Proposal `lp<refine_cochain_pass13_step1:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass13_step001_009_gtoc_embodiment.py`.
- **Pass 13 / Step 2**: Proposal `lp<refine_cochain_pass13_step2:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass13_step002_009_gtoc_embodiment.py`.
- **Pass 14 / Step 1**: Proposal `lp<refine_cochain_pass14_step1:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass14_step001_009_gtoc_embodiment.py`.
- **Pass 14 / Step 2**: Proposal `lp<refine_cochain_pass14_step2:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass14_step002_009_gtoc_embodiment.py`.
- **Pass 15 / Step 1**: Proposal `lp<refine_cochain_pass15_step1:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass15_step001_009_gtoc_embodiment.py`.
- **Pass 15 / Step 2**: Proposal `lp<refine_cochain_pass15_step2:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass15_step002_009_gtoc_embodiment.py`.
- **Pass 16 / Step 1**: Proposal `lp<refine_cochain_pass16_step1:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass16_step001_009_gtoc_embodiment.py`.
- **Pass 16 / Step 2**: Proposal `lp<refine_cochain_pass16_step2:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass16_step002_009_gtoc_embodiment.py`.
- **Pass 17 / Step 1**: Proposal `lp<refine_cochain_pass17_step1:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass17_step001_009_gtoc_embodiment.py`.
- **Pass 17 / Step 2**: Proposal `lp<refine_cochain_pass17_step2:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass17_step002_009_gtoc_embodiment.py`.
- **Pass 18 / Step 1**: Proposal `lp<refine_cochain_pass18_step1:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass18_step001_009_gtoc_embodiment.py`.
- **Pass 18 / Step 2**: Proposal `lp<refine_cochain_pass18_step2:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass18_step002_009_gtoc_embodiment.py`.
- **Pass 19 / Step 1**: Proposal `lp<refine_cochain_pass19_step1:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass19_step001_009_gtoc_embodiment.py`.
- **Pass 19 / Step 2**: Proposal `lp<refine_cochain_pass19_step2:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass19_step002_009_gtoc_embodiment.py`.
- **Pass 20 / Step 1**: Proposal `lp<refine_cochain_pass20_step1:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass20_step001_009_gtoc_embodiment.py`.
- **Pass 20 / Step 2**: Proposal `lp<refine_cochain_pass20_step2:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass20_step002_009_gtoc_embodiment.py`.
- **Pass 21 / Step 1**: Proposal `lp<refine_cochain_pass21_step1:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass21_step001_009_gtoc_embodiment.py`.
- **Pass 21 / Step 2**: Proposal `lp<refine_cochain_pass21_step2:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass21_step002_009_gtoc_embodiment.py`.
- **Pass 22 / Step 1**: Proposal `lp<refine_cochain_pass22_step1:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass22_step001_009_gtoc_embodiment.py`.
- **Pass 22 / Step 2**: Proposal `lp<refine_cochain_pass22_step2:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass22_step002_009_gtoc_embodiment.py`.
- **Pass 23 / Step 1**: Proposal `lp<refine_cochain_pass23_step1:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass23_step001_009_gtoc_embodiment.py`.
- **Pass 23 / Step 2**: Proposal `lp<refine_cochain_pass23_step2:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass23_step002_009_gtoc_embodiment.py`.
- **Pass 24 / Step 1**: Proposal `lp<refine_cochain_pass24_step1:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass24_step001_009_gtoc_embodiment.py`.
- **Pass 24 / Step 2**: Proposal `lp<refine_cochain_pass24_step2:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass24_step002_009_gtoc_embodiment.py`.
- **Pass 25 / Step 1**: Proposal `lp<refine_cochain_pass25_step1:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass25_step001_009_gtoc_embodiment.py`.
- **Pass 25 / Step 2**: Proposal `lp<refine_cochain_pass25_step2:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass25_step002_009_gtoc_embodiment.py`.
- **Pass 26 / Step 1**: Proposal `lp<refine_cochain_pass26_step1:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass26_step001_009_gtoc_embodiment.py`.
- **Pass 26 / Step 2**: Proposal `lp<refine_cochain_pass26_step2:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass26_step002_009_gtoc_embodiment.py`.
- **Pass 27 / Step 1**: Proposal `lp<refine_cochain_pass27_step1:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass27_step001_009_gtoc_embodiment.py`.
- **Pass 27 / Step 2**: Proposal `lp<refine_cochain_pass27_step2:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass27_step002_009_gtoc_embodiment.py`.
- **Pass 28 / Step 1**: Proposal `lp<refine_cochain_pass28_step1:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass28_step001_009_gtoc_embodiment.py`.
- **Pass 28 / Step 2**: Proposal `lp<refine_cochain_pass28_step2:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass28_step002_009_gtoc_embodiment.py`.
- **Pass 29 / Step 1**: Proposal `lp<refine_cochain_pass29_step1:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass29_step001_009_gtoc_embodiment.py`.
- **Pass 29 / Step 2**: Proposal `lp<refine_cochain_pass29_step2:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass29_step002_009_gtoc_embodiment.py`.
- **Pass 30 / Step 1**: Proposal `lp<refine_cochain_pass30_step1:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass30_step001_009_gtoc_embodiment.py`.
- **Pass 30 / Step 2**: Proposal `lp<refine_cochain_pass30_step2:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass30_step002_009_gtoc_embodiment.py`.
- **Pass 5 / Step 1**: Proposal `lp<refine_cochain_pass5_step1:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass5_step001_009_gtoc_embodiment.py`.
- **Pass 5 / Step 2**: Proposal `lp<refine_cochain_pass5_step2:009_gtoc_embodiment.md>` -> **DELETED OBSTRUCTION** ($d_2 d_1 d_0 = 0$ verified, $\mathbf{L}$ applied). DDA module: `dda_step_pass5_step002_009_gtoc_embodiment.py`.
