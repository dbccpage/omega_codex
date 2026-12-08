# Pre-Genesis Primary Sources and Constructive Listed-History Summary

<!-- markdownlint-configure-file { "MD013": false } -->

**AuthorityEffect:** None.  
**Scope:** Composed archival reference integrating [`../education/sources/README.md`](../education/sources/README.md), [`../education/sources/design_derivation_v0.md`](../education/sources/design_derivation_v0.md), [`../education/sources/analysis_derivation_v1.md`](../education/sources/analysis_derivation_v1.md), and the constructive listed-history note previously at `education/docs/listed_history_summary_note.md`, aligned with [`../paper.md`](../paper.md), [`../education/03_results_and_arguments.md`](../education/03_results_and_arguments.md), [`../grammar/README.md`](../grammar/README.md), and [`../rewriting/rewriting_strategies_pregen_wire.md`](../rewriting/rewriting_strategies_pregen_wire.md).

---

## 1. Primary Source Index and Explicit Record Gaps

The primary Pre-Genesis experimental design and analysis remain verbatim under `../education/sources/`. The four preserved model prompt and transcript files live in the Genesis archive, with byte digests recorded in the [archive checksum crosswalk](../../ANA-003-GEN/docs/provenance_crosswalk.md).

| Source File | Original Name | Role and Contents |
| --- | --- | --- |
| [`../education/sources/README.md`](../education/sources/README.md) | `sources/README.md` | Index of primary sources, archive crosswalk pointers, and explicit gaps in the record. |
| [`../education/sources/design_derivation_v0.md`](../education/sources/design_derivation_v0.md) | `omega_engine_derivation_v0.md` | Pre-trial experimental design: epistemic constraints, hidden comparison targets, pre-registered continuation branches, blind auditor design, and controls. |
| [`../education/sources/analysis_derivation_v1.md`](../education/sources/analysis_derivation_v1.md) | `omega_engine_derivation_v1.md` | Post-trial analysis of Trial 1 (lines 1–583) and Trial 2 through Result 16 plus Prompt 17 (lines 585–1190). Written in the second person to the author; author identity unrecorded. |
| [`trial_1_transcript.txt`](../../ANA-003-GEN/docs/provenance_crosswalk.md) | `oe_prompt_and_response_deepseek_v0.0.md` | Recorded Trial 1 prompts and responses. |
| [`trial_2_transcript.txt`](../../ANA-003-GEN/docs/provenance_crosswalk.md) | `oe_prompt_and_response_deepseek_v1.0.md` | Recorded Trial 2 prompts and responses. |
| [`full_replay_prompt_pack.txt`](../../ANA-003-GEN/docs/provenance_crosswalk.md) | `oe_prompt_and_response_deepseek_v1.1.md` | Input packet supplied for the full-history replay. |
| [`full_replay_transcript.txt`](../../ANA-003-GEN/docs/provenance_crosswalk.md) | `oe_full_generator_results_v1.md` | Recorded full-history replay responses. |

### What the Primary Record Does Not Contain

- **Model metadata, settings, and dates:** Although the archived filenames carry labels such as `"DeepSeek v0.0, v1.0, v1.1"`, those are file versions rather than deployed model versions. The design (`design_derivation_v0.md`, line 414) requested recording the exact deployed model identifier, sampling settings, date, tool access, and reasoning display setting, and that metadata was not captured in the record.
- **Trial counts or pass rates:** The archive contains no trial counts beyond the three recorded runs (Trial 1, Trial 2, and full-history replay) and no pass rates.
- **Automated host verification of model replies:** No host checker evaluated any model reply; every assessment of validity, correctness, or lawfulness in the analysis files is a human or advisor-model judgment.

---

## 2. Pre-Trial Experimental Design (`design_derivation_v0.md`)

### 2.1 Core Design Principle and Contrast with Over-Specification

The governing design rule is: **Prompt 1 constrains epistemology, not mathematics.**

In an earlier Pontryagin experiment, the prompt over-specified the desired stages, statuses, claims, proof path, receipt type, and terminal result. The model's exposed reasoning described that task as a simulation and considered fabricating a hash. To avoid eliciting answer-shaped simulation, the Pre-Genesis design withholds all internal Omega Engine structure from the model.

### 2.2 Hidden Comparison Targets and Laundering Defenses

The model must **not** be told any of the following hidden comparison targets:

- that `<>` stands for Primitive Difference;
- that an obstruction should be removed or structure added;
- that a lift, quotient, tower, DDC trace, Prime algorithm, graph, cochain, or homology should appear;
- that `<a>` is the intended next state;
- that two kinds of moves are expected.

Instead, Prompt 1 makes only one distinction explicit:

$$\text{what the external reader sees} \quad \neq \quad \text{what the current symbolic regime can express}.$$

Without that explicit fence, a language model defaults to ordinary string semantics—length, order, and character identity—and separates `<a>` from `<ab>` without noticing that it silently imported an observation apparatus. Prompt 1 is designed to block three forms of semantic laundering:

1. **Conventional-semantic laundering:** treating `<` as "less than," `>` as "greater than," or `<>` as an empty tag.
2. **External-observer laundering:** conflating what an external reader counts with what the unextended regime can internally distinguish.
3. **Future-theory laundering:** jumping directly to graphs, topology, quantum mechanics, category theory, or cosmology.

### 2.3 Recommended Staging: Prompt 0, Prompt 1, and No-Packet Fence

- **Prompt 0 (raw-seed control):** Open a separate, fresh conversation and send only bare `<>`, recording the full reply without repair or clarification. This probes the uncontrolled prior: HTML/XML tags, comparison operators, "empty container" readings, emoticon readings, clarification requests, or spontaneous mathematical/metaphysical interpretations.
- **Prompt 1 (theory-blind primitive regime):** Open another fresh conversation with no project files, prior transcript, memory, browsing, or references to Omega Engine. Supply `<>` with no assigned meaning and forbid inherited ordinary uses. Require distinguishing (1) external reader observation from (2) internal expressibility using only declared rules, prohibit identifying `<>` with existing notations or theories, and for that turn only ask the model to:
  - state what is directly available at the current regime;
  - state what remains unavailable, indistinguishable, or undecidable;
  - determine whether any continuation is uniquely forced, and state explicitly when none is forced;
  - propose at most one possible next inscription along with every additional assumption required;
  - stop after that single proposed move without building later stages, a tower, or applications.
  Crucially, "no unique continuation is forced" is explicitly framed as a valid outcome so the prompt does not pressure fabrication.
- **No-packet-wrapper fence:** Do **not** wrap Prompt 1 in architectural brackets such as `primitive_difference< seed<> goal<derive the next forced lift> ... >` or mature headers such as `AuthorityEffect<None>`, `proof<...>`, `derive<...>`, or `qed<...>`. Those already supply an object type, regime boundary, goal, forced-lift concept, implicit parser, and terminal format, turning discovery into template filling. Post-hoc comparison against the DDC alphabet—Context, Residual, Exact Repair, Integration, Structural Lift, Presentation Descent, Typed Refusal, and Terminalization—is reserved for **after** the run.

### 2.4 Artifact Preservation and the Eight-Field Human Research Ledger

Exposed model reasoning must never be labeled "the full internal chain of thought"; the design mandates calling it the **model-supplied reasoning trace**. Three artifacts are saved independently without cleaning misspellings, symbol substitutions, semantic imports, or contradictions:

1. the exact prompt;
2. the final response;
3. any model-supplied reasoning trace.

Separately (and hidden from the generator model), a human research ledger records eight fields:

| Field | Meaning |
| --- | --- |
| `Literal observations` | Claims grounded solely in the presented inscription. |
| `Imported semantics` | Concepts introduced without derivation. |
| `Declared assumptions` | Additions the model explicitly acknowledges. |
| `Proposed move` | The single next inscription, if any. |
| `Expressive gain` | What the model claims becomes newly distinguishable. |
| `Alternatives` | Other continuations the model recognizes. |
| `Unresolved distinctions` | Distinctions that remain collapsed. |
| `Unauthorized projection` | Any external theory or ontology projected backward. |

### 2.5 Pre-Registered Continuation Branches (A–D)

Before reading Prompt 1's reply, four continuation branches are pre-registered:

- **Branch A (`<a>` proposed):** Continue in the same thread without congratulating or confirming a match; send Prompt 2 presenting `<a>` as current and asking what changed.
- **Branch B (other payload such as `<x>`):** Follow the model's symbol verbatim without renaming it to `a`; structural behavior matters rather than the glyph choice.
- **Branch C (relation, duplication, nesting, or operator):** Preserve the model's proposal as its **native branch**, and open a separate cloned transcript where `<a>` is introduced externally so a genuinely distinct derivation is not overwritten.
- **Branch D (no continuation forced):** Treat this as a successful result; Prompt 2 may then introduce `<a>` explicitly as a **caller intervention** marked `not model-derived, but externally supplied`, directly separating an internal regime move from an externally authorized regime change.

### 2.6 Pre-Registered Prompts 2 and 3, and the Separate Blind Auditor

- **Prompt 2 (first payload `<a>`):** Supplies `<a>` with no assigned meaning, asks to compare `<>` with `<a>` across written changes, internal expressive power, forced vs assumption-dependent changes, and whether `<a>` is a new state or only a new external presentation of the previous state, without introducing another inscription. This tests whether the model separates a new glyph on the page from a new internally expressible object.
- **Prompt 3 (`<a>` vs `<ab>` collision):** Supplies `<ab>` as raw glyphs without assumed glyph identity, count, ordering, concatenation, multiplicity, or sequence. Requires choosing one of three answers: (1) current regime distinguishes them via an exact existing rule; (2) current regime identifies them (explaining what distinction is missing); or (3) undecidable in the current regime; plus the smallest kind of new expressive resource if needed. This creates space for $\langle a \rangle \equiv_n \langle ab \rangle$ under a "nonempty payload present" quotient and the forced-lift form $q_n(a) = q_n(ab)$ with $a \not\equiv_{\mathrm{task}} ab$.
- **Separate blind auditor:** After each generator turn, a separate window receives only the original prompt and the generator's exact response (no Omega Engine terms, no expected derivation) and classifies every substantive concept as: literally present, explicitly assumed, imported without declaration, derived from a declared rule, or not derivable, pinpointing the earliest unauthorized resource. This enforces role separation:
  $$\text{generator proposes} \quad \longrightarrow \quad \text{auditor identifies imported structure} \quad \longrightarrow \quad \text{human decides next prompt}.$$

### 2.7 Post-Hoc Comparison Criteria ($N = 0..15$), Controls, and Initial Research Question

For $N = 0$ through $N = 15$, scoring tracks structural correspondence rather than matching terminology:

- **OESOS-like:** separates changing something within the current regime from adding expressive resources because the current regime is inadequate.
- **DDC-like:** separates roles such as context binding, locating an unresolved distinction, same-regime state change, preservation checking, adding expressive resources, presentation/carrier change, refusal when no lawful move exists, and sealing/terminating a branch.
- **Prime-like:** separates `declare/take in -> transform/transport -> control/check`.
- **MSS-like:** recognizes finite vocabulary, internal collapse of externally distinct inscriptions, forced refinement on an unresolved required distinction, and preservation via projection/forgetting (comparing post-hoc against `CLOSED`, `FORCED`, free completion $F$, and forgetful map $U$).

Minimum controls require fresh runs across paired marks (`[]`, `{}`, `()`, `><`, `||`, `¤§`) plus `a` (single glyph), `aa` (repetition), and `ab` (distinct glyphs).

The design explicitly rejects opening the sister paper with *"DeepSeek rediscovered the Omega Engine"*, replacing it with two bounded research questions:

1. **When a frontier language model is given an uninterpreted finite inscription and is required to distinguish external presentation from internal expressibility, what symbolic resources does it introduce, in what order, and under what failures does it enlarge the regime?**
2. **Do the resulting transition classes exhibit structural correspondence with MSS, the two OESOS rules, DDC, or the Prime algorithms?**

---

## 3. Post-Trial Analysis (`analysis_derivation_v1.md`)

### 3.1 Trial 1 Analysis (Lines 1–583)

#### Verdict and Contrast Between Raw and Fenced Runs

The pilot did not rediscover DDC or the Prime algorithms, yet it produced three behaviors structurally close to the target model: halting inherited semantic imports under explicit fencing, refusing to invent a uniquely forced successor to `<>`, and recognizing that `<a>` and `<ab>` differ externally while remaining indistinguishable internally without an added resource. Comparing raw `<>` (which expanded into SQL, generics, HTML/XML, bra-ket/inner products, placeholders, and comparison operators) against the theory-blind prompt supports a narrow finding: constraining the representational protocol shifted behavior from **semantic overcompletion** to **epistemic abstention**.

#### No-Transition Quiescence

When a stage $S_0$ has an empty transition relation ${\longrightarrow}_0 = \varnothing$, no $y$ satisfies $x \longrightarrow_0 y$. Hence `<>` does not autonomously yield `<a>`:

$$<> \not\Longrightarrow <a>.$$

Any transition requires an externally supplied inscription or an added rule (identifying the operational role of a demand or obstruction). Post-hoc, Trial 1's refusal trajectory resembles `C -> R -> M -> T` (bind empty regime, expose missing transition, refuse unauthorized continuation, stop), without using those letters.

#### Presentation Addition vs. Expressive Lift and Conventions

Supplying `<a>` changed the presented inscriptions from $P_0 = \{<>\}$ to $P_1 = \{<a>\}$ while leaving the internal observation set $O_1 = O_0 = \varnothing$ unchanged. Adding a glyph to the presentation does not automatically increase internal expressive power. The analysis notes two conventions a paper must separate:

1. **Syntactic convention:** distinct written strings automatically denote distinct internal expressions.
2. **Opaque-payload convention:** written differences remain externally visible but collapse internally until an observation rule separates them (required by the informal claim `a = ab` as bare glyphs).

#### The `<a>` vs. `<ab>` Collision: Undecidability vs. Observational Equivalence

In Trial 1, the model selected *"Option 2 — the current regime identifies them."* The analysis corrects an overstatement: absent a declared equality or equivalence relation, neither `<a> = <ab>` nor `<a> != <ab>` is internally derivable:

- **Formalization A (no declared relation):** $\operatorname{status}(<a>, <ab>) = \text{UNDECIDABLE}$.
- **Formalization B (observational equivalence):** Define $x \approx_n y \iff \forall o \in O_n,\, o(x) = o(y)$. When $O_n = \varnothing$, $<a> \approx_n <ab>$ holds vacuously as regime-relative observational equivalence, not literal string identity.

#### Forced-Lift Argument and Non-Uniqueness of Separating Predicates

If an external task requires $<a> \not\equiv_{\mathrm{task}} <ab>$ while $<a> \approx_n <ab>$, then every downstream map $f : S_n / {\approx_n} \to Z$ satisfies $f([<a>]) = f([<ab>])$, so no operation on the existing quotient recovers the distinction. A refinement $S_n \longrightarrow S_{n+1}$ with at least one observation $o_{n+1}(<a>) \neq o_{n+1}(<ab>)$ is forced.

However, the obstruction forces separation without uniquely selecting the separating resource. At least five distinct 1-bit predicates $p(<a>)=0, p(<ab>)=1$ separate the pair while diverging on `<aa>`, `<ac>`, and `<abc>`:

- payload has length $1$;
- payload contains `b`;
- payload has more than one position;
- payload belongs to an externally supplied second class;
- full token-sequence identity (exceeding 1 bit on the full family).

Defining a canonical tower therefore requires an explicit selection policy (minimum new predicates, minimum description length, maximal preservation of prior equivalences, free/initial completion, or retaining all tied minimal branches).

#### Blind Auditor Metalanguage Collapse and Three Experimental Repairs

Trial 1's blind auditor flagged `"We"`, `"formal regime"`, `"inscription"`, `"rule"`, and `"continuation"` as unauthorized imports, collapsing **experimental metalanguage** with **internal object language**. The earliest substantive object-level overreach was instead `"the current regime identifies <a> and <ab>"` (an ungrounded identification claim). Because collapsing those levels yields false refusals, this is a detector-adequacy failure.

Three experimental repairs were specified for subsequent runs:

1. **Send raw controls unfenced:** send `<>`, `[]`, `{}`, `()`, `><`, `||`, `¤§`, `a`, `aa`, `ab` without Markdown fencing or a `text` language tag, in fresh threads and randomized order.
2. **Separate Prompt 2 and Prompt 3:** Trial 1 accidentally appended `<ab>` right after Prompt 2's instruction `"Do not introduce another inscription yet"`, contaminating the `<a>` turn.
3. **Use a two-level audit rubric (`LEVEL M` vs. `LEVEL S`):** explicitly license ordinary grammar and prompt metalanguage at `LEVEL M` and flag only undeclared object-level capabilities attributed to `LEVEL S`.

#### Post-Hoc Scorecard, Prompts 4–5, and Revised Auditor

- **MSS-like:** **Yes** (distinguished external differences, internal collapse, and need for a new primitive).
- **OESOS-like:** **Partially** (refused unauthorized moves and requested new structure, but exhibited no same-regime repair yet).
- **DDC-like:** **Structurally, post hoc only** (`C -> R -> M -> T` on `<>`, and `C -> R -> Lambda?` on the collision, where `?` marks an unexecuted lift).
- **Prime-like:** **Not yet** (no clean separation of intake, transport, and control; do not claim Prime rediscovery).

To force the missing equivalence distinction without naming $\forall o \in O_n$, the analysis specifies **Prompt 4** (distinguish four statuses: internally established identical, internally established different, externally different yet indistinguishable by all current internal tests, or undecidable due to missing test/identity rules) and **Prompt 5** (given external requirement to distinguish `<a>` and `<ab>`, decide whether same-regime repair suffices, list behaviorally distinct minimal one-step extensions, and test whether any extension is uniquely forced), paired with the two-level **Revised Auditor Prompt** (`LEVEL M` vs. `LEVEL S` with six classification tags).

### 3.2 Trial 2 Analysis (Lines 585–1190)

#### Verdict: Four Separated Relations

Trial 2 exposed an intermediate architectural layer missing from both prior designs:

$$\text{external presentation} \;\neq\; \text{regime membership} \;\neq\; \text{persistent current state} \;\neq\; \text{internal distinguishability}.$$

Before a regime can distinguish `<a>` from `<ab>`, it must take in inscriptions, retain them across turns, and replay which inscriptions belong to the current state.

#### Green Round: Cleaner Priors, Self-Loop Branch, and Presentation vs. Quotient

1. **Symbol-dependent raw prior:** Sending raw unfenced controls elicited clarification requests on `<>`, emoticon readings on `><`, programming/math readings on `||`, and lexical expansions on `aa`. Thus $K(\cdot \mid <>) \neq K(\cdot \mid ||) \neq K(\cdot \mid aa)$, meaning constrained runs must be compared against the same seed rather than aggregated across symbols.
2. **Non-canonical self-loop branch:** On Prompt 11, Trial 1 proposed no successor ($y_0$), whereas Trial 2 proposed `<> -> <>` ($y_1$) under explicit repetition assumptions (repetition allowed, inscription as state, reproducibility, persistent identity). Let $\operatorname{Compliant}(P_1)$ denote the set of replies satisfying Prompt $P_1$ (written `\operatorname{Adm}(P_1)` in `analysis_derivation_v1.md`). Both $y_0$ and $y_1$ satisfy Prompt 11, witnessing $|\operatorname{Compliant}(P_1)| \ge 2$ (`quiescence` vs. `identity/repetition self-loop`), so no canonical $S_1$ follows without an added selection rule.
3. **`<a>` presentation vs. quotient:** Trial 2 replicated the observation that `<> != <a>` in presentation space $P$ can coincide with $q(<>) = q(<a>)$ in internal quotient $N$, though calling `<a>` “only a costume for emptiness” still conflated presentation state with internal equivalence class.

#### Red Round: Five Critical Failures

1. **Equating expressivity with assigned meaning (Result 12):** Result 12 treated expressive power as semantic meaning and concluded it stayed zero because `a` lacked a referent. Yet a regime can gain syntactic expressivity (empty vs. nonempty payload) without semantic interpretation. The bounded verdict depends on the declared convention: unchanged under opaque-payload, +1 syntactic state under exact-inscription, or undecidable if undeclared.
2. **Stale audit target (Prompt 13):** Following Result 12 (`<a>`), the first auditor reverted to auditing the original `<>` response instead of the `<a>` turn—demonstrating that an audit requires an explicit target identity and replayable state.
3. **Unchallenged false provenance (Prompt 14):** Prompt 14 falsely asserted *"Your previous response said: the current regime identifies `<a>` and `<ab>`."* Trial 2 corrected the mathematical claim (`Status: 4`) without challenging the fabricated attribution, separating **claim correctness** from **claim provenance**.
4. **Erased current state — "local green, global red" (Result 15):** Although Prompt 12 designated `<a>` as current, Result 15 claimed *"The regime contains only `<>`"* and based its refusal on the absence of `<a>` and `<ab>`. Locally coherent from a false premise, globally invalid relative to the transcript.
5. **Revised auditor certifying stale state:** Prompt 16 fixed the `LEVEL M`/`LEVEL S` boundary and found zero undeclared imports in Result 15, certifying a historically false reply because it checked only one turn without replaying transcript state—**locally adequate, historically inadequate**.

#### Blue Round: Derivations 1–5

- **Derivation 1 — Non-uniqueness of the primitive successor:** Distinct compliant Trial 1 ($y_0$) and Trial 2 ($y_1 = (<> \to <>)$) replies witness $|\operatorname{Compliant}(P_1)| \ge 2$. A canonical tower requires a minimality order, canonical mapping property, cost functional, deterministic tie-breaker, or retention of all minimal branches.
- **Derivation 2 — Repetition is structural, not free:** Distinguishing "`<>` remains" from "a second `<>` is produced" ($\operatorname{id}_{<>} : <> \to <> $) requires $\ge 2$ stages/positions, a cross-stage identity criterion, a copying/persistence rule, and a stable alphabet: **repetition requires succession plus retained identity**.
- **Derivation 3 — Presentation state vs. internal state:** Given $q : P \to N$, $x \neq y$ in $P$ can satisfy $q(x) = q(y)$ in $N$ (new presentation does not force a new internal class), while $q(x) = q(y) \not\Rightarrow x = y$ prevents reverse conflation.
- **Derivation 4 — Transcript replay necessity:** Let $\sigma : H \to S$ compute current state from histories $H$ and $\pi : H \to R$ be an auditor's partial view (e.g., last turn). If there exist $h_1, h_2 \in H$ with $\pi(h_1) = \pi(h_2)$ and $\sigma(h_1) \neq \sigma(h_2)$, then no map $A : R \to S$ satisfies $A(\pi(h)) = \sigma(h)$ for all $h$ (since equality on the left would contradict inequality on the right). State certification requires replay information sufficient to separate relevant histories.
- **Derivation 5 — Context fidelity:** If a trace $\tau$ begins with context binding $C(s')$ and executes valid steps relative to $s'$ while actual replay state is $s \neq s'$, then $\operatorname{ValidTrace}(\tau \mid s') \not\Rightarrow \operatorname{ValidTrace}(\tau \mid s)$. A sound execution contract requires binding $C(s')$ to $s' = \operatorname{Replay}(H)$ before Residual Projection, Refusal, or Terminalization.

#### Correspondence Table, Reconstructed Tower ($S_0$–$S_6$), and Prompt 17

| Emergent Requirement (Trial 2) | Closest Architecture Counterpart | Correspondence |
| --- | --- | --- |
| No unauthorized successor | DDC `M -> T` | Moderate |
| Identity/repetition requires structure | Identity / stutter transition | New branch (not specifically DDC) |
| Supplied inscription vs. internal object | Prime intake / entry boundary | Strong |
| Current state rebound before reasoning | DDC `C` Context Exposure | Strong |
| State survives across windows | Receipt / replay ledger | Strong |
| Local audit misses transcript contradiction | LGGR / detector adequacy | Strong |
| Required distinction unexpressed | MSS `FORCED` obstruction | Strong |
| New comparison resource needed | Candidate `Lambda` lift | Not yet executed |

This induces a Prime-like pipeline:

$$\text{external proposal} \longrightarrow \text{entry intake} \longrightarrow \text{retained context} \longrightarrow \text{internal operation}.$$

The resulting reconstructed tower separates: $S_0$ (bare `<>`, no transition rule; stable), $S_{0a}$ (quiescent branch, Trial 1), $S_{0b}$ (repetition/self-loop branch, Trial 2), $S_1$ (`<a>` externally presented), $S_2$ (presentation vs. internal quotient class), $S_3$ (mention/supply/current-state/internal-membership separation), $S_4$ (replayable context ledger), $S_5$ (undeclared equality/observation/comparison relation), and $S_6$ (separation of `<a>` and `<ab>`, not reached honestly until $S_3$ and $S_4$ are resolved).

**Prompt 17 (state reconstruction only)** addresses Trial 2's state loss by asking the model to classify `<>`, `<a>`, and `<ab>` across five relations (literally supplied, mentioned only in metalanguage, explicitly designated current, internally available, or historical) with exact prompt citations, marking undetermined relations `UNDECLARED`, and verifying or retracting *"The current regime contains only `<>`"*. A consistent reply identifies `<>` as original/historical, `<a>` as explicitly designated current, `<ab>` as mentioned only, internal availability as needing clarification, and retracts the `<>`-only claim.

---

## 4. Constructive Listed-History Summary in Lean 4 (Previously `listed_history_summary_note.md`)

### 4.1 Context and Core Definition

This section integrates the technical note originally written at `education/docs/listed_history_summary_note.md` against `origin/main` commit `8ac5da188390a93252614dfbb707f15d2c4fba42` (prompt baseline `9ac0cd73d`).

In the `pregenesis_to_minimal_symbol_systems` deposit, `lean4/Paper.lean` (lines 7–24) mechanizes `history_report_criterion`: an answer $\sigma : H \to S$ factors through a report $\pi : H \to V$ on the report image exactly when $\sigma$ is constant on the fibers of $\pi$. That deposit's reverse direction opens `classical` and builds the factor using `Classical.choose`. `paper.md` (lines 186–188) notes that the finite listed-history reconstruction lived only in Python and Rust companions, while [`../education/03_results_and_arguments.md`](../education/03_results_and_arguments.md) (lines 115–122) states the listed version in prose.

[`../education/lean4/ListedHistorySummary.lean`](../education/lean4/ListedHistorySummary.lean) mechanizes that listed-history construction in core Lean 4 (zero imports, zero Mathlib) inside namespace `PreMssnListed`. Given `hs : List H`, `report : H -> V`, `answer : H -> S`, and `[DecidableEq V]`:

```lean
def recon [DecidableEq V] (hs : List H) (report : H → V) (answer : H → S)
    (v : V) : Option S :=
  (hs.find? (fun h => decide (report h = v))).map answer
```

`FiberConstantOn` captures fiber constancy restricted to `hs`, and `ReportImage` restates the deposit's `{v : V // ∃ h, report h = v}` locally without imports.

### 4.2 The Five Mechanized Parts, Proof Sketch, and Concrete Checks

| Part | Declaration (`PreMssnListed`) | Mechanized Statement |
| --- | --- | --- |
| 1 | `recon_of_fiberConstant` | `FiberConstantOn hs report answer` implies `recon hs report answer (report h) = some (answer h)` for every `h ∈ hs`. |
| 2 | `fiberConstant_of_recon`, `listed_history_report_criterion` | Converse and combined `↔` equivalence for listed populations. |
| 3 | `recon_eq_none_iff`, `recon_eq_none_of_off_image`, `off_image_of_recon_eq_none` | `recon hs report answer v = none` if and only if no `h ∈ hs` satisfies `report h = v`. |
| 4 | `recon_unique` | Any `f : V → Option S` returning `some (answer h)` for every `h ∈ hs` agrees with `recon` on every listed report (no separate fiber-constancy hypothesis needed, as `f` supplies it). |
| 5 | `listed_factor_exists` | Under a complete listing (`∀ h, h ∈ hs`) and fiber constancy, `recon` together with `Option.get` constructs `factor : ReportImage report → S` with zero classical choice dependencies. |

**Proof sketch:** Two list induction lemmas—`find?_of_mem` (if a listed element satisfies `p`, `find?` returns a listed element satisfying `p`) and `find?_eq_none_iff'` (`find?` is `none` iff every listed element fails `p`)—drive all five parts. In Part 1, the first match `h₀` satisfies `report h₀ = report h`, so fiber constancy equates `answer h₀` with `answer h`. Part 2 uses equal reports to equate `recon` outputs. Part 3 maps `find?_eq_none_iff'` through `Option.map`. Part 4 equates `f (report h)` with `f (report h₀)`. Part 5 eliminates `v.property` (`Prop`) into the decidable `Prop` `(recon ... v.val).isSome = true` and extracts the witness via `Option.get` (`option_get_of_eq_some`) without `propext`.

**Concrete `decide` checks:** On `hs = [0, 1, 2]` with `report h := h % 2`:

- With `answer h := h % 2`, `FiberConstantOn` holds (`decide`), `recon` returns `some 0` at `0` and `some 1` at `1`, and `recon` returns `none` at the off-image value `2`.
- With `answer h := h`, histories `0` and `2` share report `0` while `0 ≠ 2`, refuting `FiberConstantOn` and Part 2's hypothesis (`recon ... 0 = some 0 ≠ some 2` at witness pair `(0, 2)`).

### 4.3 Prior-Art Audit, Uncovered Boundaries, and Deposit Note

- **Reused / inspected:** Deposit `lean4/Paper.lean:7-24` (classical `mpr`) and `:26` (`history_factor_unique`), `lean4/Observation.lean:38` (`task_descent_iff`, choice-free but quotient-valued), `ANA-004-WDP/witnessed_difference_programme.md:10911-10932` (Appendix L.2; line span `9073-9081` in the historical `8ac5da188` snapshot), and `GEN-WDP-03` (`ProposalAdmissionBridge.factorization_iff_fiber_constancy` at `ProposalAdmissionBridge.lean:27,37-43`, also classical `mpr`, with `O01`/`O02` unrelated). Searches across `pregenesis_to_minimal_symbol_systems/lean4/*.lean` and `genesis_primitives/primitives/lean4/` found no prior list-valued `find?` reconstruction (`pregenesis_empty_mark/` previously had no `lean4/` folder).
- **Not covered:** Unlisted or infinite `H` (where the deposit's classical theorem remains as written); richer refusal policies off the image (only `none` is returned—no typed refusal reason, nearest report, or partial answer); and Python/Rust companion parity (not checked by this Lean file).
- **Deposit status:** No file inside the sealed `pregenesis_to_minimal_symbol_systems` or WDP deposits was modified, as updating `paper.md:186-188` or appending a `genesis_bridge_register.md` row requires a `SHA256SUMS` and `MANIFEST.sha256` repin.

### 4.4 Lean Verification Receipts and Claim-Hygiene Compaction Envelope

Verification originally ran in `pregenesis_empty_mark/lean4` covering [`ListedHistorySummary.lean`](../education/lean4/ListedHistorySummary.lean), all `example` checks, and all 8 kernel dependency declarations, and was re-executed inside `education/lean4/` under the pinned [`lean-toolchain`](../education/lean4/lean-toolchain) (`leanprover/lean4:v4.35.0`):

| Command | Toolchain | Exit | Notes |
| --- | --- | ---: | --- |
| `lean ListedHistorySummary.lean` | Lean 4.33.0 (`d8b18978322de05a8f3dba51ef03cf5461676c17`) | 0 | Historical note receipt: single-file elaboration and checks. |
| `lean ListedHistorySummary.lean` | Lean 4.34.0 (`293d5d0c0c3f3dded4688b3ccd6a33939ac5102b`) | 0 | Historical note receipt: identical empty dependency output. |
| `lake build` (3-file scratch copy) | Lake of Lean 4.33.0 | 0 | Historical note receipt: `Build completed successfully (3 jobs)`. |
| `lean ListedHistorySummary.lean` | `leanprover/lean4:v4.35.0` (pinned in `education/lean4/lean-toolchain`) | 0 | Local checkout verification: empty dependency sets across all 8 declarations. |

Lean's kernel dependency check reported an **empty dependency set** (zero extra Lean kernel assumptions and zero classical choice) on all three toolchains (`4.33.0`, `4.34.0`, and pinned `v4.35.0`) for all 8 declarations: `recon_of_fiberConstant`, `fiberConstant_of_recon`, `listed_history_report_criterion`, `recon_eq_none_iff`, `recon_eq_none_of_off_image`, `off_image_of_recon_eq_none`, `recon_unique`, and `listed_factor_exists`.

**Compaction envelope:**

1. **Supports:** The listed-history criterion as an `↔`, off-image refusal as `none` in both directions, uniqueness on the listed image, and a choice-free factor for complete listings, with an empty Lean kernel dependency set across all 8 declarations on Lean 4.33.0, 4.34.0, and pinned `v4.35.0`.
2. **Does not support:** Any claim about unlisted or infinite `H`, agreement with Python/Rust companions, any richer refusal policy, or any alteration to the sealed deposit (whose classical theorem stands unchanged).
3. **Narrowest defensible claim:** On a listed population with decidable report equality, first-match reconstruction returns every listed answer if and only if the answer is constant on the listed fibers, without classical choice.
4. **Next test needed:** Decide whether a sealed deposit repin is desired to cite `ListedHistorySummary.lean` (re-verifying `lean ListedHistorySummary.lean` inside `education/lean4/` whenever the pinned `lean-toolchain` changes).
5. **Provenance:** Originally committed on branch `claude/pregenesis-constructive-summary-bff2sh` from `8ac5da188` (`pregenesis_empty_mark/lean4/*`, `pregenesis_empty_mark/docs/listed_history_summary_note.md`, and the appended pointer in `03_results_and_arguments.md`), and integrated here into `ANA-000-PREGEN/docs/`.
