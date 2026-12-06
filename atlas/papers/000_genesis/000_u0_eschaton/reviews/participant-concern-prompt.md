Continue the existing U0 research program with one bounded investigation:

**When an encounter introduces or revises a concern, what changes in the questions available to a participant, the comparisons worth making, and the interventions that can address the concern?**

Our longer ambition is a mathematics that can account for relational participation and personal experience. This pass should make one concrete advance while keeping that larger question visible.

## 1. Recover the current position before changing anything

Read the repository instructions and locate the current versions of:

- `u0/U0_CURRENT.md`
- `u0/participation/README.md`
- `u0/participation/Participation.lean`
- `u0/participation/example.py`
- Any directly relevant modules, experiments, or notes added since those files were last reviewed.

Treat the current repository as authoritative. Paths and implementations may have changed.

Identify what is already established about report adequacy, indistinguishable reports, role-indexed questions, changes of vocabulary, participant revision, available interventions, and histories with identical endpoints.

Reuse existing results. Another proof that an insufficient report cannot determine its target is useful only if it resolves a genuinely new issue.

Start with a concise statement of:

1. What U0 currently represents.
2. Which relevant claims are proved or computationally checked.
3. Which parts are supplied by definitions or stipulated policies.
4. The smallest remaining gap this investigation could address.

Then proceed with the work without waiting for routine implementation decisions.

## 2. Read these sources selectively

Extract at most two useful ideas from each source, with their assumptions and limitations. Record exact sections or pages for claims we reuse. Distinguish the authors’ proposals, their demonstrated results, and our proposed U0 interpretation.

Use legally accessible publisher, author, or institutional copies. If full text is inaccessible, state what was actually read and continue with the accessible material.

### Priority A — Stepney and Hickinbotham: recognizing novelty may require new measures

**On the Open-endedness of Detecting Open-endedness**, *Artificial Life* 30(3), 390–416, 2024.

Author page:
https://www-users.york.ac.uk/~ss44/bib/ss/nonstd/artl23.htm

DOI:
https://doi.org/10.1162/artl_a_00399

Code and data documentation:
https://pure.york.ac.uk/portal/files/76644523/Measuring_Stringmol_code_and_data_documentation.pdf

Read for this question:

**When does an existing measure cease to reveal the organization or significance of what a system is doing, and what justifies introducing another measure?**

Keep distinct:

- New values of existing variables.
- New combinations allowed by an existing grammar.
- New variables or comparisons needed by an investigator.
- A stronger claim that no fixed encompassing description is possible.

Inspect the documentation before considering a reproduction. A long Stringmol simulation campaign is outside this pass.

### Priority B — Kofman and collaborators: disagreements about life and its descriptions

**Defining Life: A Conversation**, 2026.

Publisher page:
https://rosa.uniroma1.it/rosa04/organisms/article/view/19492

Open PDF:
https://rosa.uniroma1.it/rosa04/organisms/article/download/19492/17451

Focus on the exchanges concerning:

- Constraint closure and self-production.
- Changing state spaces and rules.
- The observer’s contribution to descriptions.
- Susan Stepney’s remarks about self-reference, open change, and narratable descriptions.

Preserve disagreements that matter. Do not compress the conversation into a consensus definition of life.

Ask which proposal gives us an operational distinction that the current U0 example cannot yet represent.

### Priority C — Misawa and collaborators: apparent propagation and information routing

**Awake cortex stabilizes traveling waves for global and reliable information routing**, *iScience*, 2026.

Publisher:
https://www.sciencedirect.com/science/article/pii/S2589004226021061

DOI:
https://doi.org/10.1016/j.isci.2026.116728

Bibliographic record:
https://pubmed.ncbi.nlm.nih.gov/42472099/

Read for the distinction between:

- An observable traveling pattern.
- Directional predictive information associated with that pattern.
- Evidence that a particular interaction carries a consequence.

Separate simulated mechanisms, neural observations, statistical measures, and causal interpretations. Identify any useful measurement principle without treating it as a demonstration of first-person experience.

### Mathematical reference, only if needed

If the investigation uses “global section,” contextuality, or failed gluing, consult:

**Abramsky and Brandenburger — The Sheaf-Theoretic Structure of Non-Locality and Contextuality**

https://arxiv.org/html/1102.0264v7

Specify which local objects, restrictions, compatibility conditions, and global objects are involved. Keep absence of a particular global valuation distinct from absence of a mathematical account of the whole construction.

## 3. Use Duan’s work as a comparison case

Relevant repositories:

https://github.com/YucongDuan/COSMOGENESIS

https://github.com/YucongDuan/DIKWP-ARCHEFIELD-6.1.1

The source is packaged inside their delivery ZIP files. The corresponding PDFs are:

- `new_physical_history_of_universe_v01_20260803.pdf`
- `dikwp_archefield611_report_cn_v01_20260729.pdf`

Locate existing copies before downloading duplicates.

Retain potentially useful questions about consequential difference, transformation invariants, changing descriptions, and constraint maintenance. Verify any finding from the previous review that you reuse.

The prior review identified these specific issues:

- `emergent_geometry()` begins with three-dimensional coordinates and Euclidean distances.
- `constraint_life()` grants scheduled increases in scalar repair capacity at predetermined environmental changes; it does not demonstrate the creation of new state spaces or executable rules.
- `record_arrow()` scores majority agreement as recoverability. A constant all-zero record can receive a perfect score while failing to distinguish two possible source values.
- ARCHEFIELD’s perfect context-aware hidden-law score uses the actual generating rule.
- Its ledger inserts numerical claims separately from the executed experiment outputs. The runner also checks selected numerical results, but the ledger assertions do not directly consume those results.

Inspect only the examples relevant to this investigation. We do not need another comprehensive audit of both repositories.

Carry forward the useful distinction between an executable illustration, a proved consequence, an empirical finding, and an interpretation.

## 4. Choose one finite investigation in the existing participation example

Prefer extending the twins’ rehearsal through one complete cycle:

1. The audience laughs.
2. The performer introduces or revises a concern about the delivery.
3. The partner offers, modifies, or declines an intervention.
4. The pair determines what the offered intervention can distinguish.
5. A retake produces an observable result.
6. The performer accepts, revises, or withdraws the concern, or introduces a distinction the current vocabulary does not express.

Keep these questions separate:

- Did the audience laugh?
- Which cue predicts the entrance?
- What delivery are the participants trying to achieve?
- Did the retake address the performer’s concern?

The model must permit a timing prediction to succeed while the performer finds the delivery unsatisfactory. It must also permit the same description—such as “heckling”—to support different decisions under different aims.

Treat testimony as a contribution that can change the inquiry. Its value is not exhausted by whether an outsider can independently certify the feeling.

Propose a precise, local account of **relevance to this rehearsal**. Explain what makes a participant’s contribution consequential within the model. Keep open the broader question of significance that does not change overt behavior.

Distinguish:

- Relabeling an existing comparison.
- Activating a question at a stage predetermined by the model author.
- A participant’s move changing which comparison the interaction pursues.
- Explaining how the participant first acquired the distinction.

The first three can be studied in a finite prototype. Success there does not by itself establish the fourth.

## 5. Derive the available test from its ingredients

Where the current implementation uses a prediction lookup table, consider replacing it with the smallest explicit response laws and observation maps needed for this case.

Keep separate:

- Rival explanations.
- Available interventions.
- The question applied to the predicted outcome.

For a deterministic finite example, one possible interface is:

\[
\operatorname{prediction}(p,c,q,h,i)\in\operatorname{Answer}(p,c,q).
\]

An offered intervention separates two explanations for a question when their predicted answers differ.

Use the existing cue example if it still exposes a gap. Under clearly declared toy response laws:

- Changing only the lean can separate lean-following from beat-following.
- Shifting both cues equally can fail to separate them.
- Shifting both cues by different amounts can separate them under exact timing while failing under the coarse question “Was it later?”

Identify which of these facts already follows from existing U0 results.

Choose **one principal new result or obstruction**. Supporting examples should clarify that result rather than inflate the theorem count.

Any learner or decision procedure must receive only its declared observations. Keep the simulator’s hidden generating condition separate from what the participant or learner can access.

A finite candidate space is acceptable as explicit local modeling data. It is not an assertion that reality has a universal state space or external observer.

## 6. Have an adversary try to break the interpretation

Use an independent reviewer if available. Ask for the smallest counterexample to the strongest proposed claim.

In particular, check:

- Does a larger datatype merely make the intended conclusion true by construction?
- Could a constant or irrelevant report receive a successful score?
- Is a hidden answer supplied to the procedure being evaluated?
- Is a scheduled advantage presented as discovered adaptation?
- Is participant disagreement or withdrawal actually preserved?
- Does a new question change anything represented in the interaction?
- Are proof or execution results attached to the claims they support?

Also construct or describe an ordinary fixed-program realization of the finite protocol. Determine exactly which stronger claims remain unsupported even if that realization reproduces every modeled behavior.

That rival is a useful control. The investigation does not need to defeat every fixed-program representation to establish a worthwhile result about participation.

If the proposed distinction cannot be represented without substantial redesign, report the precise obstruction and the smallest additional interface needed. Do not force a positive theorem merely to complete the task.

## 7. Integrate the result with minimal file growth

Prefer updating the existing participation note, Lean module, Python example, and `U0_CURRENT.md`.

Keep reading notes and unresolved fragments in the existing research-note structure. If none exists, add one compact note. Use links and precise source references instead of copying whole papers, repositories, or repeated summaries into U0.

Preserve original source records. Do not launch a cleanup or deletion campaign during this investigation.

Use the repository’s pinned Lean toolchain. Report the compilation and checks actually performed, including relevant axiom reports where applicable. Preserve a clear distinction between generated outputs and independently checked certificates.

The final response should contain:

1. **English:** What we learned, including the participant’s role.
2. **Mathematics:** The central definition, result or counterexample, with assumptions.
3. **Lean and Python:** What changed and what was actually verified.
4. **Evidence status:** Separate PROVED, CHECKED, ASSUMED, and OPEN claims.
5. **Literature:** Which specific idea each source contributed, and which attractive claims we declined to adopt.
6. **Remaining question:** One question worth investigating next.

Complete this unit and stop. U0 can continue indefinitely as a research program; this pass should leave a small, intelligible result that we can discuss before choosing its successor.