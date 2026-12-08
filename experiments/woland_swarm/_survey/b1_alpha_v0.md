# B1 survey — Alpha / GENESIS-007 / omega_engine_v0

**AuthorityEffect:** None.
**authorized_by:** None.
**Terms:** This note `holds_on` only the files opened below and the `experiments/anomalon/MASTER_FILE_LIST.tsv` rows those paths occupy. It `supplies_terms` for a later losing-ideas register. It is not a `Receipt` that anything may be promoted, merged, or deleted.
**Scope:** This seat did not read all 2622 indexed files. It did not compile Lean, did not run pytest, and did not open the Alpha harness or the governed-swarm tree.

Losing items below are claim-items. `finding_count` counts those items, not files.

## Indexes opened

### `experiments/anomalon/architecture_review/099_project_anomalon/README.md`

- Lines 10–15 name the reading order. Line 12 points at `self_derivation_sigma_omega.md` for signature, packet complex, profile perception, and growth only while authority effect stays `None`.
- Line 45: the self-derivation note still names ENC-1252, ENC-1253, and ENC-1254, which that note marks absent, and it still points at `008_omega_engine_master.md` and `_tables_of_contents.md` as if they sat beside the file.
- Lines 50–55 fence what the index supports. The index does not itself assert an encyclopedia status.
- Disposition: does not lose as its own item. It is a witness for items 5 and 6.

### `experiments/anomalon/MASTER_FILE_LIST.tsv`

- Header row names `scope_group`, `top_subfolder`, `repo_rel_path`, `extension`, `bytes`, `file_kind`, `sha256`.
- Rows for `omega_engine_v0` are the 15 paths under that directory (index lines 2245–2259 in the grep of this file).
- A search of this TSV for `ENC-1252`, `008_omega_engine_master`, `_tables_of_contents`, `GttcQBridge`, and `Paper007FSRLocalContext` returned no rows.
- The directory listing of `experiments/anomalon/architecture_review/099_project_anomalon/` shows `README.md`, `self_derivation_sigma_omega.md`, `self_maintaining_reasoning_architecture.md`, and the two numbered subtrees. It does not show `008_omega_engine_master.md` or `_tables_of_contents.md`.
- Disposition: index witness. Not a losing item.

### `experiments/anomalon/omega_engine_v0/_textbooks/000_grounding_analysis.md`

- Lines 7–21 list Layer A citations (Hodge, Born weights, monotone defect descent). This seat did not open Papers 000–007a, so those citations stay unchecked.
- Lines 25–43 mark perception functor, free-forgetful adjunction, QUIP, SBE density matrix, purity tracking `P = Tr(ρ²)`, and healing-purity monotonicity as Layer B, not in Papers 000–007a. Line 31 says QUIP needs independent validation. Line 37 says healing-purity monotonicity combines a defect citation with an entropy inequality.
- Lines 61–67 repeat that the perception functor, QUIP, the SBE density matrix, and healing-purity monotonicity need validation.
- Lines 71–77 then say about three fifths of the paper is Layer B and that the Layer B constructions are sound.
- Lines 90–95 say 013A is now properly grounded and that there is no overstating.
- Witness: the same file both withholds validation (lines 31, 37, 61–67) and closes by calling the constructions sound and the paper grounded (lines 77, 90–95). The closure does not follow from the table.
- Disposition: loses, as the closure sentence of items 1, 2, and 3.

## 1. Layer B f64 SBE purity and entropy — loses

### `experiments/anomalon/omega_engine_v0/_textbooks/002_the_forge.md`

- Lines 90–95 set `ρ_SBE = Diag(exp(-H¹_initial))` inside `act_perception`.
- Lines 131–137 define `ρ_SBE` as a diagonal mixture with weights `exp(-H¹_prior)`.
- Lines 296–357 state Theorem 3A.1: each healing iteration raises purity, `P_{k+1} ≥ P_k`, and end the paragraph with a proof mark. The argument cites monotone defect descent, then says von Neumann entropy falls as weight concentrates, then says purity rises as entropy falls by appeal to an entropy continuity inequality.
- Lines 323–328 of the same algorithm emit a warning when purity falls. The algorithm therefore already treats a purity drop as a reachable step.
- Lines 319–322 regenerate a stuck section by an external call. That step is outside the cited monotone-descent hypothesis.

### `experiments/anomalon/omega_engine_v0/_textbooks/textbook.md`

- Lines 105–106 describe `act_healing` as re-generation plus SBE purity tracking.
- Lines 266–268 define entropy as a non-integer scalar on a closed interval, normalized by a non-integer constant, and set decidability to one minus that entropy.
- Lines 291–296 route purity and entropy through `sbe_density_matrix()`.
- Lines 787–788 store `entropy_history` and `purity_history` as `Vec<f64>`.

### `experiments/anomalon/omega_engine_v0/_textbooks/textbook_sbe_density_matrix.md`

- Lines 457–461: `SBEConfig.coherence_threshold` and `entropy_threshold` are `f64`, with non-integer defaults written beside the fields.

### `experiments/anomalon/omega_engine_v0/_textbooks/textbook_sbe_density_matrix_demo_worked_example.py`

- Line 44 builds the bigram matrix as `np.float64`.
- Line 54 takes a non-integer `epsilon`.
- Lines 108–135 compute purity as `Tr(ρ²)`, entropy as a sum of `λ log λ`, and `entropy_bits` by dividing by a logarithm. Line 110 clips negative eigenvalues. Those operations are display-float numerics, not `fractions.Fraction` grades.

### `experiments/anomalon/omega_engine_v0/unified_trace_system.md`

- Lines 24–37 and 69–78 store `perception.entropy`, `sbe.purity`, and `sbe.entropy_bits` as non-integer display literals. Line 75 writes purity as `Tr(ρ²)` with a pure-state endpoint at the integer 1. Line 69 says the carrier is a 28 by 28 matrix.
- The trace path `.intelligence/.knowledge/unified_oe_trace.jsonl` (line 7) is not a row this seat opened. The schema text is what this seat holds.

### `experiments/anomalon/omega_engine_v0/unified_narrative_system.md`

- Lines 47–55 and 91–99 require Forge and Sieve checkpoints to record purity and `entropy_bits` as non-integer display values on a 28-eigenvalue carrier.
- Lines 159–163 repeat purity `Tr(ρ²)` and entropy `-Tr(ρ log₂ ρ)`.

### Witness against Theorem 3A.1

Fixed diagonal carrier of dimension 3, trace 1. Exact weights, exact purity:

- State A: `(1/2, 1/2, 0)`. Purity `Tr(ρ²) = 1/2`. Shannon entropy in bits is `1`, because `-2 · (1/2) · log2(1/2) = 1`.
- State B: `(7/10, 3/20, 3/20)`. Purity `= (7/10)² + 2 · (3/20)² = 49/100 + 18/400 = 214/400 = 107/200`.
- `107/200 - 1/2 = 7/200 > 0`, so purity of B is strictly above purity of A.

Shannon entropy of B in bits is `(7/10) log2(10/7) + (3/10) log2(20/3)`. That quantity is above `1` if and only if `5^10 · 8 > 7^7 · 27`. Both sides are integers: `78125000 > 22235661`. So entropy of B is above entropy of A while purity of B is above purity of A.

A step from B to A therefore lowers entropy and also lowers purity. The claimed link “entropy down, purity up” does not hold on this carrier. The continuity inequality cited in the forge paragraph bounds an entropy gap. It does not supply `P_{k+1} ≥ P_k`. The warning branch at forge lines 327–328 is the same gap inside the algorithm.

What this supports: on these Terms, Layer B SBE purity and entropy, as written with `f64` histories and a monotone purity claim, lose.
What it does not support: a replacement density-matrix implementation, or a check of any Layer A citation whose paper was not opened.
Narrowest claim: the opened texts grade purity and entropy with non-exact scalars and state a monotonicity step the fraction witness rejects.
Next check: an exact `fractions.Fraction` spectrum on a declared finite carrier, with no `f64` in the grade.

## 2. QUIP — loses

### `experiments/anomalon/omega_engine_v0/_textbooks/002_the_forge.md`

- Lines 97–101 score `QUIP = ||discretization_error||₁` and flag when the score exceeds an unstated threshold.
- Lines 113–123, Definition 2.1: `QUIP(s)` sums an L1 distance from `s(v)` to `round(s(v))` over fibers marked continuous. The text calls this a new contribution.
- No integer or `fractions.Fraction` threshold is declared. No independent check is attached.

### `experiments/anomalon/omega_engine_v0/_textbooks/000_grounding_analysis.md`

- Line 31 and line 63: QUIP is a new metric that needs validation. That row disagrees with the closure at lines 77 and 90–95.

### `experiments/anomalon/omega_engine_v0/_textbooks/textbook.md`

- Line 99 injects QUIP in `act_perception`.
- Lines 776–808 expand the same acronym as a different object: `QuipState` with `entropy_history: Vec<f64>`, `purity_history: Vec<f64>`, and a phase label `Crystallizing` when three successive entropy samples fall. A further branch compares an entropy gap with a non-integer cutoff.
- The forge formula (distance to a rounding) and the textbook phase rule (three `f64` entropy steps) are not the same Terms.

### `experiments/anomalon/omega_engine_v0/unified_trace_system.md`

- Line 113 lists a “QUIP SBE” checkpoint as a quantum purity check, with no formula and no threshold.

### `experiments/anomalon/omega_engine_v0/unified_narrative_system.md`

- Line 109 requires a QUIP SBE block when active, again without a formula.

### `experiments/anomalon/omega_engine_v0/_textbooks/004_the_tower.md`

- Line 756 places a QUIP score inside a narrative template. No definition, no Receipt.

Witness: one acronym, three incompatible jobs (rounding penalty, `f64` entropy phase, purity checkpoint), and the grounding file still asking for validation. Disposition: loses.

What this supports: QUIP, as written in the opened files, is not one checked metric.
What it does not support: a repaired QUIP formula.
Narrowest claim: the opened texts do not fix a single exact score, a threshold in `int` or `fractions.Fraction`, or a test.
Next check: one definition, exact arithmetic, and a negative case where the score must refuse rather than flag by a display cutoff.

## 3. Perception functor — loses

### `experiments/anomalon/omega_engine_v0/_textbooks/001_the_omega_engine.md`

- Lines 240–251 ask for a map `P: Text → Presheaf(G)` that preserves composition, is computable, and has an adjoint. The block is marked Layer B.
- Lines 267–271, Definition 2.3: `P(x) = s_x` by extracting a claim about each concept. No naturality square is written.
- Lines 299–309, Theorem 2.4: `P` has a left adjoint `F`, and the text writes `Hom_Presheaf(F(s), t) ≅ Hom_Text(s, P(t))`. If `F` sends a section to text and `P` sends text to a section, the left hom-set asks for `F(s)` as a presheaf object, and the right hom-set asks for `s` as a text object. Both sides are ill-typed against the definitions on lines 255–263.
- Lines 305–309 say the composite `P` after `F` recovers the section, and that an external model call is the computational realization. A general adjunction does not force that composite to be the identity. Witness, finite and standard for the free-forgetful pattern the heading names: the free monoid on a one-element set has underlying word-set `{empty, a, aa, ...}`, which is not that one-element set. The opened text supplies no separate lemma that this particular `P` is a retraction.
- The external-model line does not supply a hom-set bijection or a `Receipt`.

### `experiments/anomalon/omega_engine_v0/_textbooks/002_the_forge.md`

- Lines 32–39 and 71–75 call perception a forgetful functor and mark the pipeline Layer B.
- Lines 158–168, Theorem 2.2: the prose says `P` has left adjoint `F`, then writes `P ⊣ F`. Those two orders are not the same adjunction. Line 168 again states `P(F(s)) ≅ s`, realized by an external model call.

### `experiments/anomalon/omega_engine_v0/_textbooks/000_grounding_analysis.md`

- Lines 29–30 and 62 list the perception functor and the free-forgetful adjunction as constructions, not as Layer A.

Witness: ill-typed hom-sets, opposite adjunction order between forge lines 158 and 160, and an identity-composite claim that the free-monoid forgetful pair rejects. No Lean name for this functor appears in the files opened. Disposition: loses.

What this supports: the perception-functor claims in the opened textbooks are unproved on their own text.
What it does not support: that no future functor on a declared finite carrier could be stated.
Narrowest claim: the opened statements do not type the hom-sets, do not agree on adjoint order, and do not check the composite.
Next check: a finite carrier, a total map both ways, and a counted hom-set equality in `int`, with `AuthorityEffect: None`.

## 4. Auto-CRYSTALLIZED promotion — loses

### `experiments/anomalon/omega_engine_v0/_textbooks/003_the_sieve.md`

- Lines 632–676, `act_consecration`: the verdict set is `CRYSTALLIZED`, `COAL`, `COMPOSTED`. The `CRYSTALLIZED` branch fires when defect is below an unnamed crystallize cutoff and the irreducible defect is `0` (lines 665–667), or, in the prose at 642–645, when defect is below that cutoff and traps passed.
- Those two condition lists already disagree (prose omits the zero-irreducible conjunct that the algorithm requires, and the prose at 682–686 adds trap severity and a novelty check the algorithm block does not apply).
- Lines 679–688: a `CRYSTALLIZED` section is promoted into permanent tower structure and becomes immutable knowledge. The algorithm returns the verdict. No `authorized_by` field, no human rule, no `Receipt`.

### `experiments/anomalon/omega_engine_v0/_textbooks/textbook.md`

- Lines 106–107: `act_consecration` promotes to hardened knowledge if quality passes, then `act_verdict` assigns `CRYSTALLIZED`.

### `experiments/anomalon/omega_engine_v0/unified_trace_system.md`

- Line 61: `CRYSTALLIZED` means promoted.
- Lines 132–138: DPO consumption treats `verdict.verdict == "CRYSTALLIZED"` as the chosen class. The label is the promotion and the training selector. No separate human `Receipt` is in the schema (lines 16–52).

### `experiments/anomalon/omega_engine_v0/unified_narrative_system.md`

- Lines 133–150 require Act VII to write a crystallization artifact. The required fields are motif tables and a file name. `authorized_by` is absent.

### `experiments/anomalon/omega_engine_v0/_textbooks/004_the_tower.md`

- Line 751 names the same three verdict tokens in a narrative template. It does not add a second promotion rule. Not a separate losing item.

Witness: promotion is the verdict branch itself. Under these Terms, `AuthorityEffect` stays `None` and `authorized_by` stays `None`. A machine label must not mint immutable knowledge. The sieve prose and the sieve algorithm also disagree on the conjuncts. Disposition: loses.

What this supports: auto-promotion on the `CRYSTALLIZED` token, as written, loses.
What it does not support: a ban on recording a rejected or composted trace.
Narrowest claim: the opened consecration path writes permanent knowledge without a human `Receipt`.
Next check: store the label as data only, and require an offline human rule before any tower write. That rule is not in the opened files.

## 5. Dangling ENC-1252, ENC-1253, ENC-1254 — loses

### `experiments/anomalon/architecture_review/099_project_anomalon/self_derivation_sigma_omega.md`

- Lines 253–261: a block marked dangling says none of the three identifiers exists in `omega_engine/research/encyclopedia/`, that a repository search had zero hits, and that the carried status is not live encyclopedia state.
- Line 259: ENC-1252, algebraic signature and non-authority law, carried status unverifiable, entry absent.
- Line 260: ENC-1253, packet cochain complex and audit firewall, carried status unverifiable, entry absent.
- Line 261: ENC-1254, lawful growth criterion, carried status unverifiable, entry absent.
- Line 257 says no ENC status may be cited from this section until the entries are minted or the section is retracted. The three bullets are still in the file.

### Index cross-check

- `099_project_anomalon/README.md` line 45 records the same absence.
- `MASTER_FILE_LIST.tsv` has no row whose path contains `ENC-1252`. This seat did not open `omega_engine/research/encyclopedia/`. The monograph’s own lines 253–257 already mark the citations unverifiable. That is enough for these Terms.

Witness: three identifiers cited with a carried high status, in a paragraph that says the entries are absent and must not be cited. Disposition: loses. Counted as one item, the dangling triple, not as three files.

What this supports: citing ENC-1252 through ENC-1254 as live status loses.
What it does not support: a claim that no encyclopedia exists anywhere outside this checkout.
Narrowest claim: inside the opened note and the opened index, the three entries are absent and still printed.
Next check: retract the three bullets, or add real entries. This seat does not mint them.

## 6. Unproved self-derivation — loses

### `experiments/anomalon/architecture_review/099_project_anomalon/self_derivation_sigma_omega.md`

- Line 7 sets status `RELEASED`. Lines 12–19 repeat a published living document at v0.2.1.
- Lines 21 and 32–34 extract the body from `008_omega_engine_master.md` lines 21436–21624. Line 26 links `_tables_of_contents.md`. Neither filename is in the `099_project_anomalon` directory listing, and neither string is a TSV row this search returned.
- Lines 70–76 box a thesis that the engine is derivable from a named stack and that growth is lawful if and only if a typed packet meets the listed fences. Line 76 calls that box a programme statement, not a theorem.
- Lines 116 and 119: nilpotency of `d_Ω` is a requirement, and stop-condition exhaustiveness is `OPEN` (`PL-OE003-4`, `PL-OE003-5`).
- Lines 173–188: nilpotency is imported by analogy, not discharged for a concrete engine carrier, and is `OPEN`. Section 4 still attaches a conditional status whose hypothesis is that same open nilpotency.
- Lines 211–216: the bridge biconditional is a definition. The text says only one direction is mechanized, names `GttcQBridge.lean` and `fiber_constancy_to_surjective_factorization`, and says the converse-shaped lemma leaves its fiber-constancy hypothesis unused. Those Lean paths are not TSV rows this search returned. This seat did not open them, so the names stay citations, not checked symbols.
- Lines 153: `Paper007FSRLocalContext.lean` is cited for a different model, not for `Σ_Ω`. That path is not a TSV row this search returned. Not opened.
- Lines 224–237, Theorem 7.1: the heading says theorem, and the paragraph says the biconditional defines `CanGrow_Ω(L)` rather than a property of a prior notion. Exhaustiveness of the stop list stays `OPEN` (`PL-OE003-5`).
- Lines 100–104 keep `AuthorityEffect` at `None`. That fence does not lose. The derivation claim around it does.

Witness: a released self-derivation whose growth “theorem” is labeled a definition, whose nilpotency and stop-list exhaustiveness are marked open, whose archive paths are not in the index, and whose bridge converse is described as unmechanized. The blue-team box at lines 70–72 still states lawful growth as an if-and-only-if. Disposition: loses.

What this supports: the self-derivation, as a discharged derivation of growth, loses on the opened note.
What it does not support: deletion of the definitional signature, or a change to `AuthorityEffect`.
Narrowest claim: the opened chapter specifies a signature and a fenced seal, and it does not discharge nilpotency, stop-list exhaustiveness, or the growth biconditional as a theorem.
Next check: either retitle Theorem 7.1 as a definition and drop the if-and-only-if thesis, or supply a carrier where `PL-OE003-4` and `PL-OE003-5` are closed. This seat supplies neither.

## Tally

| Item | Loses | Opened paths used |
| --- | --- | --- |
| 1 Layer B f64 SBE purity and entropy | yes | grounding analysis; `002_the_forge.md`; `textbook.md`; `textbook_sbe_density_matrix.md`; demo Python; `unified_trace_system.md`; `unified_narrative_system.md` |
| 2 QUIP | yes | `002_the_forge.md`; grounding analysis; `textbook.md`; `unified_trace_system.md`; `unified_narrative_system.md`; `004_the_tower.md` line 756 |
| 3 Perception functor | yes | `001_the_omega_engine.md`; `002_the_forge.md`; grounding analysis |
| 4 Auto-CRYSTALLIZED promotion | yes | `003_the_sieve.md`; `textbook.md`; `unified_trace_system.md`; `unified_narrative_system.md` |
| 5 ENC-1252 through ENC-1254 | yes | `self_derivation_sigma_omega.md`; `099` README line 45; TSV search |
| 6 Unproved self-derivation | yes | `self_derivation_sigma_omega.md`; `099` directory listing; TSV search |

`finding_count` = 6.

## Claim hygiene for this note

1. What this supports: six losing items, each tied to lines this seat opened, on `AuthorityEffect: None`.
2. What it does not support: a survey of the other 2622-index rows, a Lean check, a pytest check, or a winning replacement artifact.
3. Narrowest claim: on these Terms, the six items lose for the witnesses in the sections above.
4. Next check: exact `fractions.Fraction` grades for any retained SBE scalar, one QUIP definition, a typed finite perception map, a human `Receipt` before any crystallize write, retraction or real entries for ENC-1252 through ENC-1254, and closure or retitling of Theorem 7.1. None of that is done here.

## Directories this seat did not open

Listed by the parent directory listing, not entered for a file read:

- `experiments/anomalon/architecture_review/099_project_anomalon/000_the_alpha_engine_replayable_harness/`
- `experiments/anomalon/architecture_review/099_project_anomalon/000_the_alpha_engine_replayable_harness/alpha_engine/`
- `experiments/anomalon/architecture_review/099_project_anomalon/000_the_alpha_engine_replayable_harness/alpha_engine/tests/`
- `experiments/anomalon/architecture_review/099_project_anomalon/000_the_alpha_engine_replayable_harness/code/`
- `experiments/anomalon/architecture_review/099_project_anomalon/000_the_alpha_engine_replayable_harness/docs/`
- `experiments/anomalon/architecture_review/099_project_anomalon/000_the_alpha_engine_replayable_harness/lean4/`
- `experiments/anomalon/architecture_review/099_project_anomalon/000_the_alpha_engine_replayable_harness/lean4/AlphaEngine/`
- `experiments/anomalon/architecture_review/099_project_anomalon/000_the_alpha_engine_replayable_harness/specs/`
- `experiments/anomalon/architecture_review/099_project_anomalon/001_fully_governed_and_auditable_agentic_ai_systems/`
- `experiments/anomalon/architecture_review/099_project_anomalon/001_fully_governed_and_auditable_agentic_ai_systems/code/`
- `experiments/anomalon/architecture_review/099_project_anomalon/001_fully_governed_and_auditable_agentic_ai_systems/code/comp_assurance/`
- `experiments/anomalon/architecture_review/099_project_anomalon/001_fully_governed_and_auditable_agentic_ai_systems/code/governed_alpha/`
- `experiments/anomalon/architecture_review/099_project_anomalon/001_fully_governed_and_auditable_agentic_ai_systems/code/tests/`
- `experiments/anomalon/architecture_review/099_project_anomalon/001_fully_governed_and_auditable_agentic_ai_systems/code/tests/adversarial/`
- `experiments/anomalon/architecture_review/099_project_anomalon/001_fully_governed_and_auditable_agentic_ai_systems/docs/`
- `experiments/anomalon/architecture_review/099_project_anomalon/001_fully_governed_and_auditable_agentic_ai_systems/docs/adversarial_review/`
- `experiments/anomalon/architecture_review/099_project_anomalon/001_fully_governed_and_auditable_agentic_ai_systems/docs/provenance/`
- `experiments/anomalon/architecture_review/099_project_anomalon/001_fully_governed_and_auditable_agentic_ai_systems/docs/provenance/FOC-034/`
- `experiments/anomalon/architecture_review/099_project_anomalon/001_fully_governed_and_auditable_agentic_ai_systems/docs/provenance/PO-002/`
- `experiments/anomalon/architecture_review/099_project_anomalon/001_fully_governed_and_auditable_agentic_ai_systems/lean4/`
- `experiments/anomalon/architecture_review/099_project_anomalon/001_fully_governed_and_auditable_agentic_ai_systems/lean4/CompositionalAssurance/`
- `experiments/anomalon/architecture_review/099_project_anomalon/001_fully_governed_and_auditable_agentic_ai_systems/lean4/GovernedSwarm/`

Not opened outside the two prosecuted roots: `experiments/anomalon/000_oepfp/`, `001_oelggr/`, `002_oeop/`, `003_oeeis/`, `004_oepciv/`, `005_oewoland/`, `006_oecogops/`, `007_oegov/`, `008_oeos/`, `009_oeops/`, `book/`, `cog_ops/`, `eis/`, `operads/`, `operating_system/`, `pciv/`, `pfp/`, `swarm/`, `tests/`, `woland/`, `architecture_review/swarm3/`, and every other top-level tree in the checkout. `self_maintaining_reasoning_architecture.md` was not read. Inside `_textbooks/`, this seat did not read `equations.tex`, `textbook_everettian_branching.md`, `textbook_failure_patterns_motif_mining.md`, `textbook_geodesic_prm.md`, or `textbook_ring_3_geo_ablation_rotation_thimble.md`. A keyword search of `equations.tex` for the six targets returned no matches. That search is not a full read.
