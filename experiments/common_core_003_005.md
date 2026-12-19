# Common mathematical core of experiments 003, 004, 005 — corrected typed DAG

**Status:** corrected draft replacing the linear chain in PR #1513
(`experiments/common_core_003_005.md` at head `13038763`). Owners checked at base
`main` `e47dfa4f`. This document is a dependency audit, not a theorem. The three
experiments share owners, not one construction, and several nodes below are
independent inputs that no arrow produces.

## How to read this graph

Nodes are typed: **[data]** stored structure, **[input]** supplied parameter,
**[Prop]** proposition, **[verdict]** element of a verdict taxonomy,
**[computation]** executable function. An arrow `A --(owner; hypotheses)--> B`
means the named owner states that conclusion from those hypotheses. Status:
**FORMALIZED** (owner states it; hypotheses explicit), **CONDITIONAL**
(formalized only under the listed extra hypotheses, which the experiments do not
always supply), **UNSUPPORTED** (no owner states it; do not use). "Exercised"
means a 003/004/005 artifact imports and uses the owner; owner-referenced-only
arrows are marked as such and do not count as exercised.

## Independent inputs (no incoming arrows)

- **[input] Carrier/report/demand:** `X R Q : Type`, `pi : Report X R`,
  `need : Demand X Q`. Owner: `Aleph.«0.0.0.0.2.Reports»`,
  `Aleph.«0.0.0.0.3.Obstruction»` ("`pi` and `need` are supplied"). The demand is
  not derived from the report, the kernel, or a presentation. Which demand is
  *protected* (announced, task-bound) is further supplied structure in the owners
  that have it; there is no canonical protected demand. **UNSUPPORTED:** kernel →
  canonical demand.
- **[input] Presentation:** `DiffObs X R` (delta + `Zero` + refl/symm/trans laws),
  owner `WitnessedDifference.FamilyClosureNaturality` in
  `Aleph.«1.2.0.0.24.FamilyClosureNaturality»`; bundled `Pres : Type 1`, owner
  `fm/lean/Math/WitnessedDifference/PresentationIdentity.lean`. A bare witnessed
  distinction does not produce one: `Obstruction.directed_not_obstruction_relation`
  refutes "every witnessed irreflexive relation is `O pi need` for some pi/need".
  **UNSUPPORTED:** witnessed distinction → presentation.
- **[input] Presentation change:** `PresIso P Q` (carrier/readout bijections,
  `delta_transport`, `zero_transport`), owner FamilyClosureNaturality; bundled
  `WPath`, owner `WitnessedDifference.WitnessedIdentityGroupoid`. Invertibility
  and commutation are hypotheses carried as data, not conclusions.
- **[input] Side record / memory / extra report** `m : X → M`, and its admission
  as a report coordinate. No owner decides admissibility or cost.
- **[input] Budget and pool:** `budget needed : Nat`; announced pool in
  `Aleph.«0.8.2.3.0.TaskBoundReplay»` (owner-referenced only; not imported by
  003/004/005).
- **[input] Proof certificate:** `ExecutableReasoning.ProofCertificate`
  (theory, goal, steps), owner `Aleph.«1.1.3.0.1.ExecutableReasoning»`. Nothing
  upstream in this graph produces one.

## The graph

```
[input] pi : Report X R ──────────────► [data] ReportKernel pi (setoid, pi a = pi b)
[input] need : Demand X Q ──┐                    │
                            │                    ▼
                            │           [data] RealizedReportFiber pi = Quotient (ReportKernel pi)
                            │                    │
                            ├─ fiber constancy [Prop] ◄──► realized decoder exists [Prop]
                            ├─ fiber constancy [Prop] ◄──► subtype decoder exists [Prop]   (classical ⇐)
                            └─ fiber constancy + Nonempty Q ──► Factors pi need [Prop]     (classical)
[input] pi, need, a, b ──► O pi need a b [Prop] ──► ¬ Factors pi need
                       └─► Cert [data] ──► ExistsPair [Prop] ──✗──► Cert   (no extractor)
[input] PresIso / WPath ──► O-pair transport, allAlong transport, faithful onPath
[input] Joint pi need (demand admitted as coordinate) ──► Factors (Joint pi need) need
[input] budget < needed ──► refusedBudget [verdict]        (no info about target)
[input] declared repair pool, every member agrees on O-pair ──► no pool member repairs [Prop, pool-relative]
                                                              ──✗──► no repair exists / ¬ Factors in general
[input] ProofCertificate ──► checkProof/replay [computation] ──► Derivable [Prop]
                                                              ──✗──► authorization
```

## Seven distinctions, kept separate

1. **Independently declared protected demand [input].** `need` is supplied
   alongside `pi`; which demand is protected (announced, task-bound) is further
   supplied structure. No arrow derives it from the kernel, report, or a
   presentation, and there is no canonical protected demand (kernel →
   canonical demand: UNSUPPORTED).
2. **Retained distinctions.** Three different notions, not one: a *witnessed*
   distinction (`O pi need a b` at supplied `a b`, arrow 6), a *separating*
   report (demand constant on its fibers / `Factors`, arrows 3–5), and
   *faithful* record-level injectivity on `WPath` arrows (arrow 12). Retention
   under change is conditional: `O`-pairs and fiber-universal predicates
   transport only along invertible commuting `PresIso`/`WPath` (arrow 11), and
   criterion retention needs exact roundtrip `dec ∘ enc = id` (arrow 16);
   collapsing maps lose the distinction. Invariance alone separates nothing.
3. **Descent obstruction [Prop].** `¬ FiberConstant`, a witnessed `O` pair,
   and `¬ Factors pi need` are related but not identical nodes (arrows 3, 6, 7):
   an `O` pair blocks realized, subtype, and total decoders for *this* `pi`,
   budget-independently; failure of total decoding alone is not an obstruction
   (empty-source boundary, arrow 5).
4. **Admissible repair.** Repair changes the report (arrow 9): a side record
   `m` — or, trivially, the demand itself — is *admitted* as a coordinate of
   `Joint pi m`. Adjoining the demand always factors (`Prod.snd`) and is
   vacuous as repair evidence; a substantive repair needs a side record
   distinct from the demand plus an admissibility/cost decision, and no owner
   in this graph decides admissibility or cost. "Admissible" is therefore a
   supplied hypothesis, not a conclusion of `joint_adequate`. No
   refinement-or-refusal dichotomy is stated.
5. **Exhaustion of a declared repair pool [pool-relative Prop].** If every
   member of a declared pool agrees on the witnessed pair, no pool member
   repairs it (standalone reference-model control
   `exhausted_pool_no_repair`/`pool_no_repair` in
   `common_core_controls/AdversarialControls.lean`, which does not exercise a
   canonical Aleph owner; `TaskBoundReplay.checked_pool_refusal` is
   owner-referenced only and concludes no affordable cover relative to the
   announced pool). Pool exhaustion does not conclude that no repair exists
   outside the pool, nor `¬ Factors` for a changed report: a separating record
   outside the pool repairs the computed instance.
6. **Budget refusal [verdict].** `budget < needed` yields `refusedBudget`
   regardless of whether the target holds (arrow 13): it carries no
   information about the target and is distinct from `refuted`, `supported`,
   pool exhaustion/`poolRefused`, and impossibility (`¬ Factors`).
7. **Certificate replay [computation].** A supplied `ProofCertificate` is
   checked by `checkProof`/`replay`, concluding `Derivable` (arrow 14).
   `Obstruction.Cert`, `CheckedTrace` (Prop), and `ProofCertificate` (data)
   are distinct objects; no arrow produces a certificate from refinement or
   refusal, and independent replay by another checker is UNSUPPORTED.

Two cross-cutting separations: **classical existence ≠ executable
extraction** — subtype/total decoder existence uses `Classical.choose` and
`[Nonempty Q]` (arrows 4–5; the realized-fiber decoder of arrow 3 is the
choice-free exception, via `Quotient.lift`), and descent failure yields an
obstruction pair only classically or via a finite Bool checker with Prop
soundness (arrows 7–8); no owner extracts the pair, a `Cert`, or a decoder as
data from the existential. **Replay ≠ authority** — replay soundness
concludes derivability only; replay/checked verdict → authorization is
UNSUPPORTED (arrow 15). `AuthorityEffect: None` throughout.

## Arrow table

| # | Arrow (typed) | Owner | Hypotheses | Conclusion | Status |
|---|---|---|---|---|---|
| 1 | presentation **[data]** → comparison report `comparison p : p.X × p.X → p.R` | `Aleph.PresentationTransport.comparison` (`0.4.3.0.0`) | bundled `Pres` | flattening of `delta` onto pairs; drops `Zero`, admissibility (`NonZeroPair`), off-image readout values, and the `PresIso` record | FORMALIZED (lossy; not an equivalence). Owner-referenced in 003, which re-proves a reduced copy — duplicate, delete |
| 2 | report **[input]** → kernel **[data]** `ReportKernel pi`, quotient `RealizedReportFiber pi` | `Aleph.Obstruction` (`0.0.0.0.3`) | `pi` supplied | setoid `pi a = pi b`; quotient of the source (not a subtype of `R`) | FORMALIZED, exercised 003/004/005 |
| 3 | kernel + demand **[inputs]** → realized decoding **[Prop]** | `Aleph.Obstruction.realized_fiber_decode_iff` | `pi`, `need` both supplied | `(∃ decode : RealizedReportFiber pi → Q, ∀ a, decode ⟦a⟧ = need a) ↔ ∀ a b, pi a = pi b → need a = need b`; choice-free both directions (`Quotient.lift`) | FORMALIZED, exercised 004. This is a relation between independent inputs, not kernel → demand |
| 4 | fiber constancy **[Prop]** → subtype decoding **[Prop]** | `Aleph.ImageFactor.subtype_decoder_iff_fiber_constant` (`0.2.1.3.2`, in `Aleph.lean` aggregate) | reverse direction: `Classical.choose` preimage; choice-free variant needs supplied section (`subtype_decoder_of_section`) | decoder on `SubtypeImage pi = {r // ∃ x, pi x = r}` | CONDITIONAL (classical, or section supplied). 004 restates a weaker copy in `Orpni001.Fenced` — duplicate, delete and import |
| 5 | fiber constancy **[Prop]** → total decoding `Factors pi need` **[Prop]** | `FiberDescent.factors_of_fiberConstant` (`0.2.3.1.3`); boundary in `FiberWidth` | `[Nonempty Q]` default for unrealized reports + choice | `∃ d : R → Q, ∀ a, d (pi a) = need a` | CONDITIONAL. Without it false: empty source, `Unit` report, `Empty` demand — fiber constancy holds, no `O` pair, realized/subtype decoders exist, `¬ Factors` (`ImageFactor.empty_source_two_encodings`, `absence_of_O_is_not_total_decoder`). Failure of total decoding ≠ obstruction |
| 6 | supplied pair → obstruction **[Prop]** → no total decoder | `Aleph.Obstruction.O`, `O_blocks_factors`; stored form `Cert`, `cert_blocks`, `cert_to_witnessed` | `pi a = pi b`, `need a ≠ need b` at supplied `a b` | `¬ Factors pi need`; also blocks realized/subtype decoders (`ImageFactor.O_blocks_realized_decode`, `O_blocks_subtype_decoder`) | FORMALIZED, exercised 003/004/005. Budget-independent impossibility for this report |
| 7 | descent failure `¬ FiberConstant` **[Prop]** → obstruction pair **[Prop]** | general: classical logic; finite: `FiberDescent.obstructionIn_sound` | general: decidable equality on `Q` or classical; finite: listed carrier `l : List X`, `[DecidableEq R] [DecidableEq Q]`, checker returns `true` | `∃ a b, O pi need a b` (finite form: `∃ a ∈ l, ∃ b ∈ l, O pi need a b`) | CONDITIONAL. The finite owner is a Bool **checker** with Prop soundness; no owner **extracts** the pair or a `Cert` as data (`Obstruction`: "No declaration produces a `Cert` from `ExistsPair`"). Extractor: UNSUPPORTED. `FiberDescent` is not imported by 004 |
| 8 | descent test decidability **[computation]** | `ReportDescent` (`1.2.0.0.41`): `Descends`, `FibreConstant`, `Decidable` instance, `findVal`; `FiberDescent.obstructionIn` | `Fin n` carrier, `[DecidableEq K]`, readout `Fin n → Int`; or listed carrier + decidable equalities | decidable fiber constancy / obstruction detection on that carrier | CONDITIONAL on finite listed/`Fin n` form. The general `Prop` is not decidable; do not attach "decidable" to arrows 3–7 in general |
| 9 | obstruction → repair | `Aleph.Refinement.joint_adequate` (`0.0.0.0.4`); 004 `correction_after_obstruction`, 005 `correction_after_witnessed_obstruction` | demand itself (or side record `m`) **admitted as a report coordinate**: new report `Joint pi need` | `Factors (Joint pi need) need` (decoder `Prod.snd`), witnessed pair separated | CONDITIONAL on admission (and unmodeled cost). Repair changes the report; it is not a consequence within `pi`. No disjunction theorem "refinement or refusal": UNSUPPORTED as one arrow |
| 10 | answering with memory → joint constancy **[Prop]** | 004 `answers_require_joint_fiber_constancy`, `memory_reconstruction_requires_joint_descent`; `Fin n` owner `ReportDescent.answers_iff_joint_descent` | total `g : R → M → Q` with `∀ x, need x = g (pi x) (m x)` | `∀ x y, pi x = pi y → m x = m y → need x = need y` (joint fibers — weaker than constancy on each report's fibers) | FORMALIZED (necessary direction, choice-free). Converse needs realized-joint decoding + default/`[Nonempty Q]` + choice, or `Fin n` hypotheses: CONDITIONAL, unstated in 004 |
| 11 | presentation change **[input data]** → retained obstruction / predicate | `Aleph.PresentationTransport.obstruction_transport`, `descent_transport`, `descent_adjunction`, `zeroRel_transport` | `WPath`/`PresIso`: carrier+readout bijections, `delta_transport`, `zero_transport` | `O`-pair transports both directions (demand pulled back along pair map); `allAlong` fiber-universal predicate transports; admissibility transports | CONDITIONAL on invertible commuting change. False for projections/collapsing maps (`Paper001Contextual.swap_not_descends`; 005 collapsing control). 003's reduced `Translation` drops `zero_transport`, so admissibility transport is absent there; its `satisfaction_condition` is readout-predicate pullback at sent pairs, not fiber-universal descent and not an institution satisfaction condition (no signatures/sentences/models; vacuous-truth behavior at unrealized readouts, `off_image_descent`, is the owner's, not 003's) |
| 12 | presentation change → faithful action | `Aleph.PresentationTransport.faithful`, `onPath`, `off_image_path_visible`, `exchange_not_in_image` | tagged sum `Sum p.X p.R` retained | `onPath` injective on `WPath` arrows; automorphisms trivial on admissible pairs remain distinct records via off-image readout | FORMALIZED, owner-referenced only. "Faithful" here is record-level injectivity on arrows, not a report separating demanded distinctions; a constant report is invariant under every endomap and separates nothing (003 boundary). Keep witnessed / separating / faithful as three notions |
| 13 | budget exhaustion → verdict **[verdict]** | `SituatedInquiry.runBoundedCheck`, `budget_exhaustion_not_refuted/not_supported` (`1.2.0.0.45`) | `budget < needed`, any `targetHolds` | verdict `refusedBudget`, distinct from `refuted` and `supported`; no information about the target | FORMALIZED, exercised 005. Budget refusal ⇏ impossibility and ⇏ refutation: UNSUPPORTED. Pool-relative refusal (`TaskBoundReplay.checked_budget_refusal/checked_pool_refusal`, owner-referenced only) concludes no affordable cover *relative to the announced pool*, also not `¬ Factors` |
| 14 | certificate **[input data]** → replay **[computation]** → derivability **[Prop]** | `ExecutableReasoning.replay`, `checkProof`, `replay_sound`, `checkProof_sound` (`1.1.3.0.1`) | supplied `ProofCertificate`; `checkProof T goal p = true` | `Derivable T.abstract goal`; `KnownSound` for replay results | FORMALIZED, exercised 005 as a literal-certificate `decide` fixture. Distinct objects: `Obstruction.Cert`, `CheckedTrace` (Prop), `ProofCertificate` (data), replay (computation). "Independent" replay by another checker: UNSUPPORTED. Refinement/refusal → certificate: no producing arrow, UNSUPPORTED |
| 15 | replay / checked verdict → authorization | — | — | — | UNSUPPORTED. Soundness concludes derivability only; `AuthIncompleteness.self_receipt_blocks_authorization` blocks receipt-warranted total authorization; `TaskBoundReplay.check = true` gives pool-relative profile/trace facts. `AuthorityEffect: None` throughout |
| 16 | criterion retention under re-encoding | `Aleph.Relation.ExactRecovery/JudgedRecovery`, `exactRecovery_implies_judgedRecovery` (via `0.0.0.0.7.CriterionRetention`) | exact roundtrip `dec ∘ enc = id` (005: two-element carrier) | judged recovery of the equality criterion; collapsing encoding loses it (negative control) | FORMALIZED at the exercised instance. `RetainsAt`/`retainsAt_comp` are not used in 005; demand-orbit formulation (`RetainedProfileCecBridge`) is owner-referenced only, unverified in this audit — do not count either as exercised |

## Shared core, stated exactly

Direct imports: 004 and 005 import `Reports` + `Obstruction` + `Refinement`;
003 imports `Reports` + `Obstruction` (not `Refinement`). The shared exercised
core is `Obstruction` (`O`, `Factors`, `O_blocks_factors`, `ReportKernel`,
`RealizedReportFiber`, `realized_fiber_decode_iff`) over supplied `Report`/`Demand`
inputs. 003 adds transport-shaped bridges (duplicating `PresentationTransport`,
to be rewired to the owner); 004 adds factorization/joint-refinement composition
(and a fenced duplicate of `ImageFactorBridge`, to be rewired); 005 adds
warrant/verdict fixtures and executable checking. They do not collapse into one
construction, and the graph above is a dependency audit with independent inputs,
not a pipeline: demand, presentation change, side-record admission, budget/pool,
and proof certificate all enter from outside.

## Unsupported, kept explicit

Canonical/universal protected demand from the kernel; witnessed distinction →
presentation; cost/minimality laws over the graph; functorial presentation
category in the aggregate; finite obstruction **extractor** returning a pair or
`Cert` (checker exists, extractor does not); refinement-or-refusal as a
dichotomy; budget/pool refusal as impossibility or refutation; independent
replay; replay → authorization; any cognitive, alignment, or authority reading
of the graph as a whole. "Cognition/teaching as preservation of protected
distinctions under presentation change" is a representation hypothesis: the
exercised formal content is arrows 11 and 16 at their stated hypotheses, nothing
about natural cognition.

## What this does not establish

Compilation or axiom footprints of any artifact (receipts in PR #1513 are
supplied, not recomputed here); owners not fetched for this audit
(`PassageCertificates`, `RetainedProfileCecBridge`, `DetectorCustody`,
`AuthorityFirewall`, `0.4.4.0.97/98/99`); empirical claims in the three papers.
Extractor absence is scoped to code search at base `e47dfa4f` (queries recorded
in the slice-B report).
