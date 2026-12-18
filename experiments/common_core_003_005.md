# Common mathematical core of experiments 003, 004, 005 (Assignment D)

**Date:** 2026-12-17. **Method:** after completing the three experiments by genuine imports from the existing Aleph mathematics (see each experiment's `paper.md` and `paper_claim_ledger.md`; each artifact compiles against an assembled closure of 23 Aleph modules at main `e47dfa4f`), this document checks the candidate dependency DAG arrow by arrow against the actual declarations in `fm/lean/Aleph`. The DAG below is treated as a candidate, not an assumed theorem. Verdict labels: **FORMALIZED** (an Aleph owner states the arrow, possibly under named hypotheses — and at least one experiment artifact imports and exercises it), **CONDITIONAL** (formalized only with additional hypotheses that are explicit), **UNSUPPORTED** (no owner states it).

```
Witnessed distinction
        |
Presentation
        |
Report
        |
Observational kernel
        |
Protected demand
        |
Descent test
        |
Obstruction witness
        |
Refinement or refusal
        |
Independent replay
```

## Arrow-by-arrow verdict

| Arrow | Verdict | Existing owners | Notes and required hypotheses |
|---|---|---|---|
| Witnessed distinction → Presentation | FORMALIZED | `Aleph.«0.0.0.0.1.Relation»` (`Witnessed`, `Irrefl`), `Aleph.«0.0.2.5.3.Presentations»`, comparison presentations (shape of `Aleph.«0.4.3.0.0.PresentationTransport»`; exercised as new bridge work in 003) | The distinction is stored as data (`Witnessed` = irreflexive relation + related pair); a presentation carries it through a comparison report. No functorial presentation category is in the buildable aggregate (see below). |
| Presentation → Report | FORMALIZED | `Aleph.Report` (`Report`/`Demand`), comparison flattening (003 bridge) | The comparison report flattens the presentation onto input pairs. |
| Report → Observational kernel | FORMALIZED | `Aleph.«0.0.0.0.3.Obstruction»` : `ReportKernel`, `RealizedReportFiber` (imported by 004) | The kernel is the setoid `q x = q y`; its quotient is the realized image. |
| Kernel → Protected demand | FORMALIZED (conditional) | `Aleph.Obstruction.realized_fiber_decode_iff` (imported by 004); `Aleph.«0.2.1.3.2.ImageFactorBridge»` | `ker q ⊆ ker f` is exactly factorization through the realized image. Protection is *supplied* (a `Demand`, an announced demand in `Aleph.«0.8.2.0.0.PassageCertificates»`/`0.8.2.3.0.TaskBoundReplay`, or `Protected` in `Aleph.«1.0.0.0.24.RetainedProfileCecBridge»`) — no arrow derives protection from the kernel alone; nothing in Aleph claims a canonical protected demand. |
| Protected demand → Descent test | FORMALIZED | `Aleph.«1.2.0.0.41.ReportDescent»` : `descends_iff_fibre_constant` (imported by 003/004); `Aleph.«1.2.0.0.46.SummarySufficiency»` : `summary_descent_iff_fibre_constant`, `checkSummarySufficient_iff`; `Aleph.«1.2.0.0.30.LocalCompatibility»` : `decoder_iff`, `quotient_decoder_iff` (imported by 003) | The descent test is decidable on finite enumerated carriers. |
| Descent test → Obstruction witness | CONDITIONAL | `Aleph.Obstruction` : `O`, `Cert`, `ExistsPair`; concrete witnesses `two_records_one_report`, `transcript_residual_not_identifiable`, `occasion_obstruction` (all imported by 003/004/005) | From failure of fiber constancy to an `O` pair the general implication is classical (`Classical.not_forall`); on finite enumerated carriers it is witnessed constructively (`decide`). The owners state the witness direction with the pair stored as data; the abstract "failed test ⇒ exists pair" arrow is not packaged as one theorem. |
| Obstruction witness → Refinement or refusal | FORMALIZED | `Aleph.Obstruction.O_blocks_factors` (refusal of every decoder); `Aleph.«0.0.0.0.4.Refinement»` : `joint_adequate`, `paired_separates` (refinement) — imported by 004/005; `Aleph.«0.8.2.3.0.TaskBoundReplay»` : `Claim` (`alreadyAdequate`/`repaired`/`poolRefused`/`budgetRefused`) with `checked_*` soundness | The four-verdict taxonomy of the replay owner matches refinement-or-refusal; the bridges `correction_after_obstruction` (004) and `correction_after_witnessed_obstruction` (005) package the two outcomes of one witnessed obstruction. |
| Refinement or refusal → Independent replay | FORMALIZED (owner-verified) | `Aleph.«1.1.3.0.1.ExecutableReasoning»` : `checkStep`, `replay`, `replay_sound`, `checkProof_sound`, `checkCountermodel_sound` (imported by 005, exercised end-to-end via `demo_lesson_checked`/`demo_lesson_derives_goal`); `Aleph.«0.8.2.3.0.TaskBoundReplay»` : `trace`, `Record`, `check`, `TiedExample` | A lesson is a certificate another checker re-runs; replay soundness is owned and imported. |
| (cross-cutting) Presentation change → retained protected distinctions | CONDITIONAL | `Aleph.«0.4.3.0.0.PresentationTransport»` (owner shape; exercised as 003's translation-layer bridges); `Aleph.«0.0.0.0.7.CriterionRetention»` : `RetainsAt`, `retainsAt_comp` (imported by 005); `Aleph.«1.0.0.0.24.RetainedProfileCecBridge»` : `DemandOrbitRel`/`demandOrbitSetoid` | Holds for invertible, commuting changes of presentation (`satisfaction_condition`, `obstruction_transport` in 003); fails for projections (`Paper001Contextual.swap_not_descends`). The RetainedProfileCecBridge owner is outside the buildable aggregate (imports the coordinate-wise-additivity kernel) — owner-verified, not aggregate-wired. |

## Is cognition and teaching "preservation of protected distinctions under changes of presentation"?

As a *representation*, yes, and it is already owned twice. First, criterion-relative retention: `RetainsAt`/`JudgedRecovery` state exactly that a map transports a selected judgment, with composition (`retainsAt_comp`) and the boundary that judged recovery does not force exact recovery — imported and exercised by 005 (`criterion_retained_under_reencoding` positive, `collapsing_encoding_loses_criterion` negative). Second, demand orbits: `RetainedProfileCecBridge.DemandOrbitRel` defines two states as presentation-equivalent when every *declared* demand agrees on them after *every* program of presentation operations, with a quotient and congruent quotient transitions — teaching then becomes extending the declared demand family so the quotient stays congruent (`ConservativeExtensionCertificate`), and refusal is the typed verdict when it does not (`classifyTerminal`). 005's remaining bridges instantiate the same reading: `repetition_success_does_not_transfer` (transfer boundary), `correction_after_witnessed_obstruction` (refinement), `refuse_when_evidence_cannot_resolve` (refusal), `hardcoded_answer_without_criterion` vs `warranted_answer_preserves_criterion` (answer reproduction is not criterion preservation).

As a *theorem about cognition*, no: the owners state finite, carrier-scoped facts. Nothing in Aleph or in the three experiment artifacts claims that natural cognition, general intelligence, consciousness, or alignment is such a preservation property. That reading remains a research hypothesis (`PHIL`/`HYP` in the source documents' terms).

## Do the three experiments share a proven mathematical core?

**Yes — one kernel, three uses, and all three artifacts import it.** The shared, kernel-checked core is

- `Aleph.«0.0.0.0.3.Obstruction»`: `O`, `Factors`, `O_blocks_factors`, `ReportKernel`, `RealizedReportFiber`, `realized_fiber_decode_iff`;
- `Aleph.«0.0.0.0.4.Refinement»`: `Joint`, `joint_eq_iff`, `adequate_preserves`;
- `Aleph.«0.0.0.0.2.Reports»`: `Report`, `Demand`, `Occasion`, `pi`, `keepCase` (the smallest witness).

Experiment 003 uses the core through *transport* (which `O`-pairs and satisfaction verdicts survive a change of presentation); experiment 004 uses it through *factorization* (what the realized image can and cannot reconstruct); experiment 005 uses it through *warrants and verdicts* (what a checked trace, a scoped receipt, or a refusal can license). Each experiment's artifact imports the same core modules and composes them with experiment-specific owners; the ledger tables record the reuse per claim, and every compile receipt covers the shared closure.

**The experiments do not collapse into one construction.** 003 needs the transport layer (bijections, commutation, satisfaction transport), which 004 and 005 do not use; 004 needs the completion/residual calculus and the coupling boundary; 005 needs the derivation/trace/replay layer and the receipt-scope calculus. Forcing a single construction would either weaken 003's invertibility hypotheses or generalize away 005's verdict taxonomy; the DAG is a shared dependency skeleton, not a shared theorem.

## Arrow census

- **FORMALIZED:** presentation→report, report→kernel, kernel→demand (factorization), demand→descent test, obstruction→refinement-or-refusal, refinement/refusal→replay (owner-verified, imported where the closure allows), witnessed-distinction→presentation (data level).
- **CONDITIONAL:** presentation-change→retained distinctions (invertibility + commutation; demand-orbit formulation additionally requires the owner outside the aggregate); descent-failure→obstruction witness (classical in general, constructive on finite carriers).
- **UNSUPPORTED:** any canonical or universal protected demand derived from the kernel; any cost/minimality law over the DAG (sharp C9 minimum-completion remains open at `Aleph.«0.2.3.1.7»`); a functorial presentation/signature category in the buildable aggregate (`0.4.4.0.97`/`0.4.4.0.98` are not Lake targets and their import chain reaches modules that do not elaborate, per the Aleph README); any cognitive, alignment, or authority reading of the DAG as a whole.
