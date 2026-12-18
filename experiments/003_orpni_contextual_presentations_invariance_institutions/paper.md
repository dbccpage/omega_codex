# ORPNI-002 completed: contextual presentations, invariance, and institutions

**Date:** 2026-12-17
**Status:** recovery complete for the mathematical core; the empirical programme in the source document remains open and unchanged.
**Formal artifact:** `lean/ContextualPresentations.lean`, compiled with the repository's pinned toolchain `leanprover/lean4:v4.33.0`; no errors, no warnings, no `sorry`, axiom census `propext`, `Quot.sound`, `Classical.choice` (the last only where the source uses choice).
**Companion ledgers:** `paper_claim_ledger.md`, `paper_change_log.md`.

## 1. Scope and method

The source document (`orpni-002_contextual_presentations_invariance_institutions_2026-10-30.md`) is preserved unchanged. This paper records what the existing Aleph mathematics already supplies for its mathematical claims, what had to be composed, and what remains open. Nothing here validates the DOWN observations, the product-defect reading, or any empirical hypothesis in the source document.

Recovery method and its boundary: the experiment directories carry no Lake target, and the aggregate Aleph build was not reproduced in the working environment (the repository could not be cloned locally; see the change log). The Lean file is therefore self-contained and each existing Aleph declaration is recovered as a statement-level restatement whose owner module and declaration are named in the file. Every statement was checked against the Aleph source at main `e47dfa4f`. The kernel-checked status in the ledger applies to the restated statement in `lean/ContextualPresentations.lean`; the canonical owner remains the named Aleph module.

## 2. Recovered mathematics

The following existing constructions were recovered and are now load-bearing in the experiment.

### 2.1 Presentations, reports, and the witnessed obstruction

The core vocabulary is `Aleph.«0.0.0.0.2.Reports»` and `Aleph.«0.0.0.0.3.Obstruction»`: reports `X → R`, demands `X → Q`, the witnessed obstruction `O pi need a b` (equal report, unequal demand at a supplied pair), the decoder existence `Factors`, and the blocking theorem `O_blocks_factors`. The smallest counterexample is the occasion witness: two cases, a one-valued report, a case-keeping demand (`occasion_obstruction`). This is the source document's claim M-01/AB-03 substrate: an irreflexive witnessed difference with both ends stored as data.

Descent is recovered from `Aleph.«1.2.0.0.41.ReportDescent»`: `Descends q a ↔ FibreConstant q a`, proved constructively on `Fin n` records by the owner's first-witness search (`findVal`), with the smallest failure `two_records_one_report` (two records, one report, readouts 0 and 1).

### 2.2 Transport between presentations

From `Aleph.«0.4.3.0.0.PresentationTransport»` the translation layer is recovered: a presentation is a carrier with a comparison report `delta : X → X → R`; a translation is a carrier bijection and a readout bijection commuting with the comparison (`compare_sent`). Two transport laws compose the experiment's requirements:

- **Obstruction transport.** A witnessed obstruction holds at the translated pair under the pulled-back demand exactly when it holds at the original pair (`obstruction_transport`). Successful transport and failed invariance both have finite witnesses (Section 4).
- **Satisfaction transport.** For a predicate `phi` on comparison results, `phi (translated comparison of the translated pair) ↔ phi (original comparison)` (`satisfaction_condition`). This is the finite analog of the institution satisfaction condition discussed in Section 3.

### 2.3 Invariance with and without discrimination

From `Aleph.«0.3.5.0.0.Paper001Contextual»`: an invariant export carries every downstream verdict blindly (`invariant_export_blind`), and a non-invariant observable separates a relabeling orbit (`noninvariant_first_token_separates`). The source document's S-02 ("invariance alone guarantees knowledge — FALSE") is packaged as a bridge: the constant report is invariant under every endomap of the carrier and still obstructs the case-keeping demand (`constant_report_invariant_yet_obstructing`). Repeatability under every tested transformation and discrimination are separable requirements, exactly as the source document demands.

### 2.4 Local compatibility versus global coherence

From `Aleph.«1.2.0.0.30.LocalCompatibility»` and `Aleph.«0.3.5.0.0.Paper001Contextual»` / `Aleph.«0.3.5.1.0.Paper002Institutions»`:

- Overlap agreement is *necessary* for a global section (`local_section_compatibility_necessary`).
- It is *not sufficient*: the three-window parity frustration is pairwise compatible on every shared vertex with no global assignment (`three_window_frustrated_parity_obstruction`); the paper-002 chain constraints are pairwise satisfiable and jointly empty (`pair_locals`, `joint_chain_empty`).
- A local chain check passes on a truncated history while the pinned tip separates (`internal_check_is_not_completeness`): a local green is not a global green.

### 2.5 Institutions: refinement and the fiber theorem

From `Aleph.«0.2.4.9.0.InstitutionRecovery»`: recoverability on the actual image is fiber constancy (`recoverable_iff_fiber_constant`), a side record refines exactly the fibers it distinguishes (`side_recovery_iff` — joint refinement), and preservation of an invariant blocks admission of any separating pair (`relative_non_identification`). From `Paper002Institutions`: a stored decoder agreeing on a collision forces the answers to agree (`collision_blocks`), two stored rows on one key with different answers are inconsistent (`vote_count_inconsistent`), and the shared-action test `inAll` separates fibers with a common action from opposed fibers (`shared_and_opposed_actions`).

## 3. Does the satisfaction condition recover an institution?

The source document asks whether the standard compatibility condition

```
M' |=_Sigma' Sen(sigma)(phi)   iff   Mod(sigma)(M') |=_Sigma phi
```

can be recovered from existing presentation and transport laws. The answer, on the recovered mathematics:

**What holds.** Along a *translation* — a carrier bijection and a readout bijection commuting with the comparison report (`Translation`, `commutes`) — the satisfaction condition holds in both directions, for obstruction verdicts (`obstruction_transport`) and for sentence satisfaction (`satisfaction_condition`). This is exactly the covariance/equivariance reading of calibrated invariance in the source document's §4.2, with `T_tau` the readout bijection.

**What does not hold without further hypotheses.** A non-invertible change of presentation does not support the condition. The projection-plus-swap example (`same_report_differs_after_swap`, `swap_not_descends`, both recovered from `Paper001Contextual`) exhibits two carriers with the same projection whose post-operation presentations differ; there is no well-defined `Sen(sigma)` on report values at all, so no satisfaction condition can even be stated. The constant report satisfies every invariance test and keeps no sentence discriminable.

**Additional hypotheses identified.** For an Aleph presentation family to constitute an institution in the full sense, the missing pieces are: (i) a signature category with functorial `Sen` and `Mod` (Aleph supplies the objects — bundled presentations — and the arrows — witnessed presentation isomorphisms — via `WitnessedDifference.PresentationIdentity`/`WPath`, used by `PresentationTransport`, but no signature category is defined); (ii) invertibility of the presentation change (bijections on carrier and readout, with `commutes`); (iii) a satisfaction relation defined on comparison results rather than raw outputs, so that the quotient by observational equivalence is carried explicitly. Under (i)–(iii) the condition is a theorem, not an assumption; without them it is unsupported. This is the precise content of the instruction "do not assume every Aleph presentation constitutes an institution."

## 4. Finite examples (executed)

All executed by `lean` at `v4.33.0`; `#eval` outputs `true` unless noted.

- **Successful transport.** `base_obstruction`: with the equality-comparison presentation on `Bool`, the pair `(true, false)/(false, true)` is an `O`-pair (both compare `false`; the demanded first bits are 1 and 0). `transported_obstruction`: the negation translation moves the obstruction to `(false, true)/(true, false)` with the pulled-back demand.
- **Failed invariance / failed descent.** `same_report_differs_after_swap`: the projection identifies `(false, false)` and `(false, true)`, and after the swap their presentations differ. `swap_not_descends`: no function of the projected report computes the post-swap report. `noninvariant_first_token_separates`: relabeling the carrier flips `firstIsZero`.
- **Local vs global.** `pair_locals` true with `chainSat` jointly empty; the three-window parity frustration; `verifyFrom` passes on the truncated ledger while `completeAgainst` fails.
- **Institutional fibers.** `inAll [[0],[1]] 0 = false` (opposed actions share nothing) against `inAll [[0,1],[0,2]] 0 = true` (a shared action exists); `vote_count_inconsistent`; and the two-direction fiber theorem `fiber_policy_iff_common_action` with its finite necessity witness `opposed_actions_no_policy` and sufficiency witness `shared_action_policy`.

## 5. Boundaries

No claim is made that any application's implementation behaves as modeled, that institutions in the wild satisfy or violate the fiber condition, or that the finite analog of the satisfaction condition constitutes an institution-theoretic result about the classical definitions. The empirical claims (O-01..O-04, H1–H5), the cost problem, and the compression-failure hypothesis of the source document are untouched and remain OPEN. Claim-by-claim status: `paper_claim_ledger.md`.
