# Local Green, Global Red: Distinction, Composition, and the Cost of Repair

- **Level ID:** `ANA-005`
- **Status:** Foundational account. Volumes I–VIII, in `ANA-090`–`ANA-097`, are extensions. They are not prerequisites.
- **AuthorityEffect:** None.
- **Spine:** [LGGR_MATHEMATICAL_CORE.md](LGGR_ALEPH/LGGR_MATHEMATICAL_CORE.md). That file is the tower. This paper does not copy it.
- **Ownership map:** [LGGR_ALEPH_INTEGRATION.md](LGGR_ALEPH/LGGR_ALEPH_INTEGRATION.md).
- **Ledger:** [paper_claim_ledger.md](paper_claim_ledger.md). This pass is [paper_change_log.md](paper_change_log.md).
- **Reading index:** [local_green_global_red_monograph_index.md](local_green_global_red_monograph_index.md).

The mathematical core already says what this level is. LGGR is not one theorem. It is a tower of questions about the same failure: a local report, a local verdict, a finite stage, or a local repair can be green while the global question stays red. Each later question is the same problem with more structure admitted. The core records where that extra structure starts. This paper keeps the questions in one place and teaches them on one finite example, the binary chord-square.

No theorem below is new. Stages A–D restate the three former chord notes and the derivation records they cite. Declarations are named only where the source file was opened. Nothing here was compiled.

## 1. Eight questions, one problem

| Question | Mathematical expression |
| --- | --- |
| Can I distinguish two cases? | $\pi(a) \ne \pi(b)$ |
| Has a necessary distinction been lost? | $\pi(a) = \pi(b) \land N(a) \ne N(b)$ |
| Does my chosen evaluator compose correctly? | $\Delta_E = E_G - \prod_i E_i$ |
| Does any decoder exist? | $N = d \circ \pi$ |
| Can another observation remove the obstruction? | $\rho = (\pi, m)$ |
| What does acquiring that distinction cost? | $\min_m c(m)$, over sufficient instruments |
| Can the underlying structure be repaired? | Existence of an admissible successful edit |
| What does repair cost? | Minimum cost over successful edits |

These are not eight independent ideas. A lost distinction is the obstruction `Aleph.Obstruction.O`: equal report and unequal demand. A chosen product evaluator can fail at a point, which is a nonzero $\Delta_E$, while some other decoder still exists. The core separates those two failures. Universal zero defect for the full local report is a different statement again, and joint rejection is zero defect without acceptance. Decoder existence is `Aleph.Obstruction.Factors`. Absence of an obstructing pair does not build the decoder. The empty source is the core's witness that those refusals come apart.

A further observation is a joint report. `Aleph.Refinement.Joint` keeps the old report and the demanded answer. `joint_least` says that a report through which both factor separates every pair the joint report separates. The file states that this is a separation fact. It assigns no cost.

Repair is a different question from either distinction or decoding. An admissible edit has to be exhibited. Its cost is a minimum over the edits that succeed. Knowing that a minimum exists, or knowing the number it attains, is not the same as possessing a successful edit.

The Boolean defect, the norm, the completion, and the priced read are not supplied by the set-level obstruction. The core lists the first layer at which each becomes unavoidable. This paper uses that boundary and does not rebuild the layers.

## 2. The boundary

Each new question admits extra structure.

- **Cost does not follow from distinction.** `Joint` and `joint_least` do not order reports by price. Separating two cases is not a bill for the instrument that separates them. [PricedRefinement.lean](../../../../fm/lean/Aleph/0.6.4.0.1.PricedRefinement.lean) declares `least_distinguishing_not_cheapest`. The proof was not read and was not compiled.
- **A norm does not follow from a Boolean evaluator.** $\Delta_E \in \{-1,0,1\}$ is integer arithmetic on Boolean verdicts. Volume V's raw mass and its distance to a repair image need a norm and a repair image. The core says the set-level pattern is only a shadow of that geometry. Volume V is [the finite linear manuscript](../ANA-094-LGGR-V/lggr_v_local_green_global_red.md). Its Lean proofs were not read here.
- **Completion does not imply descent.** A compatible thread in a completion can fail to land in the original carrier. Volume IV is [the completion-relative manuscript](../ANA-093-LGGR-IV/lggr_iv_finite_presentations_completion_relative.md). The dyadic owner on disk is [DyadicThreadTopologyPrices.lean](../../../../fm/lean/Aleph/1.2.0.0.17.DyadicThreadTopologyPrices.lean), which declares `thirdThread_prefix_indistinguishable`, `not_isIntegerThread_thirdThread`, and `dyadic_nonattainment`. Those proofs were not read and were not compiled. The verification receipt still treats the DER-14703 instantiation as conditional.
- **Local green does not establish global correctness.** A face, a stage, a pairwise constraint, or a local evaluator can pass while the global demand fails. That is the level. The chord-square makes one case explicit. It does not replace the other volumes.

## 3. The chord-square

One graph carries the repair questions. Two triangular faces, `v0–v1–v3` and `v0–v3–v2`, share the chord `v0–v3`.

```text
        v1
       /  \
      /    \
    v0------v3
      \    /
       \  /
        v2
```

Five edges receive labels in $\{0,1\}$, and a mask says which labels may be flipped. A vertex labeling fits the edge labels when the XOR of the labels at each edge's ends equals the edge label. Both face parities are computed in $\mathbb{F}_2$. An outer edge changes only its own face. The chord changes both, so its effect on the parity pair is $(1,1)$.

The comparison class is the subsets of the editable edges. Cost is the size of the subset. [DER-342](../../../../dag/derivations/03_finite_obstruction/der_342_editable_chord_square.md) records the minimum: zero when both parities vanish; one when an editable edge contributes the nonzero pair; two when that contribution is unavailable but both other contribution types are available; infeasible otherwise. Two flips of the same type cancel, so they can be deleted without changing the parity effect. DER-342 names DER-133 as a parent and pins a source revision. No file whose id is DER-133 was found under `dag/derivations/` in this pass. That parent link stays unresolved.

DER-342 records the census of all $1{,}024$ label-and-mask pairs: $256$ of cost zero, $512$ of cost one, $120$ of cost two, and $136$ infeasible. Those figures are the derivation's record. They were not recomputed here.

### Stage A — Local repair does not imply global repair

Let the face-parity pair be $s = (1,0)$, and let the chord be the only editable edge.

Flipping the chord adds $(1,1)$:

\[
(1,0) + (1,1) = (0,1)
\]

over $\mathbb{F}_2$. The first face is cleared. The second face, which was flat, is not. Leaving the chord alone clears the second face and leaves the first face red. Each face therefore has its own repair, and no single edit repairs both.

The two statements are different:

\[
\forall i\; \exists e_i:\operatorname{Repairs}_i(e_i)
\]

and

\[
\exists e\; \forall i:\operatorname{Repairs}_i(e).
\]

DER-342 names the characterization `local_false_green_iff`: separate face repair succeeds while the global repair fails exactly when only the chord is editable and the face parities differ. A chord flip changes both face parities and leaves their XOR, the outer parity, fixed. An odd outer parity certifies that no chord edit repairs both faces. The same record says $16$ of the $1{,}024$ pairs are of this local-green, global-red kind. The Lean proof was not read.

### Stage B — Global improvement can require local regression

Permit one outer edge of the second face as well. A two-edge edit then repairs the graph. One recorded order is

\[
(1,0) \longrightarrow (0,1) \longrightarrow (0,0).
\]

The first step flips the chord. It repairs the originally red face and breaks the face that was flat. The second step flips the newly permitted outer edge and clears the face that the first step broke. DER-342 names this `repair_requires_breaking_flat_face`. Either permitted first flip breaks the initially flat second face. A check that counts nonflat faces can stay at one after the chord flip. A check that demands every originally satisfied constraint to stay satisfied rejects that same step.

Monotonic progress on one local diagnostic is not progress toward a global repair. An algorithm that refuses every locally red intermediate can exclude a repair DER-342 records as feasible. The minimum cost of that repair is two. The Lean proof was not read.

### Stage C — Knowing the cost does not determine the repair

Hide the chord label. The four outer labels and the editable-edge mask stay visible. The two completions, written $\alpha$ and $\omega$, are the two possible chord bits.

[DER-338](../../../../dag/derivations/03_finite_obstruction/der_338_hidden_chord_square.md) records `equal_finite_cost_iff`: the two completions have the same finite minimum exactly when the visible side parities differ and each face has an editable outer edge. The common minimum is one. The chord's own permission does not enter that criterion. The same record says the successful edit sets are disjoint (`no_common_edit`), including on every mask, because one edit adds the same parity pair to two completions that already differ in both coordinates.

| | Completion $\alpha$ | Completion $\omega$ |
| --- | ---: | ---: |
| Visible report | Same | Same |
| Face defects | $(1,0)$ | $(0,1)$ |
| Minimum repair cost | $1$ | $1$ |
| Successful edits | $A_\alpha$ | $A_\omega$ |

with $A_\alpha \cap A_\omega = \varnothing$. The observer can know the cost and still have no edit that works for both completions.

One case is enough to see it. Set the label of `e01` to one and the other three visible labels to zero. Permit exactly `e01` and `e32`. Chord label zero gives face parities $(1,0)$, and the unique minimum edit flips `e01`. Chord label one gives $(0,1)$, and the unique minimum edit flips `e32`. If a face has more than one editable outer edge, its minimum may have several single-edge realizations. The two sets stay disjoint.

DER-338 also records `observation_resolves_iff`. When both completions are feasible, a deterministic report-only choice of a minimum edit exists exactly when the report separates the two completions. The same separation criterion applies to choosing any successful edit, not only a minimum one. Reading the chord, or reading either full face parity, supplies a separating bit. A full face parity is the visible side parity XOR the hidden chord, so the chord is recovered by XORing with the known side parity. The outer parity, the XOR of the two full face parities, agrees on both completions. In the equal-cost cases the reported minimum cost also agrees. Those two reports do not select the edit.

The former note recorded a finite check of the $512$ visible-label and permission-mask pairs: both completions feasible in $392$, exactly one feasible in $104$, and neither feasible in $16$. Among the $392$, $144$ had equal minima of one and $248$ had unequal minima. DER-338 states the $144$ equal-cost pairs, the $104$ single-feasible pairs, and the $16$ both-infeasible pairs. It does not, in the statement read here, name $248$ by itself; that count is the note's split of the both-feasible pairs. The note also recorded agreement of a live Lean minimum-edit enumeration with direct Rust vertex-label search on all $1{,}024$ completions. That agreement was not re-run.

### Stage D — Purchase the missing distinction

Keep the visible labels and the mask fixed, and assume both completions have a repair. Three instruments are offered, each at a fixed positive price, and none of them changes the assignment: the chord label at price $c_0$, and the two full face parities at prices $c_1$ and $c_2$. A deterministic policy may choose the next read from earlier answers. It must finish by returning a minimum edit for the actual completion. Its observation cost is the greater of the two completion-path sums. The least such cost is

\[
C_{\mathrm{obs}}^* = \min(c_0, c_1, c_2).
\]

Every instrument at that price is an optimal first read.

The lower bound is the Stage C fact. The two completions begin with the same visible record. A policy that stops immediately returns one edit for both, and DER-338 says no edit succeeds for both. The first read is therefore paid on both paths and costs at least the cheapest instrument. For attainment, buy any read at that price. The chord label separates the completions directly. Either full face parity separates them as well, because it is the XOR of a known side parity and the chord. Each outcome then has a minimum edit, so the policy can stop.

The prices $3$, $2$, and $1$ give an optimal observation cost of $1$, by reading the cheaper face. On the equal-cost pairs, each completion's minimum edit flips one edge. If that flip costs one in the same unit as the reads,

\[
C_{\mathrm{total}}^* = C_{\mathrm{obs}}^* + 1.
\]

The observation optimum itself charges only reads. The total adds the edit.

[DER-339](../../../../dag/derivations/03_finite_obstruction/der_339_priced_hidden_chord_square.md) records this as `cheapest_adaptive_policy`, `adaptiveOpt_eq_cheapest`, and `equal_unit_total_optimum`, for both completions feasible. It records $10{,}584$ Rust comparisons and rejects $120$ pairs in which at least one completion has no repair. The former note describes those $10{,}584$ comparisons as $392$ both-feasible pairs at each of $27$ price triples. The Lean proofs were not read, and the search was not re-run.

This is one priced instance. It is not a second theory of observation cost. [DER-340](../../../../dag/derivations/03_finite_obstruction/der_340_priced_observation.md) already records the finite priced-observation calculus: fixed suites, an adaptive Bellman value, optimal decision trees, and an infeasibility criterion, and it says that record contains $99$ checked Lean theorems. The module it names is [PricedObservation.lean](../../../../fm/lean/Math/InformationTheory/PricedObservation.lean). Those theorems were not read and were not counted again. The chord-square does not rebuild them.

## 4. Owners already on disk

The canonical map is the [integration note](LGGR_ALEPH/LGGR_ALEPH_INTEGRATION.md). The rows below are files opened in this pass. Opening a file is not a build receipt.

| Owner | File opened | What ANA-005 uses it for |
| --- | --- | --- |
| `Aleph.Obstruction` | [0.0.0.0.3.Obstruction.lean](../../../../fm/lean/Aleph/0.0.0.0.3.Obstruction.lean) | `O`, `Factors`, and `O_blocks_factors` were present. A witnessed obstruction blocks a total decoder. The proof was not read. |
| `Aleph.Refinement` | [0.0.0.0.4.Refinement.lean](../../../../fm/lean/Aleph/0.0.0.0.4.Refinement.lean) | `Joint`, `joint_adequate`, `joint_eq_iff`, and `joint_least` were read as statements. No cost is defined there. |
| `Aleph.Relation` | [0.0.0.0.1.Relation.lean](../../../../fm/lean/Aleph/0.0.0.0.1.Relation.lean) | `SameAt`, `CriterionRefines`, `infCriterion`, `supCriterion`, `criterion_bounds_need_not_be_represented`, and `finite_nested_attains_infCriterion` are declared. The proofs were not read. |
| `EvaluatorGluingDefect` | [1.1.0.0.21.EvaluatorGluingDefect.lean](../../../../fm/lean/Aleph/1.1.0.0.21.EvaluatorGluingDefect.lean) | Boolean $\Delta$ and the count identities, including `universal_zero_defect_factors` and `singleton_factors_despite_defect`. The proofs were not read. |
| `ContextualRepair` | [0.1.3.2.0.ContextualRepair.lean](../../../../fm/lean/Aleph/0.1.3.2.0.ContextualRepair.lean) | `executed_pair_repair` is declared. The body was not read. |
| `RepairWitnesses` | [0.8.2.1.1.RepairWitnesses.lean](../../../../fm/lean/Aleph/0.8.2.1.1.RepairWitnesses.lean) | `WitnessedExactRepair` is separated from `ExactRepairStatusOnly` by the declarations that were seen. The proofs were not read. |
| `PricedRefinement` | [0.6.4.0.1.PricedRefinement.lean](../../../../fm/lean/Aleph/0.6.4.0.1.PricedRefinement.lean) | `least_distinguishing_not_cheapest` is the declared split between least refinement and cheapest refinement. The proof was not read. |
| Organizational gluing | [Volume II](../ANA-091-LGGR-II/lggr_ii_organizational_gluing.md) | The product defect and the boundary counterexample. `weak_boundary_sufficiency_does_not_force_factorization`, `boundary_carrier_mixing_blocks_quotient_factorization`, and `boundary_carrier_mixing_forces_lggr` are declared in that volume's Lean sources. The proofs were not read. This is not the constraint triangle below. |

`DyadicThreadTopologyPrices` is cited in §2. Volume I's kernel calculus, Volume V's norm geometry, and Volumes VI–VIII stay in their manuscripts. The [claim crosswalk](LGGR_ALEPH/LGGR_CLAIM_CROSSWALK.tsv) still has unresolved inventory rows for VI–VIII. The [verification receipt](LGGR_ALEPH/LGGR_VERIFICATION_RECEIPT.md) says those claims were not verified. This paper does not discharge them.

## 5. Pairwise green is not the action-selection construction

`PairwiseGlobalObstruction` is on disk at [0.4.1.13.9.PairwiseGlobalObstruction.lean](../../../../fm/lean/Aleph/0.4.1.13.9.PairwiseGlobalObstruction.lean). The namespace is `PairwiseGlobalObstruction`. The three theorems were read.

A point has three Boolean coordinates. The constraints are $a = b$, $b = c$, and $c \ne a$. `pairs_satisfiable` says every pair of those constraints has a solution. `singleton_projections_full` says each constraint meets every value of the coordinates it talks about. `no_global_assignment` says no point satisfies all three. The file prints axioms. It was not compiled here.

That is a pairwise-satisfiable, globally unsatisfiable constraint triangle. It is the owner located for pairwise green and global red on this carrier. It does not talk about sets of successful actions, and it does not say that pairwise intersections of those sets can be nonempty while the triple intersection is empty.

The action-selection formulation was not added. No new obstruction calculus was introduced.

Two other names were checked and were not adopted as that owner. `council_flip` in [0.3.5.3.0.Papers009to014.lean](../../../../fm/lean/Aleph/0.3.5.3.0.Papers009to014.lean) is a Boolean selector identity. The council arithmetic in [1.1.0.0.201.LggrVIII.lean](../../../../fm/lean/Aleph/1.1.0.0.201.LggrVIII.lean), including `disagreement_preserving_side_channel_council_vs_collapsing_consensus`, compares integer floors on a fixed example. Neither statement is the action-set obstruction. Their proofs were not read.

The path `fm/lean/Math/CognitiveWarfare/Source/PairwiseGlobalObstruction.lean`, named from the cognitive-warfare migration notes, was absent. The Aleph file above is the source that was read. `dag/derivations/cw_migration/` records DER-10577 against the migration. That derivation file was not used as a proof receipt here.

Organizational evaluator gluing remains Volume II. Council mathematics remains the declarations just named. Neither was extended.

## 6. Not added

- No new obstruction calculus, and no `LGGRExamples` root.
- Priced observation was not rebuilt. DER-340 and `PricedObservation.lean` remain the owners.
- The action-selection witness was not stated as a theorem.
- `Muse001LggrCore.lean`, `Muse002Correspondence.lean`, and `Muse003Criterion.lean` were not promoted. They stay historical, next to [lggr_controls.py](LGGR_ALEPH/lggr_controls.py) and the verification receipt.
- The recommended later layout, with `code/`, `lean4/`, `evidence/`, and `archive/`, was not carried out.

The chord note [hidden_chord_square.md](hidden_chord_square.md) now point here so the construction is not maintained twice.

# Local Green, Global Red: manuscript and implementation index

**Author:** Jeremy H. Carroll  
**Date:** 2026-10-24  
**Series:** Local Green, Global Red (Volumes I–IX)

| Volume | Package | Title | Version | Date |
| --- | --- | --- | --- | --- |
| I | [`lggr_i_evaluated_path_kernels`](../ANA-090-LGGR-I/lggr_i_evaluated_path_kernels.md) | Evaluated Path Kernels for Composed Agent Reliability | 1.2.4 | 2026-10-15 |
| II | [`lggr_ii_organizational_gluing`](../ANA-091-LGGR-II/lggr_ii_organizational_gluing.md) | Organizational Evaluator Gluing | 1.3.1 | 2026-10-15 |
| III | [`lggr_iii_epk_gtla_overlay`](../ANA-092-LGGR-III/lggr_iii_epk_gtla_overlay.md) | A Finite Evaluator Overlay Across Six System Roles | 1.5.2 | 2026-10-15 |
| IV | [`lggr_iv_finite_presentations_completion_relative`](../ANA-093-LGGR-IV/lggr_iv_finite_presentations_completion_relative.md) | Finite Presentations and Completion-Relative Obstruction | 0.1.1 | 2026-10-15 |
| V | [`lggr_v_local_green_global_red`](../ANA-094-LGGR-V/lggr_v_local_green_global_red.md) | Local Green, Global Red: When Local Evaluators Cannot Certify Global Exactness | 1.3.2 | 2026-10-15 |
| VI | [`lggr_vi_nonlinear_aggregation_and_adjoint_probing`](../ANA-095-LGGR-VI/lggr_vi_nonlinear_aggregation_and_adjoint_probing.md) | Nonlinear Aggregation, Gram Kernels, and Centered Adjoint Probing | 0.1.1 | 2026-10-15 |
| VII | [`lggr_vii_projection_residuals_and_witness_composition`](../ANA-096-LGGR-VII/lggr_vii_projection_residuals_and_witness_composition.md) | Positive-Extension Projection Residuals, Observer-Fiber Minimax Floors, and Witnessed Composition | 0.1.0 | 2026-10-23 |
| VIII | [`lggr_viii_online_streaming_discovery_and_runtime_gluing`](../ANA-097-LGGR-VIII/lggr_viii_online_streaming_discovery_and_runtime_gluing.md) | Online Streaming LGGG vs. LGGR Discovery for Agentic Swarms | 0.1.0 | 2026-10-24 |
| IX | [`ANA-098-LGGR-IX`](../ANA-098-LGGR-IX/paper.md) | Distinction, Composition, and the Cost of Repair | 0.1.0 | 2026-12-15 |


This repository index describes the nine current manuscripts and selected proof
sources. A source pointer records a declaration and its scope; it is not a fresh
compiler result, a full paper verification, or an empirical reliability claim.
See the [series guide](README.md) for the foundational account. Replay commands
stay in each volume's own README. This index does not recertify the deposits.

**Path reconciliation (2026-12-15).** The eight manuscripts are not subdirectories
of this folder. Each link below was checked against `ANA-090-LGGR-I` through
`ANA-097-LGGR-VIII`. The table titles are the 2026-10-24 series titles. Volume V's
file title is "Local Green, Global Red", with subtitle "Detection and Recovery in
Finite Linear Evaluation Models". Volume VI's first heading is "Blind Spots Under
Nonlinear Aggregation and Adjoint Probing". Volume VIII's first heading is
"Online Streaming Discovery, Prefix Admissibility, and Runtime Gluing".

The shared question is whether local reports retain enough information to answer
a specified global question. The volumes use different mathematical models; a
Boolean evaluator defect, a failure of descent, a raw cochain defect, and a repair
class must not be identified without a map and its hypotheses.

## I. Evaluated path kernels

[Manuscript](../ANA-090-LGGR-I/lggr_i_evaluated_path_kernels.md),
[Python](../ANA-090-LGGR-I/code/epk_core.py).

- The Boolean defect is $\Delta_E=E_g-E_1E_2\in\{-1,0,1\}$.
  Zero means evaluator agreement, including the case where both reject.
- Kernel composition requires a bijection between admitted composed paths and
  compatible pairs, multiplicative weights, and pointwise evaluator
  factorization (G1–G3). Proposal-weighted composition also needs G4.
- Signed defects can cancel in an aggregate. Zero aggregate defect does not
  establish pointwise agreement.
- A carrier collision with different global verdicts prevents a carrier-only
  evaluator from recovering both. The diagnostic pair $(E_1E_2,E_g)$ retains
  more information than the defect alone.

Selected Lean declarations:

| Source | Declaration | Scope |
| --- | --- | --- |
| [Boolean partition](../ANA-090-LGGR-I/lean4/02_delta_partition.lean) | `PaperAE004.exactly_one_defect_class` | Boolean inputs and integer defect classes. |
| [Composition](../ANA-090-LGGR-I/lean4/03c_g1_set_isomorphism.lean) | `PaperAE004.raw_kernel_composition_under_G1_G2_G3` | Finite lists and integer weights under explicit factorization hypotheses. |
| [Carrier quotient](../ANA-090-LGGR-I/lean4/21_carrier_kernel_quotient.lean) | `PaperAE004.carrier_bounded_iff_invariant`, `PaperAE004.verdict_ceiling` | Fiber constancy and a two-trace impossibility witness; no real exponential-weight construction. |

## II. Organizational evaluator gluing

[Manuscript](../ANA-091-LGGR-II/lggr_ii_organizational_gluing.md),
[Python](../ANA-091-LGGR-II/code/organizational_gluing_core.py).

The organizational defect compares $E_G$ with the product of the local Boolean
verdicts. A report can determine $E_G$ without making it equal to that product.
A mixed carrier fiber defeats quotient factorization; an additional local-green
premise produces an LGGR witness in that fiber.

Representational, ownership, temporal, and agreement requirements are declared
closure conditions. Conjoining flags does not establish operational authority.
The Boolean model does not construct a presheaf or prove a general sheaf-gluing
theorem; those require actual restriction maps and compatibility laws.

| Source | Declaration | Scope |
| --- | --- | --- |
| [Boundary sufficiency](../ANA-091-LGGR-II/lean4/02_boundary_sufficiency.lean) | `PaperAE005.weak_boundary_sufficiency_does_not_force_factorization` | Explicit Boolean counterexample. |
| [Carrier obstruction](../ANA-091-LGGR-II/lean4/04_carrier_boundary_obstruction.lean) | `PaperAE005.boundary_carrier_mixing_blocks_quotient_factorization`, `PaperAE005.boundary_carrier_mixing_forces_lggr` | Declared carrier projections; the second theorem also requires local green. |

## III. A finite evaluator overlay across six system roles

[Manuscript](../ANA-092-LGGR-III/lggr_iii_epk_gtla_overlay.md),
[Python](../ANA-092-LGGR-III/code/epk_gtla_overlay_core.py),
[Lean source](../ANA-092-LGGR-III/lean4/Core.lean).

The six roles are **finite obstruction, foundations, representation, observer,
continuum shadow, and action alignment**. They are profiles for recording the
same finite evaluator calculus. They are not planner/worker governance seats.
The manuscript supplies no payoff matrix, anti-collusion theorem, or proof that
truth-telling dominates under a penalty contract.

`LGGR3.factorized_integer_kernel_has_zero_residual` proves a finite integer
factorization identity. `LGGR3.fixed_observation_preserves_defect` says unchanged
verdicts give unchanged defect. `LGGR3.quotient_evaluator_obstruction` addresses
the explicitly defined carrier setoid; it is not a theorem about every possible
organizational quotient. `LGGR3.six_roles` counts the declared list.

## IV. Finite presentations and completion-relative obstruction

[Manuscript](../ANA-093-LGGR-IV/lggr_iv_finite_presentations_completion_relative.md),
[Python](../ANA-093-LGGR-IV/code/lggr_iv_core.py),
[Lean source](../ANA-093-LGGR-IV/lean4/core.lean).

- At a fixed presentation, descent of a question means constancy on every
  realized fiber. Failure at every stage can require different witness pairs.
- The compatible congruences $3x+1\equiv0\pmod{2^n}$ have finite-stage integer
  solutions but no single integer solution at every stage. Their compatible
  limit is $-1/3$ in the separately admitted $2$-adic completion.
- A valid completed witness descends only if it belongs to the reflection image;
  relating validity in the two carriers requires the stated validity condition.
- General cofiltered compactness, derived limits, and Mittag-Leffler results are
  classical mathematical inputs. Failure of Mittag-Leffler is not by itself a
  proof of a nonzero derived-limit obstruction.

| Declaration | Actual formal scope |
| --- | --- |
| `LggrIV.finite_stage_collision_iff` | Enumerated finite carrier and declared question. |
| `LggrIV.finite_stage_identity`, `LggrIV.no_integral_global_solution` | Exact integer congruence construction and impossibility. |
| `LggrIV.reflection_descent_criterion` | Unfolds the definition into validity plus image membership. |
| `LggrIV.finite_chain_limit_nonempty` | A supplied top element pulled back along a finite list of transitions. |

The last theorem is not the general cofiltered theorem in Stacks Tag 086J.
This Lean package does not formalize the general Mittag-Leffler or derived-limit
claims. There are no declarations named `stacks_tag_086j_thread` or
`stacks_tag_07kv_mittag_leffler` in the indexed proof sources.

## V. Finite no-recovery and repair distance

[Manuscript](../ANA-094-LGGR-V/lggr_v_local_green_global_red.md),
[exact rational replay](../ANA-094-LGGR-V/code/lgr_replay.py),
[exact cochain checker](../ANA-094-LGGR-V/code/code_exact_obstruction.py).

Let $D$ be the section-defect map and $Q$ the combined linear observation map.
All-green means **zero observed scores**. Soundness on realizable defects is
$\mathrm{im}(D)\cap\ker(Q)=\{0\}$. Triviality of the entire ambient joint
kernel is sufficient but not necessary.

The six-site, three-patch family has raw mass $6|\lambda|$ and all observed scores
zero. With unrestricted real $\lambda$, no finite bound from those scores alone
controls raw mass. This concerns a finite incidence system with unbounded state
values, not a finite state space or a bounded-state impossibility theorem.

Keep its two examples separate:

- A section defect $Ds$ is in the repair image, so its distance to that image is
  zero even when its raw mass is large.
- The separate cochain $\omega=(1,-1)$ has $\ell^1$ distance **2** from the
  diagonal repair image. This is a norm distance, not Hamming distance.

[ObserverVisibility Lean](../ANA-094-LGGR-V/lean4/observer_visibility.lean)
contains `ObserverVisibility.master_soundness_iff` with an explicit norm-zero
hypothesis, and `ObserverVisibility.ThreePatch.no_recovery_modulus` for the
scaling family. The [PO000 companion](../ANA-094-LGGR-V/lean4/po000_l004_observer_visibility.lean)
contains `PO000.ObserverVisibility.QuotientWitness.repair_mass_ge_two` and
`PO000.ObserverVisibility.QuotientWitness.repair_mass_attained`.
These do not formalize every graph-incidence construction or every norm formula
in the manuscript. The additional `minkowski_repair.lean` file is not a default
Lake root in this package.

## VI. Nonlinear aggregation and adjoint probing

[Manuscript](../ANA-095-LGGR-VI/lggr_vi_nonlinear_aggregation_and_adjoint_probing.md),
[Python](../ANA-095-LGGR-VI/code/lggr_vi_core.py),
[Lean source](../ANA-095-LGGR-VI/lean4/Core.lean).

Deterministic postprocessing cannot distinguish states with the same observation.
For rational matrices, $H=Q^TQ$ satisfies $\ker H=\ker Q$; forming the Gram
operator therefore does not recover hidden components. Centered energy probes
recover directional pairings with $Hx$, and a full sign-cube average recovers
$Hx$. Neither operation reconstructs a component in $\ker Q$.

| Declaration | Actual formal scope |
| --- | --- |
| `LGGRVI.postprocessing_invariance` | Arbitrary functions and equal observations. |
| `LGGRVI.gram_kernel_iff` | Actual finite rational matrices, rather than an assumed Gram-kernel identity. |
| `LGGRVI.centered_directional_identity` | Exact rational two-query identity with nonzero step. |
| `LGGRVI.sign_cube_recovers` | Full finite sign-cube average; no random-prefix convergence guarantee. |

The real singular-value cylinder estimate remains classical supporting analysis
and a numerical helper, explicitly outside this deposit's theorem boundary.
The manuscript's 25-step programme is deferred research, not 25 completed
verification steps or a global optimization theorem.

## VII. Positive-extension projection residuals, observer-fiber minimax floors, and witnessed composition

[Manuscript](../ANA-096-LGGR-VII/lggr_vii_projection_residuals_and_witness_composition.md),
[Python](../ANA-096-LGGR-VII/code/lggr_vii_core.py),
[Lean source](../ANA-096-LGGR-VII/lean4/LggrVII.lean).

Unifies the finite report-fiber and cochain repair checks of Volumes I–VI with
positive-extension projection residuals, signed-extension negative mass
($N_{\min}$), contextual fraction ($CF$), and observer-fiber scalar minimax
bounds under evidence-preserving recursion (`Lean 4.35.0`, zero custom axioms).

| Declaration | Actual formal scope |
| --- | --- |
| `LggrVII.collision_blocks_factorization`, `LggrVII.postprocessing_preserves_collision`, `LggrVII.verdict_ceiling_on_collision` | Arbitrary carrier types; explicit colliding pair refutes decoding, survives deterministic postprocessing, and forces report-only evaluator disagreement on at least one member. |
| `LggrVII.evalDefect_partition` | Boolean triples $(E_1, E_2, E_g)$ and integer defect $\Delta_E = E_g - E_1 E_2 \in \{-1, 0, 1\}$. |
| `LggrVII.local_steps_do_not_imply_endpoint_bound`, `LggrVII.every_prefix_strictly_stronger_than_endpoint`, `LggrVII.unsigned_report_collision_good_vs_bad` | Integer step-history telescoping, separation on $(0, 1, 2)$ and $(0, 1, 2, 1)$, and unsigned step-magnitude collision between $(0, 1, 0)$ and $(0, 1, 2)$. |
| `LggrVII.triangle_l1_primal_dual_optimality`, `LggrVII.filled_triangle_closure_vs_budget_exactness`, `LggrVII.retraction_reflects_repair_and_obstruction` | Exact integer-scaled 3-cycle $\ell^1$ optimum $\Phi(1,1,1)=1$, filled-triangle closure failure vs. exact budget coboundary $(1,1,2)=D_0(0,1,2)$, and left-inverse chain-retraction repair reflection. |
| `LggrVII.observer_fiber_two_point_minimax` | Integer two-point fiber error bound $|a - z| + |b - z| \ge b - a$ and midpoint attainment. |
| `LggrVII.contextual_fraction_packing_mass_identity`, `LggrVII.ghz_rnd2_cf_gt_two_neg_mass_and_order_reversal` | Scaled $m$-context mass identity $U - R = S - (mN - N)$ and exact denominator-$768$ certification of $CF(p_*) = 19/64 > 2 N_{\min}(p_*) = 25/128$ and order reversal against $Q_{5/8}$. |

<!-- ## viii -->
## VIII. Online streaming LGGG vs. LGGR discovery for agentic swarms

[Manuscript](../ANA-097-LGGR-VIII/lggr_viii_online_streaming_discovery_and_runtime_gluing.md),
[Python](../ANA-097-LGGR-VIII/code/lggr_viii_core.py),
[Lean source](../ANA-097-LGGR-VIII/lean4/LggrVIII.lean),
[Claim Ledger](../ANA-097-LGGR-VIII/lggr_viii_online_streaming_discovery_and_runtime_gluing_claim_ledger.md).

Extends the Local Green, Global Red framework from post-hoc batch evaluation to
online streaming discovery during live agentic swarm execution. Evaluates finite
step witnesses, report-fiber collisions, prefix-by-prefix signed budget drift,
and 1-cochain cycle closure incrementally as steps arrive (`Lean 4.35.0`, zero
custom axioms).

- **Incremental fiber collision:** Monotonicity under streaming trace extension
  ($T \subseteq T' \implies \mathrm{HasCollision}(p, q, T) \implies \mathrm{HasCollision}(p, q, T')$)
  and deterministic postprocessing invariance ($f \circ p$ preserves collision).
- **Streaming defect tracking:** Defect trichotomy $\Delta_E = E_{g,k} - L_k \in \{-1, 0, 1\}$,
  with $\Delta_E = -1$ uniquely identifying Local Green, Global Red (`NGD`).
- **Prefix vs. endpoint drift:** Exact signed step difference telescoping
  $\sum_{i=1}^n (x_i - x_{i-1}) = x_n - x_0$; strict separation of online
  `every_prefix` admissibility from endpoint admissibility on excursion trace
  $[0, 1, 2, 1]$ with budget $B = 1$; monotonic early stopping.
- **Incremental 1-cochain cycle closure:** Directed graph edge addition with
  active spanning forest maintenance; cycle closure defect $(D_1 h)_C$, exact
  rational weighted $\ell^1$ repair distance $\Phi(h)$, and dual witness $z$
  with $D_0^\top z = 0$ and $\|z\|_{\infty,w^{-1}} \le 1$.
- **Boundary sufficiency:** Certification of composable LGGG ($\Delta_E = 0$)
  when boundary reports preserve fiber constancy on declared queries; proof that
  colliding fibers force defect $\Delta_E = -1$ on at least one branch.
- **Empirical benchmarks & live swarm receipts:** Live OpenRouter completions
  ($N = 8$, $\mathrm{LPR} = 1$, $\mathrm{GPR} = 1$, $\mathrm{NGD} = 0$, $\mathrm{ZDR} = 1$,
  $\mathrm{PGD} = 0$) and structured replay receipts across Tests 1–4.

| Declaration | Actual formal scope |
| --- | --- |
| `LggrVIII.collision_monotonicity`, `LggrVIII.postprocessing_preserves_streaming_collision`, `LggrVIII.streaming_verdict_ceiling` | Arbitrary finite trace carrier; trace extension monotonicity and report-only verdict ceiling on colliding fibers. |
| `LggrVIII.streaming_evalDefect_partition`, `LggrVIII.streaming_chain_telescoping` | Boolean local/global pairs, defect trichotomy $\Delta_E \in \{-1, 0, 1\}$, and signed step-history telescoping identity. |
| `LggrVIII.online_prefix_strictly_stronger_than_endpoint`, `LggrVIII.prefix_violation_monotonicity`, `LggrVIII.streaming_unsigned_report_collision` | Excursion trace separation, monotonic early stopping under prefix violation, and unsigned report collision between $[0, 1, 0]$ and $[0, 1, 2]$. |
| `LggrVIII.open_chain_exactness`, `LggrVIII.incremental_cycle_closure_obstruction` | Acyclic spanning forest exactness ($D_1 = 0$, $\ell^1 = 0$) vs. closing edge circulation failure with dual witness $z = (1, 1, -1)$. |
| `LggrVIII.boundary_sufficient_gluing_certifies_lggg`, `LggrVIII.boundary_insufficiency_forces_defect` | Composable LGGG ($\Delta_E = 0$) under boundary sufficiency vs. forced LGGR ($\Delta_E = -1$) under colliding boundary fibers. |

### Artifact Summary — Volume VIII

1. **What it supports:** Exact finite theorems for streaming collision monotonicity, prefix budget early stopping, incremental 1-cochain cycle closure, dual witness certification, and empirical benchmark defect rate calculations.
2. **What it does not support:** Does not establish that unobserved agent behaviors satisfy safety invariants, nor does it replace full end-to-end integration testing with local checks.
3. **Narrowest defensible claim:** Online monitoring of realized report fibers, prefix sums, and spanning cycle defects detects composability obstructions at the exact step of occurrence and emits verified machine-readable receipts.
4. **Next test needed:** Continuous multi-agent swarm deployment with dynamic task graphs and online automated boundary schema adaptation.

## Connections to WDP and the Engine

The [WDP manuscript](../ANA-004-WDP/witnessed_difference_programme.md)
makes several connections explicit. The old path
`000_witnessed_difference_programme/witnessed_difference_programme.md` is not in
this checkout and stays unresolved. The headings named in the table below were
present in the ANA-004 file when the link was retargeted:

| WDP location | LGGR connection | Required distinction |
| --- | --- | --- |
| §§10.6, 14.4 and Appendix T | V: realizable defect spaces, invisible kernels, observer completion. | Detecting raw defects and detecting nonzero repair classes are different tasks; realization and repair images may differ. |
| §§11, 16.7 and Appendix J | II–IV: descent and local/global compatibility. | A presheaf needs actual restriction maps and functor laws; Boolean disagreement supplies neither. |
| §14.3 and §17.8 | I–III, VI: report fibers, postprocessing, Gram radical. | Recoverability is relative to declared questions; a small symmetry stabilizer does not guarantee separation. |
| §17.1 | I, III: finite path sums and composition. | Full admitted paths or a faithful augmented carrier are needed before matrix multiplication represents composition. |
| §19.1 | II–IV: compatible local empirical models versus a global distribution. | Bell adds specific measurement, compatibility and positivity assumptions; LGGR alone does not distinguish quantum from classical systems. |

The historical links
`omega_engine/crates_rs/omega_local_green_global_red_lggr/Cargo.toml`,
`omega_engine/crates_rs/omega_wdp/src/lib.rs`, and
`omega_engine/crates_rs/omega_category_theory/src/lib.rs` are unresolved.
The name `omega_epk` is not the package name in the confirmed manifest.

The confirmed crates are
[`local_green_global_red_lggr`](../../../../src/omega_engine/local_green_global_red_lggr/Cargo.toml)
([`lib.rs`](../../../../src/omega_engine/local_green_global_red_lggr/lib.rs)),
[`wdp`](../../../../src/omega_engine/wdp/Cargo.toml)
([`lib.rs`](../../../../src/omega_engine/wdp/lib.rs)),
and [`category_theory`](../../../../src/omega_engine/category_theory/Cargo.toml)
([`lib.rs`](../../../../src/omega_engine/category_theory/lib.rs)).
A directory or import is not proof that an application uses these checks.

## Evidence boundary

This index is a source map, not a certification of all nine volumes. Mathematical
proof, Lean theorem scope, compiler reproduction, exact finite computation,
numerical estimation, and production integration need separate evidence.
No test coverage percentage or publication-ready verdict is asserted here.
Preserved package manifests and historical archives retain their own provenance.

## IX. Distinction, composition, and the cost of repair

[Manuscript](../ANA-098-LGGR-IX/paper.md) · [Claim ledger](../ANA-098-LGGR-IX/paper_claim_ledger.md) · [Provenance](paper.md).

Volume IX consolidates the ANA-005 question tower, editable and hidden chord-square examples, and priced observation. It introduces no new theorem or proof receipt; the original mathematical spine and ownership map remain in this directory.

# ANA-005 — Local Green, Global Red

**AuthorityEffect:** None.

ANA-005 is the foundational account of one failure: local sufficiency does not establish global sufficiency. A local pass, a finite-stage solution, a known repair cost, or a green pairwise check can all leave the global question red. The eight volumes in `ANA-090`–`ANA-097` extend that account. They are not prerequisites for it.

The consolidated manuscript is [paper.md](paper.md). The question tower and the structure boundary are stated there. The longer spine is [LGGR_MATHEMATICAL_CORE.md](LGGR_ALEPH/LGGR_MATHEMATICAL_CORE.md). The ownership map is [LGGR_ALEPH_INTEGRATION.md](LGGR_ALEPH/LGGR_ALEPH_INTEGRATION.md). Claims and this pass are recorded in [paper_claim_ledger.md](paper_claim_ledger.md) and [paper_change_log.md](paper_change_log.md).

Volume IX is the [consolidated distinction, composition, and repair manuscript](../ANA-098-LGGR-IX/paper.md), adapted from this foundational account. The original remains available as provenance.

The reading index is [local_green_global_red_monograph_index.md](local_green_global_red_monograph_index.md). It points at the nine manuscripts below. It is not a certification of those deposits.

## Reading order

The eight prior volumes were present in the source checkout; Volume IX is the editorial deposit from this account. Each link is the file that was checked. Replay commands live in each volume's own README. This page does not recertify them.

| Volume | Manuscript | What the volume adds |
| --- | --- | --- |
| [I](../ANA-090-LGGR-I/lggr_i_evaluated_path_kernels.md) | Evaluated Path Kernels for Composed Agent Reliability | Boolean evaluator defects, conditional composition, and carrier collisions. |
| [II](../ANA-091-LGGR-II/lggr_ii_organizational_gluing.md) | Organizational Evaluator Gluing | Boundary sufficiency, quotient obstructions, and separately declared closure conditions. |
| [III](../ANA-092-LGGR-III/lggr_iii_epk_gtla_overlay.md) | A finite evaluator overlay across six system roles | The same finite evaluator calculus across six role profiles. |
| [IV](../ANA-093-LGGR-IV/lggr_iv_finite_presentations_completion_relative.md) | Finite-Stage Solvability and Completion-Relative Obstruction | Finite-stage solutions, compatible threads, and the extra obligation of descent. |
| [V](../ANA-094-LGGR-V/lggr_v_local_green_global_red.md) | Detection and Recovery in Finite Linear Evaluation Models | Hidden raw defects, soundness on realizable defects, and separate distance-to-repair examples. |
| [VI](../ANA-095-LGGR-VI/lggr_vi_nonlinear_aggregation_and_adjoint_probing.md) | Blind Spots Under Nonlinear Aggregation and Adjoint Probing | Postprocessing preserves blind spots; rational Gram and full sign-cube identities. |
| [VII](../ANA-096-LGGR-VII/lggr_vii_projection_residuals_and_witness_composition.md) | Positive-Extension Projection Residuals, Observer-Fiber Minimax Floors, and Witnessed Composition | Projection residuals, observer-fiber minimax floors, and witnessed transition composition. |
| [VIII](../ANA-097-LGGR-VIII/lggr_viii_online_streaming_discovery_and_runtime_gluing.md) | Online Streaming Discovery, Prefix Admissibility, and Runtime Gluing | Streaming collision, prefix admissibility, and runtime cycle closure. |
| [IX](../ANA-098-LGGR-IX/paper.md) | Distinction, Composition, and the Cost of Repair | The obstruction tower and the binary chord-square repair and observation calculus. |

The titles in the table are the titles carried by those files: Volume II and Volume V from their YAML title or subtitle, and the others from the manuscript heading that names the subject. The index keeps the 2026-10-24 series titles beside the same links.

In I–III, $\Delta_E = E_g - \prod_i E_i$ lies in $\{-1,0,1\}$. The value $-1$ means local green and global red. Zero means agreement, which can include joint rejection. In V–VI, all-green means zero observed defect scores. These conventions should not be interchanged.

III's roles are finite obstruction, foundations, representation, observer, continuum shadow, and action alignment. Its proofs do not establish anti-collusion or truth-telling payoff dominance. IV separates classical completion theorems from its finite Lean results. V separates raw inconsistency from repair distance. VI's Gram operator remains blind on the original kernel.

The previous reading-order table stopped at Volume VII and linked `lggr_i_evaluated_path_kernels/` and the other local package directories. Those directories are not in `ANA-005-LGGR`. The nine rows above replace that table.

## Where ANA-005 sits

This is a proposed conceptual reading order. It is not a Lean import DAG, and it is not a claim about what `fm/lean/Aleph` imports.

| Level | Central concern |
| --- | --- |
| [ANA-000 — Pre-Genesis](../ANA-000-PREGEN/paper.md) | Admission of a witnessed distinction |
| [ANA-001 — S(n)](../ANA-001-SN/paper.md) | Capacity to express distinctions |
| [ANA-002 — MSS-n](../ANA-002-MSSN/paper.md) | Minimal sufficient structures |
| [ANA-003 — Genesis](../ANA-003-GEN/paper.md) | Construction of structure |
| [ANA-004 — WDP](../ANA-004-WDP/witnessed_difference_programme.md) | Witnessed obstruction |
| **ANA-005 — LGGR** | **Failure of local sufficiency to establish global sufficiency** |
| [ANA-006 — COGOPS](../ANA-006-COGOPS/README.md) | Consequences for reasoning and institutions |
| [ANA-007 — FIN-OBS-CALC](../ANA-007-FIN-OBS-CALC/README.md) | Quantitative diagnosis and repair |
| [ANA-008 — PROJ-OBS](../ANA-008-PROJ-OBS/README.md) | Projection, descent, and residuals |

## Owners that were checked

The [WDP manuscript](../ANA-004-WDP/witnessed_difference_programme.md) is the file in this checkout. Section 10.6, Appendix T, §§14.3–14.4, Chapter 11, §16.7, Appendix J, §17.1, §17.8, and §19.1 are headings in that file. The index states which LGGR connection each of those passages is being asked to carry. The old path `000_witnessed_difference_programme/witnessed_difference_programme.md` is unresolved.

The historical Rust links `omega_engine/crates_rs/omega_local_green_global_red_lggr/Cargo.toml`, `omega_engine/crates_rs/omega_wdp/src/lib.rs`, and `omega_engine/crates_rs/omega_category_theory/src/lib.rs` are unresolved. The name `omega_epk` is not the package name in the confirmed manifest.

The confirmed crates are [local_green_global_red_lggr](../../../../src/omega_engine/local_green_global_red_lggr/Cargo.toml), [wdp](../../../../src/omega_engine/wdp/lib.rs), and [category_theory](../../../../src/omega_engine/category_theory/lib.rs). A crate on disk is not evidence that an application calls it.

[lggr_controls.py](LGGR_ALEPH/lggr_controls.py) remains the compact regression suite. [LGGR_VERIFICATION_RECEIPT.md](LGGR_ALEPH/LGGR_VERIFICATION_RECEIPT.md) is historical evidence. Neither was re-run for this rewrite. `Muse001LggrCore.lean`, `Muse002Correspondence.lean`, and `Muse003Criterion.lean` stay historical reconstructions. They are not canonical owners.

The [proposal fidelity archive](../ANA-050-PFP/README.md) cites local-green checks from the PFP deposit. It does not revise these volumes.

