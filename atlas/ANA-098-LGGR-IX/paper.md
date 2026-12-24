# Local Green, Global Red IX: Distinction, Composition, and the Cost of Repair

- **Paper ID:** `ANA-098-LGGR-IX`
- **Status:** Volume IX; consolidated exposition of the distinction, composition, and repair tower. Adapted from the foundational ANA-005 manuscript; Volumes I–VIII are companion developments, not logical prerequisites.
- **Source:** [ANA-005-LGGR/paper.md](../ANA-005-LGGR/paper.md), pinned at `5eb6fab6adefea30ec142e2a336baf157911a226`. Existing DER references and historical verification qualifications are retained.
- **AuthorityEffect:** None.
- **Spine:** [LGGR_MATHEMATICAL_CORE.md](../ANA-005-LGGR/LGGR_ALEPH/LGGR_MATHEMATICAL_CORE.md). That file is the tower. This paper does not copy it.
- **Ownership map:** [LGGR_ALEPH_INTEGRATION.md](../ANA-005-LGGR/LGGR_ALEPH/LGGR_ALEPH_INTEGRATION.md).
- **Ledger:** [paper_claim_ledger.md](paper_claim_ledger.md). This pass is [paper_change_log.md](paper_change_log.md).
- **Reading index:** [local_green_global_red_monograph_index.md](../ANA-005-LGGR/local_green_global_red_monograph_index.md).

The mathematical core already says what this level is. LGGR is not one theorem. It is a tower of questions about the same failure: a local report, a local verdict, a finite stage, or a local repair can be green while the global question stays red. Each later question is the same problem with more structure admitted. The core records where that extra structure starts. This paper keeps the questions in one place and teaches them on one finite example, the binary chord-square.

No theorem below is new. The source manuscript is retained as provenance. Stages A–D restate the three former chord notes and the derivation records they cite. Declarations are named only where the source file was opened. Nothing here was compiled.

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

The canonical map is the [integration note](../ANA-005-LGGR/LGGR_ALEPH/LGGR_ALEPH_INTEGRATION.md). The rows below are files opened in this pass. Opening a file is not a build receipt.

| Owner | File opened | What Volume IX uses it for |
| --- | --- | --- |
| `Aleph.Obstruction` | [0.0.0.0.3.Obstruction.lean](../../../../fm/lean/Aleph/0.0.0.0.3.Obstruction.lean) | `O`, `Factors`, and `O_blocks_factors` were present. A witnessed obstruction blocks a total decoder. The proof was not read. |
| `Aleph.Refinement` | [0.0.0.0.4.Refinement.lean](../../../../fm/lean/Aleph/0.0.0.0.4.Refinement.lean) | `Joint`, `joint_adequate`, `joint_eq_iff`, and `joint_least` were read as statements. No cost is defined there. |
| `Aleph.Relation` | [0.0.0.0.1.Relation.lean](../../../../fm/lean/Aleph/0.0.0.0.1.Relation.lean) | `SameAt`, `CriterionRefines`, `infCriterion`, `supCriterion`, `criterion_bounds_need_not_be_represented`, and `finite_nested_attains_infCriterion` are declared. The proofs were not read. |
| `EvaluatorGluingDefect` | [1.1.0.0.21.EvaluatorGluingDefect.lean](../../../../fm/lean/Aleph/1.1.0.0.21.EvaluatorGluingDefect.lean) | Boolean $\Delta$ and the count identities, including `universal_zero_defect_factors` and `singleton_factors_despite_defect`. The proofs were not read. |
| `ContextualRepair` | [0.1.3.2.0.ContextualRepair.lean](../../../../fm/lean/Aleph/0.1.3.2.0.ContextualRepair.lean) | `executed_pair_repair` is declared. The body was not read. |
| `RepairWitnesses` | [0.8.2.1.1.RepairWitnesses.lean](../../../../fm/lean/Aleph/0.8.2.1.1.RepairWitnesses.lean) | `WitnessedExactRepair` is separated from `ExactRepairStatusOnly` by the declarations that were seen. The proofs were not read. |
| `PricedRefinement` | [0.6.4.0.1.PricedRefinement.lean](../../../../fm/lean/Aleph/0.6.4.0.1.PricedRefinement.lean) | `least_distinguishing_not_cheapest` is the declared split between least refinement and cheapest refinement. The proof was not read. |
| Organizational gluing | [Volume II](../ANA-091-LGGR-II/lggr_ii_organizational_gluing.md) | The product defect and the boundary counterexample. `weak_boundary_sufficiency_does_not_force_factorization`, `boundary_carrier_mixing_blocks_quotient_factorization`, and `boundary_carrier_mixing_forces_lggr` are declared in that volume's Lean sources. The proofs were not read. This is not the constraint triangle below. |

`DyadicThreadTopologyPrices` is cited in §2. Volume I's kernel calculus, Volume V's norm geometry, and Volumes VI–VIII stay in their manuscripts. The [claim crosswalk](../ANA-005-LGGR/LGGR_ALEPH/LGGR_CLAIM_CROSSWALK.tsv) still has unresolved inventory rows for VI–VIII. The [verification receipt](../ANA-005-LGGR/LGGR_ALEPH/LGGR_VERIFICATION_RECEIPT.md) says those claims were not verified. This paper does not discharge them.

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
- `Muse001LggrCore.lean`, `Muse002Correspondence.lean`, and `Muse003Criterion.lean` were not promoted. They stay historical, next to [lggr_controls.py](../ANA-005-LGGR/LGGR_ALEPH/lggr_controls.py) and the verification receipt.
- The recommended later layout, with `code/`, `lean4/`, `evidence/`, and `archive/`, was not carried out.

The chord notes [editable_chord_square.md](../ANA-005-LGGR/editable_chord_square.md), [hidden_chord_square.md](../ANA-005-LGGR/hidden_chord_square.md), and [priced_hidden_chord_square.md](../ANA-005-LGGR/priced_hidden_chord_square.md) point to the original ANA-005 exposition. Their historical ownership and references are unchanged.
