# Faithful reports and fibre refinement

## Plan and statements being proved

Reading fixed before the proofs (no external theorems; chromatic number is defined below, not cited):

- `C` is finite. The vertex set of the conflict graph is `C`.
- Each task is a pair `(C_t, n_t)` with `C_t ⊆ C` and `n_t : C_t → A_t` a total function ("single-valued"). Equality of answers is equality in `A_t`, and is compared only inside that one task.
- `r : C → V` is a total function. Its nonempty fibres `F = r^{-1}(v)` partition `C`.
- In (D) the decoder is still task-indexed. Originally it is `δ(t, s)` with `s = ρ(c)`. "Instead receives the pair `(r(c), τ(c))`" means the cell-side input `s` is replaced by that pair, so the decoder is `δ(t, v, u)` with `v = r(c)` and `u = τ(c)`. The alternative reading that drops `t` is rejected after the partial-domain example: it cannot return two different task-answers for one cell, and it contradicts the problem's own remark that the decoder uses the task.

Statements:

- **A.** A report `ρ : C → S` is faithful if and only if it is a proper colouring of `G`.
- **B.** Therefore the minimum of `|ρ(C)|` over faithful reports equals `χ(G)`.
- **C.** Among faithful reports that also satisfy `ρ(x) = ρ(y) ⇒ r(x) = r(y)`, the minimum of `|ρ(C)|` equals `Σ_F χ(G[F])`, sum over nonempty fibres. Disjoint palettes are forced; cross-fibre edges add no further colour demand; inside each fibre, `χ(G[F])` colours are necessary and sufficient.
- **D.** Among tags `τ` that are faithful for the decoder `δ(t, r(c), τ(c))`, the minimum of `|τ(C)|` equals `max_F χ(G[F])`. Reuse of tag values across fibres is valid; a fibre of largest induced chromatic number forces the maximum.

No step below is left as a sketch. Assumptions that are readings rather than deductions are listed again in the final status.

## Definitions

**Conflict graph.** `G = (C, E)` where, for distinct `x, y ∈ C`,

`{x, y} ∈ E` if and only if there exists a task `t` with `x ∈ C_t`, `y ∈ C_t`, and `n_t(x) ≠ n_t(y)`.

There are no loops. A pair that never co-occurs in one task domain is not an edge, whatever answers other tasks assign to its endpoints separately.

**Induced subgraph.** For `F ⊆ C`, `G[F] = (F, {e ∈ E : e ⊆ F})`.

**Proper colouring.** A total map `ρ : C → S` is a proper colouring of `G` when `{x, y} ∈ E` implies `ρ(x) ≠ ρ(y)`. The same wording applies to `G[F]` and maps `F → S`.

**Chromatic number.** `χ(G)` is the least cardinality `|ρ(C)|` among all sets `S` and all proper colourings `ρ : C → S`. Likewise `χ(G[F])`.

This minimum exists. If `C = ∅`, the empty map has image cardinality `0`, so `χ(G) = 0`. If `C ≠ ∅`, the identity `id : C → C` is a proper colouring (distinct vertices receive distinct values), so some proper colouring has image size in `{1, …, |C|}`. A nonempty finite set of positive integers has a least element.

**Constant set.** For `U ⊆ C_t`, `U` is `n_t`-constant when for all `c, c' ∈ U`, `n_t(c) = n_t(c')`. The empty set and every singleton are `n_t`-constant.

**Faithful report.** `ρ : C → S` is faithful when for every task `t` and every `s ∈ S`, the set `{c ∈ C_t : ρ(c) = s}` is `n_t`-constant.

When that set is nonempty, define `δ(t, s)` to be `n_t(c)` for any `c` in it. Faithfulness says the choice of `c` does not matter, and `δ(t, ρ(c)) = n_t(c)` for every `c ∈ C_t`. Colours outside `ρ(C_t)` contribute only the empty set.

**Fibre-constrained report.** A faithful `ρ` is fibre-constrained (relative to `r`) when `ρ(x) = ρ(y)` implies `r(x) = r(y)`.

**Fibre-faithful tag.** `τ : C → T` is fibre-faithful when for every task `t`, every `v ∈ V`, and every `u ∈ T`, the set

`{c ∈ C_t : r(c) = v and τ(c) = u}`

is `n_t`-constant. The decoder value `δ(t, v, u)` is then the common `n_t` value on that set when the set is nonempty.

## Lemma 1 (pairwise form of faithfulness)

`ρ` is faithful if and only if, for every task `t` and all `x, y ∈ C_t`,

`ρ(x) = ρ(y)` implies `n_t(x) = n_t(y)`.

**Proof.** Suppose `ρ` is faithful, `x, y ∈ C_t`, and `ρ(x) = ρ(y) = s`. Then both points lie in `{c ∈ C_t : ρ(c) = s}`, which is `n_t`-constant, so `n_t(x) = n_t(y)`.

Conversely, fix `t` and `s`, and let `U = {c ∈ C_t : ρ(c) = s}`. Take any `x, y ∈ U`. Then `ρ(x) = ρ(y)`, so the pairwise hypothesis gives `n_t(x) = n_t(y)`. Thus `U` is `n_t`-constant. ∎

## Lemma 2 (faithful iff proper)

**Theorem A.** `ρ` is faithful if and only if `ρ` is a proper colouring of `G`.

**Proof.** Suppose `ρ` is faithful and `{x, y} ∈ E`. By the edge rule there is a task `t` with `x, y ∈ C_t` and `n_t(x) ≠ n_t(y)`. Lemma 1 then forbids `ρ(x) = ρ(y)`. So `ρ` is proper.

Suppose `ρ` is proper. Fix a task `t` and `x, y ∈ C_t` with `ρ(x) = ρ(y)`. Then `{x, y}` is not an edge. By the edge rule, this task does not demand unequal answers, and `n_t` is a function on `C_t`, so `n_t(x) = n_t(y)`. Lemma 1 says `ρ` is faithful. ∎

The decoder clause in the definition is the same condition: `δ(t, s)` is well-defined exactly because each nonempty set `{c ∈ C_t : ρ(c) = s}` carries one `n_t` value, and it is correct on that set by construction. Lemma 1 is that statement unpacked per pair. Proper colouring forbids exactly the pairs where some one task co-contains the two vertices and assigns them different answers. No higher-arity constraint appears: an `n_t`-constant set is one on which every pair agrees, and agreement is an equivalence relation on `A_t`.

## Theorem B

The minimum of `|ρ(C)|` over faithful `ρ` equals `χ(G)`.

**Proof.** By Theorem A the two families of maps are identical, and both minima are minima of the image cardinality over that family. `χ(G)` was defined as that minimum, and the opening paragraph of the definition shows the minimum exists for finite `C`. Unused colours do not affect `|ρ(C)|`: the image size already discards values in `S` that `ρ` does not take. ∎

## Lemma 3 (disjoint palettes)

Let `ρ : C → S` be any total map, not yet assumed faithful. The following are equivalent:

1. `ρ(x) = ρ(y)` implies `r(x) = r(y)`.
2. If `F` and `F'` are distinct nonempty fibres, then `ρ(F) ∩ ρ(F') = ∅`.

When either holds, `ρ(C)` is the disjoint union of the sets `ρ(F)` over nonempty fibres, so `|ρ(C)| = Σ_F |ρ(F)|`.

**Proof.** If (1) holds and a colour `s` lies in both `ρ(F)` and `ρ(F')`, then `s = ρ(x) = ρ(y)` for some `x ∈ F` and `y ∈ F'`, so `r(x) = r(y)`, so `F = F'`. If (2) holds and `ρ(x) = ρ(y)`, the common value lies in `ρ(r^{-1}(r(x))) ∩ ρ(r^{-1}(r(y)))`, so those fibres coincide and `r(x) = r(y)`. The image formula is the partition of a disjoint union into the blocks that meet it. ∎

So the side condition in (C) forces disjoint palettes by itself. It does not depend on `G`, and it separates even nonadjacent vertices that lie in different fibres.

## Lemma 4 (restriction)

If `ρ` is a proper colouring of `G`, then for every `F ⊆ C` the restriction `ρ|F` is a proper colouring of `G[F]`. In particular `|ρ(F)| ≥ χ(G[F])` whenever `F ≠ ∅` (and also when `F = ∅`, both sides being `0`).

**Proof.** Every edge of `G[F]` is an edge of `G` with both ends in `F`, so `ρ` already gives its ends different values. The inequality is the definition of `χ(G[F])` as a minimum. ∎

## Theorem C

**Minimum.** Let `M_C` be the minimum of `|ρ(C)|` over fibre-constrained faithful reports. Then

`M_C = Σ_F χ(G[F])`,

sum over nonempty fibres of `r`. Both the minimum and the sum exist: `C` is finite, there is at least the identity colouring, which is faithful by Theorem A and fibre-constrained because it is injective, and only finitely many nonempty fibres occur.

**Disjoint palettes are forced.** A feasible `ρ` satisfies (1) of Lemma 3, hence has pairwise disjoint fibre images, hence `|ρ(C)| = Σ_F |ρ(F)|`.

**Induced chromatic number is necessary inside each fibre.** Such a `ρ` is faithful, hence a proper colouring of `G` by Theorem A, hence `|ρ(F)| ≥ χ(G[F])` by Lemma 4. Therefore

`|ρ(C)| = Σ_F |ρ(F)| ≥ Σ_F χ(G[F])`,

and `M_C` is at least the sum.

**Induced chromatic number is sufficient inside each fibre, and cross-fibre edges add no further colour demand.** For each nonempty fibre `F = r^{-1}(v)` choose a proper colouring `c_F : F → {1, …, χ(G[F])}` whose image has size exactly `χ(G[F])`. Such a map exists by definition of `χ(G[F])`: some proper colouring has that image size, and bijection with `{1, …, χ(G[F])}` renames it. Define `ρ : C → V × ℕ` by

`ρ(x) = (r(x), c_{r^{-1}(r(x))}(x))`.

Then `|ρ(F)| = χ(G[F])` and the palettes are disjoint because the first component is the fibre label. Lemma 3 gives `|ρ(C)| = Σ_F χ(G[F])` and gives the side condition `ρ(x) = ρ(y) ⇒ r(x) = r(y)`.

It remains only to check that `ρ` is a proper colouring of `G`; Theorem A then yields faithfulness. Let `{x, y} ∈ E`.

- If `r(x) = r(y) = v`, then `{x, y}` is an edge of `G[r^{-1}(v)]`, so `c_{r^{-1}(v)}(x) ≠ c_{r^{-1}(v)}(y)`, so `ρ(x) ≠ ρ(y)`.
- If `r(x) ≠ r(y)`, then the first components differ, so `ρ(x) ≠ ρ(y)`.

The second case is every cross-fibre edge. The side condition has already assigned those ends different colours. No extra colour is required to meet them, and the construction uses none: its image size equals the sum of the induced chromatic numbers and does not depend on which cross-fibre edges are present. Adding or deleting cross-fibre edges does not change any `G[F]`, nor the case split above, so it does not change `M_C`.

Thus a fibre-constrained faithful report of image size `Σ χ(G[F])` exists, so `M_C` is at most the sum. Combined with the preceding inequality, equality holds.

**What the three clauses say, in one line.** Private palettes are mandatory; once they are private, every cut edge is already properly coloured; the only inequalities that still cost colours are the edges inside fibres, and those cost exactly `χ(G[F])` on fibre `F`.

## Theorem D

**Fibre-faithful iff each fibre is properly tagged.** `τ` is fibre-faithful if and only if, for every nonempty fibre `F`, the restriction `τ|F` is a proper colouring of `G[F]`.

**Proof.** Suppose `τ` is fibre-faithful and `{x, y}` is an edge of `G[F]`, with `F = r^{-1}(v)`. Some task `t` contains both and has `n_t(x) ≠ n_t(y)`. If `τ(x) = τ(y) = u`, both points lie in `{c ∈ C_t : r(c) = v and τ(c) = u}`, which is not `n_t`-constant. So `τ(x) ≠ τ(y)`.

Conversely, suppose every restriction `τ|F` is proper. Fix `t`, `v`, `u`, and two points `x, y` of `U = {c ∈ C_t : r(c) = v and τ(c) = u}`. They lie in one fibre `F = r^{-1}(v)` and have the same tag. They are not joined by an edge of `G[F]`. The edge rule for this same task `t` therefore gives `n_t(x) = n_t(y)`. So `U` is `n_t`-constant. ∎

Cross-fibre edges never enter this argument. Two endpoints in different fibres cannot lie together in one set `U`, because that set fixes a single value of `r`. Equal tags on those endpoints do not threaten fibre-faithfulness.

**Reuse is valid, and the minimum equals the max.** Let `m = max_F χ(G[F])`, the maximum over nonempty fibres. If `C = ∅` there are no nonempty fibres; set `m = 0`. The empty tag has image size `0`. Now assume `C ≠ ∅`, so at least one fibre is nonempty and `m ≥ 1` only if some fibre needs a colour; an edgeless nonempty fibre has `χ = 1`, since a constant map is proper and the image of a total map on a nonempty set is nonempty. In all cases `m` is a well-defined nonnegative integer: the set of induced chromatic numbers is a finite nonempty set of integers when `C ≠ ∅`.

For each nonempty `F` choose a proper colouring `c_F : F → {1, …, χ(G[F])}` with image of that size, and define `τ(x) = c_F(x)` for `x ∈ F`, using the same integer symbols for every fibre. By the preceding equivalence `τ` is fibre-faithful. Every value `τ` takes lies in `{1, …, m}`, and a fibre `F*` with `χ(G[F*]) = m` contributes all of `{1, …, m}` if `m ≥ 1`. If `m = 0`, then `C = ∅`. So `|τ(C)| = m`.

Reuse is this construction: a tag integer used on `F` may be used again on `F'`. The decoder input is the pair `(r(c), τ(c))`, so the shared integer is paired with different fibre labels and is a different decoder argument. The equivalence proof did not require `τ(F)` and `τ(F')` to be disjoint.

**The worst fibre forces the max.** Let `τ` be any fibre-faithful tag, and let `F*` attain the maximum, `χ(G[F*]) = m`. By the equivalence, `τ|F*` is a proper colouring of `G[F*]`, so `|τ(F*)| ≥ m`. But `τ(F*) ⊆ τ(C)`, so `|τ(C)| ≥ m`.

Therefore the minimum of `|τ(C)|` over fibre-faithful tags is exactly `m = max_F χ(G[F])`.

The same lower bound shows that cross-fibre edges add nothing to the tag cost: they are invisible to every `G[F]` and to the sets `U` above, and the lower bound is already achieved with shared tags whether or not those edges exist.

## Corollary (no cut: ordinary chromatic number collapses to the max)

If `G` has no cross-fibre edge, then `χ(G) = max_F χ(G[F])`.

**Proof.** Lemma 4 gives `χ(G[F]) ≤ χ(G)` for each `F`, so the max is at most `χ(G)`. The shared-tag map `τ` just constructed is a proper colouring of the whole of `G`: an edge has both ends in one fibre (there is no cross edge), and `τ` is proper on that fibre. Its image has size `m`. So `χ(G) ≤ m`. ∎

This is not Theorem B under the fibre constraint. Theorem C forbids the sharing this corollary uses. With no cut edges, ordinary `χ` equals the (D) quantity and can be strictly smaller than the (C) quantity. The next section is an instance.

## Four-vertex example: sum 4, max 2

Let `C = {a, b, c, d}` and let `r(a) = r(b) = p`, `r(c) = r(d) = q`, with `p ≠ q`. The nonempty fibres are `F_p = {a, b}` and `F_q = {c, d}`.

Tasks, and no others:

- `t_ab`: domain `{a, b}`, `n(a) = 0`, `n(b) = 1`.
- `t_cd`: domain `{c, d}`, `n(c) = 5`, `n(d) = 7`.

Edges. `t_ab` co-contains `a` and `b` and assigns unequal answers, so `{a, b} ∈ E`. `t_cd` likewise puts `{c, d} ∈ E`. No task domain contains a cross pair, so there is no cross-fibre edge. Hence `G[F_p]` is a single edge, `G[F_q]` is a single edge.

`χ(G[F_p]) = 2`: the two ends of an edge need two colours, and the map `a ↦ 1`, `b ↦ 2` is proper. Likewise `χ(G[F_q]) = 2`. Therefore

`Σ_F χ(G[F]) = 4`, `max_F χ(G[F]) = 2`.

The corollary gives `χ(G) = 2` as well. The fibre constraint of (C) still costs `4`, because it forbids the sharing that makes ordinary `χ` equal `2`.

**Scheme for (C): private palettes, image size 4.**

`ρ(a) = (p, 1)`, `ρ(b) = (p, 2)`, `ρ(c) = (q, 1)`, `ρ(d) = (q, 2)`.

The four values are distinct, so `|ρ(C)| = 4`. Equal colours occur only at a vertex compared with itself, so `ρ(x) = ρ(y) ⇒ r(x) = r(y)`. Both edges receive two colours, so `ρ` is proper, hence faithful by Theorem A. Explicitly: under `t_ab` each colour meets the domain in at most one vertex; likewise under `t_cd`. A decoder `δ(t, s)` sees a singleton or nothing.

Fewer than `4` colours is impossible for a fibre-constrained faithful report. Disjoint palettes and `|ρ(F_p)| ≥ 2`, `|ρ(F_q)| ≥ 2` force `|ρ(C)| ≥ 4`. A split `3 = 2 + 1` would leave one copy of `K_2` with one colour.

**Scheme for (D): shared tags, image size 2.**

`τ(a) = 1`, `τ(b) = 2`, `τ(c) = 1`, `τ(d) = 2`.

`|τ(C)| = 2`. On `F_p` the unique edge is bi-chromatic; on `F_q` likewise. By the equivalence in Theorem D, `τ` is fibre-faithful. One decoder table:

| task | pair received | decoded answer |
| --- | --- | --- |
| `t_ab` | `(p, 1)` | `0` |
| `t_ab` | `(p, 2)` | `1` |
| `t_cd` | `(q, 1)` | `5` |
| `t_cd` | `(q, 2)` | `7` |

Tag `1` is reused on `a` and on `c`. The pairs `(p, 1)` and `(q, 1)` differ, and they decode to `0` and `5`, which differ. The decoder is using the fibre label, not the tag alone.

Fewer than `2` tags is impossible: `τ(F_p)` would be a proper colouring of an edge graph, so `|τ(C)| ≥ |τ(F_p)| ≥ 2`. The same bound comes from `F_q`.

This pair of schemes separates the sum from the max on one graph and one `r`: the constrained report needs four values; the tagged report, given `r` at the decoder, needs two.

## Partial-domain example: non-co-occurrence is not a conflict

Let `C = {1, 2}`.

- Task `t_1`: domain `{1}`, answer `n_{t_1}(1) = 0`.
- Task `t_2`: domain `{2}`, answer `n_{t_2}(2) = 1`.

No task domain contains both vertices. The edge rule therefore puts no edge in `G`, regardless of `0 ≠ 1`. The graph is two isolated vertices. A constant map is proper, and two colours are unnecessary, so `χ(G) = 1`.

**One report value.** Let `ρ(1) = ρ(2) = ●`.

- Under `t_1`, the set of domain points coloured `●` is `{1}`, which is `n_{t_1}`-constant. Set `δ(t_1, ●) = 0`.
- Under `t_2`, the set is `{2}`. Set `δ(t_2, ●) = 1`.

Theorem A agrees: there is no edge to violate. The same stored value is a correct report because the decoder is given the task. The answer symbol `0` is an output of `δ(t_1, ·)`, not a global colour, and it is never placed in one set with the output `1` of `δ(t_2, ·)`.

**The stronger rule is a different model, and it is false for this one.** Consider the rule that inserts an edge between distinct vertices whenever their answer symbols differ, dropping co-occurrence: here `0 ≠ 1`, so the rule adds `{1, 2}` and reports chromatic number `2`. That rule rejects `ρ`, which the definition accepts. Hence it does not characterise faithfulness.

It is stronger because every true conflict edge has unequal answers, so every true edge would still be present, but the converse fails: unequal symbols without a common task are not edges of `G`. It is false because faithfulness of this `ρ` is checked by the sets written above, and both sets are constant. The comparison `n_{t_1}(1) ≠ n_{t_2}(2)` is not a hypothesis of Lemma 1. Lemma 1 quantifies over one task at a time and only over pairs inside that task's domain.

Co-occurrence with equal answers is also not a conflict: the edge rule requires unequal answers inside the witnessing task. Both halves are required. A model that promotes bare symbol inequality to an edge treats answer symbols as if they were already report colours, or as if every task domain were the whole of `C`. That is a different specification. Under the specification proved here, the task index is what lets one report value decode to `0` on `t_1` and to `1` on `t_2`.

(The contrasting case, not needed for the counterexample but exact: if a single task had domain `{1, 2}` and answers `0` and `1`, then `{1, 2}` would be an edge, `χ` would be `2`, and the constant report would be unfaithful. The split into two domains is the whole of the distinction.)

## Status

**Proved, under the readings at the top.** A, B, C (disjoint palettes; cut edges free once palettes are private; induced `χ` necessary and sufficient on each fibre; minimum equals the sum), D (fibrewise proper tagging; reuse across fibres; minimum equals the max), the no-cut corollary `χ = max`, the four-vertex separation with both schemes, and the partial-domain separation of the conflict rule from bare symbol inequality.

**Not used.** No external graph-theoretic theorem. Finiteness of `C` supplies the minima. Renaming of colours is spelled as an explicit bijection onto an initial segment of the positive integers, or as pairing with the fibre label.

**Rejected reading, not left open.** A decoder that receives only `(r(c), τ(c))` and not the task cannot be correct when two tasks assign different answers to one cell, and it cannot express the partial-domain table `δ(t_1, ●) = 0`, `δ(t_2, ●) = 1`. The theorems are for `δ(t, r(c), τ(c))`.

**No remaining mathematical gap inside those readings.** Empty `C` is included (`χ = 0`, empty sum and empty max taken to be `0`). Empty fibres are omitted from the sum and the max; giving them `χ = 0` would not change either quantity. Isolated vertices, including a whole edgeless nonempty fibre (`χ = 1`), are covered by the same definitions. Tasks that disagree on a shared cell do not create an edge and do not break A-D, because every constant-set check and every decoder call is per task.

=== END OF ANSWER ===
