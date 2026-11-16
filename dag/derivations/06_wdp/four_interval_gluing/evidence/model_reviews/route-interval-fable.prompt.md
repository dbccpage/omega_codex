# Verify and finish a finite shared-overlap repair construction

A mechanical search found exactly one survivor among 4096 subsets of the 12 directed cross-inequalities on four nonempty closed integer intervals, across 50625 bounded configurations. Lean 4 core independently established the resulting four-interval theorem and each omitted-inequality countermodel with axiom dependencies propext and Quot.sound. A separate exact finite example on three binary equality/opposition links is pairwise satisfiable and globally inconsistent.

The reviewer below is Claude Opus 5.5. The request reached max_tokens; the visible answer is PARTIAL and ends abruptly. Treat everything in it as a proposal and independently verify or refute it. The actual local Lean already has:
- MinimumInterval := all | closed low high, and Contains
- SplitCycle.interval and JointAttainment
- interval_witness_exact, joint_attainment_iff_intersection
- split_boundary_minimum and split_minimum_interval
- a checked triple_helly and a checked theorem producing six local potentials at one common overlap with individual minimum costs

Provide a complete, constructive finite-family theorem, exact Lean 4 proof sketches without Classical.choice, and a joint-potential construction under explicit hypotheses for one shared root and one other shared vertex and no further overlaps. Address empty and singleton families and invalid intervals. Directly substitute or verify the assembled potential against every original per-cycle cost, including zero-price arcs and ties. Produce a separate exact finite Rust oracle and counterexamples, including why general overlap can fail. Name every interface needed to connect the family theorem to the existing pairwise model. The delta between our checked three-chart theorem and a full global potential over a declared vertex carrier must remain explicit.

Context from the user's review of an action-to-wave paper: the earlier exercise exposed an unaccounted amplitude residual after substitution into the target equation. Treat this as a verification pattern. Derive no continuum or physical connection from the interval result.

## Partial Opus answer

# Repair minima with multiple overlap charts: Helly gluing, cross-inequality necessity, oracle and limits

## 0. Verdicts

| Claim | Verdict | Exact scope |
|---|---|---|
| 1. Pairwise ⇔ common point | **True for finite families** if "every pair" ranges over all index pairs, including `i = j`. If only distinct pairs are used, it fails in exactly one case: a singleton family whose member is an empty ("invalid") interval. For the empty family both sides hold. | Proved below for all of ℤ, not only a bounded box. |
| 2. n-chart gluing | **True conditionally** on the interface A1–A4 in §3, plus A5 orientation normalization. A6 is needed for the distinct-pairs phrasing. It does **not** follow from DER-9152's two-chart iff used as a black box. | Proved relative to the stated assumptions. |
| 3. All 12 cross-inequalities needed | **True** for all integer endpoints and for every family size n. The unique sufficient subset is the full set. The "12" is a property of the grammar, not a representation-free lower bound. | Proved. The finite search becomes a corollary. |
| 4. Oracle and break | A bounded brute-force Rust oracle is given. The smallest break is two triangles sharing r, v and one extra vertex w. The assumption that fails is separation (A4), together with locality of the coupling. | Oracle and code: see the status note below. |

**Status of artifacts.** The Lean and Rust code below was written for Lean 4 core (no Mathlib) and stable Rust. I could not execute either in this session. The acceptance checks are:
- `lean RepairMinima.lean` compiles.
- Each `#print axioms` lists no `Classical.choice`. `propext` and `Quot.sound` may appear.
- `rustc -O oracle.rs && ./oracle` passes all asserts.

Spots most likely to need touch-ups across toolchains: the `split`, `simp only [owner]` and `rw … at h` steps, and the core lemma names `List.mem_cons` and `Int.le_total`.

---

## 1. Definitions

- **ZSet.** Either `all` (all of ℤ) or `icc l h`, meaning `{x | l ≤ x ≤ h}`.
  - `icc l h` is *valid* iff `l ≤ h`.
  - An *invalid* interval (`h < l`) denotes ∅.
- **Family.** A finite list, or a map `Fin n → ZSet`.
- **Pairwise (reflexive).** `∀ i j, S_i ∩ S_j ≠ ∅`, with `i = j` allowed.
  - **Pairwise (distinct).** Only `i ≠ j`.
- **Chart i** (`i : Fin n`). A directed cycle supplied as an *ordered* pair of nonempty arcs:
  - `P_i : r ⇝ v` and `Q_i : v ⇝ r`.
  - It has integer weights and a vertex list `verts_i`.
- **Global potential.** `π : V → ℤ` on the glued vertex set.
- **Relative overlap value.** `δ(π) = π(v) − π(r)`.
- **`Opt_i(π)`.** "Chart i attains its independent minimum under π." This is DER-9152's notion. I have not seen it and do not reconstruct it.
- **`S_i`.** DER-9152's complete set of minimizing relative overlap values: either `all` or `icc l_i h_i`.

---

## 2. Claim 1: finite Helly for ℤ and closed integer intervals

**Theorem 1.** For any finite family `S_1..S_n` of ZSets, valid or not:

(∃x ∀i, x ∈ S_i) ⇔ (∀ i j, S_i ∩ S_j ≠ ∅).

When the condition holds:
- The common set is ℤ if every member is `all`.
- Otherwise it is exactly `[L, H]`, where `L = max l_i` and `H = min h_i` over the interval members.
- The canonical witness is `L` (or 0 if there are no intervals). `L` is the least common point.

**Proof.**
1. (⇒) is immediate.
2. (⇐), no interval members: every member is ℤ, so `x = 0` works.
3. (⇐), with interval members:
   - Let `L = l_k` be the maximal lower bound.
   - For each interval `S_j`, nonemptiness of `S_k ∩ S_j` gives some `y` with `l_k ≤ y ≤ h_j`. Hence `L ≤ h_j`.
   - By maximality, `l_j ≤ L`.
   - So `L ∈ S_j` for every interval member, and trivially `L ∈ ℤ` for the others. ∎

The Lean proof computes `L` by a left fold (`foldLo`) seeded with the first lower bound (`seed`). Finiteness is what makes this witness *computable*. Classically, the integer case would extend to infinite families, because every `l_i` is bounded by any `h_j`; but no search procedure exists in general.

**Empty family.** Both sides hold. The common-point side holds vacuously, the intersection of nothing being ℤ, with witness 0. The pairwise side is vacuous.

**Invalid intervals.**
- With reflexive pairs, the `i = i` instances force each member to be nonempty. Theorem 1 then needs no validity hypothesis.
- With distinct pairs only:
  - For `n ≥ 2`, distinct pairwise meets already force nonemptiness, so the equivalence holds.
  - For `n = 0`, it holds.
  - For `n = 1`, it fails exactly when the member is empty. The minimal counterexample is `[icc 1 0]`.
- So the distinct-pairs version needs an explicit validity check. If invalid intervals are meant to be *errors* rather than ∅, they must be rejected at input. They must not be silently encoded.

---

## 3. Claim 2: n-chart gluing

### Assumptions (the interface the gluing needs from DER-9152)

All assumptions refer to the same fixed `r` (root) and `v` (overlap).

| | Assumption | Role |
|---|---|---|
| **A1** soundness | `Opt_i π → π v − π r ∈ S_i` | Turns a joint minimizer into a common δ. |
| **A2** witness, as *data* | `wit_i : ℤ → V → ℤ` with `δ ∈ S_i → Opt_i(wit_i δ) ∧ wit_i δ r = 0 ∧ wit_i δ v = δ` | "Complete set" plus gauge-normalized extraction. |
| **A3** locality | `π =ρ on verts_i → Opt_i π → Opt_i ρ` | Charts interact only through shared vertices. |
| **A4** separation | `i ≠ j, u ∈ verts_i ∩ verts_j → u = r ∨ u = v` | The only coupling is the scalar δ. |
| **A5** orientation | Every chart is supplied as `(r ⇝ v, v ⇝ r)` with the same `r` and `v`. A chart supplied reversed gets `S ↦ −S` (`all ↦ all`, `[l,h] ↦ [−h,−l]`). | Consistent sign of δ. |
| **A6** (distinct-pairs reading only) | Each `S_i ≠ ∅` | Excludes the n = 1 failure from §2. |

Notes on the assumptions:
- r ≠ v and nonempty arcs are DER-9152's concerns. The gluing proof does not use them. Only clause (b) of Theorem 2 needs `r ≠ v`.
- A4 only needs intersections *contained in* {r, v}. "Precisely" additionally requires `r, v ∈ verts_i`, which DER-9152's definition of `S_i` presupposes.
- A3 cannot be dropped, even with A4. Take three charts on disjoint vertices whose `Opt` conditions talk about each other's vertices: `π(a)=π(b)`, `π(b)=π(c)`, `π(a)≠π(c)`, with all `S_i = ℤ`. Every pair is jointly attainable, but no π satisfies all three.

### Theorem 2

Assume A1–A4, with charts indexed by `Fin n`. Then:

(a) The following are equivalent:
- (∃π ∀i Opt_i π)
- (∀ i j ∃π, Opt_i π ∧ Opt_j π)
- (∀ i j, S_i ∩ S_j ≠ ∅)
- ⋂ S_i ≠ ∅

(b) If r ≠ v, then `{π(v) − π(r) : ∀i Opt_i π} = ⋂ S_i` exactly. That is, the family's complete set is ℤ or `[max l, min h]`.

(c) The witness is `π* = glue(δ*)` with `δ* = max l_i` (0 if none).

(d) Under A6, "every pair" may mean distinct pairs.

**Proof of (a).**
- (1⇒2) Trivial.
- (2⇒3) Apply A1 to each joint minimizer.
- (3⇒4) Theorem 1.
- (4⇒1) By the gluing step below.

**Proof of (b).** "⊆" is A1. "⊇" is the gluing step applied at an arbitrary δ ∈ ⋂ S_i.

**Gluing step.** Write `owner(u)` for the first `i` with `u ∈ verts_i`. It is computable because membership is decidable. Then

```
glue(δ)(u) = 0                 if u = r      (zero root price, gauge)
           = δ                 if u = v
           = wit_owner(u)(δ)(u) if u lies in some chart
           = 0                 otherwise     (zero default price)
```

- By A4, for `u ∈ verts_i \ {r, v}`, `owner(u) = i`.
- By A2, `glue(δ)` agrees with `wit_i(δ)` on all of `verts_i`.
- By A3, `Opt_i(glue δ)`. ∎

**Relation to DER-9152.** The n = 2 instance re-derives DER-9152's two-chart statement from A1–A4. Conversely, the bare two-chart iff does not imply the n-chart claim; A1–A3 are what carry it.

### Construction items requested

- **Finite indexing.** `Fin n` (n = 0 is allowed: π ≡ 0 works vacuously). Index order affects neither δ*, since max is order-independent, nor π* on chart vertices, by A4.
- **Ordered charts.** Each chart is an ordered pair of arcs (A5), and the family is indexed.
- **Potential gluing.** `glue` above. The union graph is n arc-pairs glued at {r, v}.
- **Zero prices.** Exactly two zeros are fixed:
  1. **