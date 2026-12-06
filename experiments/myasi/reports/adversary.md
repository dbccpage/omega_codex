# Adversary: three claims on faithful reporting

## Plan

Shared model, then one verdict per claim. For each claim that stands, record the surviving statement, a short proof, and the smallest finite structure on which a natural misreading fails. Axes that do not break the careful statement are marked as checked, not as objections.

Structure assumed until a counterexample removes it:

- Finite candidate set C.
- Each task t has a domain dom(t) ⊆ C and a required answer n_t(c) for each c in the domain.
- n_t is a function of (t, c): one required answer, not a set of them.
- Conflict graph G: undirected edge a--b if and only if some task has both in its domain and requires different answers. Partial domains are allowed. No edge is added for any other reason.
- A report is a function of the candidate only (not of the task). The decoder is given the task. It is not given the candidate's identity.
- "Minimum number of values" means the minimum cardinality of the image, not the cardinality of a declared codomain that may contain unused symbols.

## Shared lemmas

**Lemma (pairwise edges are the whole obstruction).** Fix ρ: C → R. There exists a decoder δ(task, value) → answer such that δ(t, ρ(c)) = n_t(c) for every task t and every c in dom(t) if and only if ρ is a proper colouring of G.

Proof. If a--b is an edge and ρ(a) = ρ(b), some t puts both in its domain with n_t(a) ≠ n_t(b), so no function δ(t, ·) can return both answers. Conversely, if ρ is proper and c, c' lie in dom(t) with ρ(c) = ρ(c'), then c and c' are not adjacent, so n_t(c) = n_t(c'). Equality is transitive, so every candidate in dom(t) with report value v has one common answer. Set δ(t, v) to that answer on realized pairs. A third candidate cannot break this: any failure is already a disagreeing pair on one task, i.e. an edge. There is no non-pairwise obstruction.

**Lemma (fibres).** Let r: C → R₀, with fibres the nonempty preimages F_v = r⁻¹(v). Let ρ: C → R be a proper colouring. Then r = f ∘ ρ for some f if and only if the sets ρ(F_v) are pairwise disjoint. Cross-edges between fibres need no extra colours: disjoint palettes already give them distinct ρ values. Edges inside a fibre are exactly the edges of the induced subgraph G[F_v].

Consequence. Minimum |im ρ| over proper colourings that determine r equals Σ_v χ(G[F_v]). Lower bound: ρ restricted to F_v is a proper colouring of G[F_v], and the images are disjoint. Upper bound: properly colour each fibre with a private palette of size χ(G[F_v]) and take the union.

**Lemma (tag beside r).** If the decoder is also given r(c), a task-independent tag τ: C → T separates every conflict if and only if τ restricted to each fibre is a proper colouring of that fibre. Cross-edges are already separated by r, even when the tag is reused. Therefore the minimum |im τ| equals max_v χ(G[F_v]). Lower bound: the worst fibre needs that many distinct tags. Upper bound: colour every fibre from a common set of that size.

χ of a nonempty edgeless graph is 1, not 0. A constant tag is one value. Empty preimages are not fibres.

---

## Claim (1) -- CONFIRMED

**Claim.** With no inherited report, and with the decoder given the task and the report value only, the minimum number of distinguishable report values equals χ(G).

**Surviving statement.** Minimum |im ρ| over functions ρ: C → R such that some δ(t, ρ(c)) recovers n_t(c) on every domain equals χ(G). The report does not depend on the task. The decoder may depend on the task. The report need not be injective. The count is the image size.

**Why it stands.** The first lemma is this statement. χ is the minimum image size of a proper colouring.

### Misreading killed by the 5-cycle (required)

False formula: "minimum report values = max over tasks of (the number of distinct answers on that task)". The same number is what a task-dependent report would need (choose ρ after seeing t; on each task, assign one glyph per distinct answer). It is also equal to ω of that one task's conflict graph. It is not χ(G).

**C (the 5-cycle).** C = {0,1,2,3,4}. For each i ∈ {0,1,2,3,4}, task e_i has domain {i, i+1 mod 5}, with n(i) = 0 and n(i+1 mod 5) = 1. No other tasks.

Edges: exactly the five pairs {i, i+1 mod 5}. So G = C₅. Each task has 2 distinct answers, so the false formula returns 2. Also ω(G) = 2.

χ(C₅) = 3. Explicit proper report: ρ(0)=A, ρ(1)=B, ρ(2)=A, ρ(3)=B, ρ(4)=C. The edges 0--1, 1--2, 2--3, 3--4, 4--0 get colours AB, BA, AB, BC, CA, all different.

Decoder (task, colour) → answer:

| task | domain | colour → answer |
| --- | --- | --- |
| e₀ | {0,1} | A→0, B→1 |
| e₁ | {1,2} | B→0, A→1 |
| e₂ | {2,3} | A→0, B→1 |
| e₃ | {3,4} | B→0, C→1 |
| e₄ | {4,0} | C→0, A→1 |

The same colour A is answer 0 on e₀ (candidate 0) and answer 1 on e₁ (candidate 2). That is legal only because the decoder is given the task.

Impossibility of 2 values. Suppose ρ takes values in {0,1}. Along the path, colours must alternate, so ρ(i) ≡ ρ(0) + i (mod 2). Then ρ(4) = ρ(0), but {4,0} is the domain of e₄ and the two required answers differ. No decoder exists on e₄. So the minimum is 3, not 2.

(The triangle is a smaller witness against the false formula alone, and a worse one against the clique misreading. C = {a,b,c}. Task ab: domain {a,b}, n(a)=0, n(b)=1. Task bc: domain {b,c}, n(b)=0, n(c)=1. Task ca: domain {c,a}, n(c)=0, n(a)=1. Each task has 2 answers; G = K₃; χ = ω = 3. The false formula still says 2. It does not separate χ from ω. C₅ is the smallest graph that kills both the false formula and "minimum = ω(G)".)

### Misreading killed by agreement versus identity (required)

False formula: "faithful reports are injective" / "minimum = |C|".

**C.** C = {a, b}. One task t, domain {a, b}, n_t(a) = 0, n_t(b) = 0. No edge. χ = 1. Report ρ(a) = ρ(b) = •. Decoder δ(t, •) = 0. One value suffices, and ρ is not injective. The candidates are distinct; the required answers agree, so the report may agree.

(The same one-value report works with no tasks at all. The task above is the non-vacuous case: agreement on an answer, not absence of a task.)

### Axes checked on (1) that do not break it

- **Hidden task.** Dropped by the claim text ("decoder knows the task"). If it is dropped, the claim fails by impossibility, not by a larger finite palette. Smallest: C = {a}, task t₀ with n(a)=0, task t₁ with n(a)=1. No edge, χ = 1, ρ(a) = •, and δ(t₀,•)=0, δ(t₁,•)=1 works. A decoder that sees only • cannot return both answers. No function of the candidate alone can. Surviving statement: the decoder is given t.
- **Report depends on the task.** That is the false formula above. C₅ refutes it as a reading of claim (1). Surviving statement: ρ is chosen without t.
- **Changing the decoder between tasks.** Allowed, and used in the C₅ table. Forbidding it is the hidden-task failure. The report itself stays fixed across tasks.
- **Codomain versus image.** The minimum is |{A,B,C}| = 3. Naming a larger codomain does not raise the minimum. Unused glyphs are not report values.
- **Inconsistent n_t.** Excluded because n_t is a function. If one pair (t, c) had two required answers, no decoder would exist even on a one-candidate edgeless graph (χ = 1). Not a counterexample inside the claim.
- **Non-pairwise tasks.** None exist under the lemma. C₅'s extra cost over ω is an ordinary odd cycle of pairwise edges, not a hyperedge.

---

## Claim (2) -- CONFIRMED

**Claim.** Retaining r means the new report determines r (some f has r = f ∘ ρ). The minimum number of refined report values equals the sum of χ(G[F]) over the fibres of r.

**Surviving statement.** Minimum |im ρ| over task-independent proper colourings ρ such that ρ(c) = ρ(c') implies r(c) = r(c') equals Σ_v χ(G[F_v]). Palettes on different fibres are disjoint. Cross-edges and outside neighbours add no further colours. The count is the image size of ρ, which is also the number of distinct pairs if one writes ρ as a flat code of (r, local colour).

**Why it stands.** The fibre lemma.

### Misreading: use χ(G), or the max, or |im r|, instead of the sum

Smallest structure where these three numbers disagree with the sum.

**C.** C = {a, b}. No tasks. r(a) = 0, r(b) = 1. Fibres {a} and {b}, each χ = 1. Sum = 2. Max = 1. χ(G) = 1. |im r| = 2 happens to equal the sum here; the next example separates |im r| as well.

Determining r forces ρ(a) ≠ ρ(b): one shared glyph does not determine whether r is 0 or 1. Two values suffice: ρ(a)=α, ρ(b)=β, f(α)=0, f(β)=1. The decoder is vacuous (no tasks). So the minimum is 2, not χ(G) and not the max.

Smallest structure with a real constraint, where |im r|, χ(G), the max, and the sum are all different relative to what is necessary:

**C.** C = {a, b, c}. r(a) = r(b) = 0, r(c) = 1. Task t, domain {a, b}, n(a)=0, n(b)=1. c is in no domain. Edge set: {a--b} only.

Fibres: F₀ = {a,b}, G[F₀] = K₂, χ = 2; F₁ = {c}, χ = 1. Sum = 3. Max = 2. χ(G) = 2. |im r| = 2.

Lower bound. a and b need two distinct ρ values, and both of those values determine r = 0, so neither can be reused on c, which has r = 1. At least 3.

Upper bound. ρ(a)=α, ρ(b)=β, ρ(c)=γ. f(α)=f(β)=0, f(γ)=1. Decoder: δ(t, α)=0, δ(t, β)=1. (c is not in the domain.) Three values, and not fewer.

A scheme that only properly colours G, such as ρ(a)=α, ρ(b)=β, ρ(c)=α, has image size 2 = χ(G) but does not retain r: α occurs on both fibres.

### Misreading: outside neighbours add constraints inside the fibre

**C.** C = {a, b, x}. r(a) = r(b) = 0, r(x) = 1.

- Task t_ax: domain {a, x}, n(a)=0, n(x)=1.
- Task t_bx: domain {b, x}, n(b)=1, n(x)=0.

Edges: a--x and b--x. No edge a--b. There is no task whose domain contains both a and b. Induced G[F₀] is edgeless, χ = 1; G[F₁] has χ = 1. Sum = 2. (χ(G) = 2 as well, so this example is about the fibre, not about beating χ(G).)

Report: ρ(a) = ρ(b) = α, ρ(x) = β. Then f(α)=0, f(β)=1, so r is determined. Image size 2.

Decoder:

- t_ax: α→0, β→1
- t_bx: α→1, β→0

This meets both tasks. a and b share a refined value even though each conflicts with x, and even though the answer each gives against x is different. Those facts do not put an edge inside F₀. Demanding three values, or χ(F₀) = 2, is wrong.

Same conclusion for a complete bipartite cross-cut with both fibres edgeless: internal χ stays 1, the sum stays 2, one glyph per fibre is a proper colouring of K_{2,2} and determines r. Outside neighbours do not inflate the sum.

### Axes checked on (2) that do not break it

- Task-dependent refined reports would replace each fibre's χ by the per-task answer count and could drop a C₅ fibre from 3 to 2. Excluded by the same task-independence as claim (1). On a single C₅ fibre (r constant), claim (2) correctly says Σ χ = 3.
- Reusing a glyph across fibres contradicts "determines r". The three-candidate example is the smallest case with an internal edge where reuse is tempting and illegal.
- Summing χ over connected components inside one fibre is wrong: components of one fibre may share a palette. The claim sums fibres of r, not components. Inside one fibre, two disjoint edges have χ = 2, not 4.
- Inconsistent n_t, hidden task, codomain padding, fresh unused glyphs: same boundaries as claim (1). None of them move the sum.

---

## Claim (3) -- CONFIRMED

**Claim.** If r is delivered separately and one tag is added, the minimum number of tag values equals the maximum of the fibre chromatic numbers.

**Surviving statement.** The decoder is given the task, the value r(c), and a task-independent tag τ(c). It is not given the candidate. Minimum |im τ| equals max_v χ(G[F_v]). Tags may be reused across fibres. This number is not the sum. A constant tag counts as one value; it is not "zero tags" and it is not a fresh glyph per fibre.

**Why it stands.** The tag lemma.

### Misreading: conflate the sum (claim 2) with the max (claim 3)

Smallest structure where sum ≠ max.

**C.** C = {a, b}. No tasks. r(a)=0, r(b)=1. Fibre chromatic numbers are 1 and 1. Max = 1. Sum = 2.

Tag τ(a) = τ(b) = •. One tag value. Decoder is given r already, and there is no task to answer. Claim (3) holds with 1. Claim (2), on the same r, needs 2, because there the report must carry r by itself. Using the sum here buys a second glyph that r's separate delivery already makes unnecessary.

Smallest structure where the max is forced by an edge, and the sum still overshoots.

**C.** C = {a, b, c}. r(a)=r(b)=0, r(c)=1. Task t, domain {a,b}, n(a)=0, n(b)=1. Edge a--b only.

χ(F₀)=2, χ(F₁)=1. Max = 2. Sum = 3.

One tag value is impossible: a and b share r, so they share the pair (r, τ) whenever they share τ, and t requires different answers.

Two tag values suffice: τ(a)=0, τ(b)=1, τ(c)=0. The glyph 0 is reused on the other fibre.

Decoder, which sees r and the tag:

- r=0, τ=0 → answer 0 (candidate a)
- r=0, τ=1 → answer 1 (candidate b)
- c is not in the domain; its tag is irrelevant

Image of τ has size 2, not 3. A third private glyph for c is an unnecessary fresh glyph. It would be required only under claim (2), where r is not side information.

### Misreading: outside neighbours force extra tag values

Same three candidates as in claim (2)'s outside-neighbour example: C = {a, b, x}, r(a)=r(b)=0, r(x)=1, tasks t_ax and t_bx as specified there. Both induced fibres are edgeless. Max = 1.

One tag • on every candidate. Decoder sees r:

- t_ax, r=0 → 0; t_ax, r=1 → 1
- t_bx, r=0 → 1; t_bx, r=1 → 0

Works. The two different answers that a and b give on their own tasks are separated by the task input, not by the tag. No second tag value is required. The sum would say 2; that is claim (2)'s count, not this one.

### Axes checked on (3) that do not break it

- A C₅ fibre forces the max to be 3 even though every task has 2 answers and ω of that fibre is 2. Same edge tasks as claim (1), r constant, one fibre. Tags need 3 values. This is claim (1) inside a fibre; it does not push the number above the max, and a second edgeless fibre does not push it to the sum: reuse the same three tags.
- Hidden task: same one-candidate, two-answer impossibility as claim (1). Surviving statement: the decoder is still given the task, plus r, plus the tag.
- Task-dependent tags would again collapse a C₅ fibre to 2. Excluded.
- Inconsistent n_t: still impossible, independent of how large the tag alphabet is.
- Pairwise lemma: still no hypergraph obstruction inside a fibre. The tag only has to be a proper colouring of each induced subgraph.

---

## Assumptions under which all three claims survive

1. n_t is a function: exactly one required answer on each pair (t, c) with c in the domain. Two required answers on one pair make every minimum undefined (no decoder exists), regardless of χ.
2. The report (claim 1), the refined report (claim 2), and the tag (claim 3) are functions of the candidate only. They are not chosen after seeing the task. If they may depend on the task, all three numerical claims fail on C₅: each task has 2 answers, while χ = 3.
3. The decoder is given the task and may depend on it. It is not given the candidate's identity. Claim (1)'s decoder is given (t, report value) only. Claim (2)'s decoder is given (t, refined report). Claim (3)'s decoder is given (t, r, tag). If the decoder is not given t, already one candidate with two tasks of different answers is impossible, while χ = 1.
4. "Determines r" means r = f ∘ ρ for a function f of the report value alone. The same glyph cannot sit in two fibres. That is why claim (2) sums and why the palettes are disjoint.
5. In claim (3), r is side information. Only the tag's image is counted. Reuse of tag glyphs across fibres is allowed and necessary for the max rather than the sum.
6. The minimum is the cardinality of the image (values that some candidate actually carries). It is not a predeclared codomain, not |C|, not the set of answer symbols, and not a stock of unused fresh glyphs.
7. An edge exists only when one task contains both candidates and requires different answers. Partial domains, agreement on a shared task, and disagreement only via an outside neighbour do not add edges. Induced fibre subgraphs therefore omit cross-edges, and those cross-edges do not increase the sum or the max.
8. Fibres are nonempty. χ = 1 on every nonempty edgeless fibre, so a fibre with no internal conflict contributes 1 to the sum and contributes 1 to the max, not 0.
9. One fixed report (or tag) serves every task. The decoder may change with the task; the colouring may not. Under that split, feasible reports are exactly the proper colourings, so pairwise conflict edges are necessary and sufficient. No non-pairwise obstruction appears.
10. The equalities are about finite chromatic numbers of finite conflict graphs (cardinal sum and cardinal max if C is infinite). They are not the clique number, not the maximum number of distinct answers on a single task, and not the chromatic number of G when the quantity being minimised is a refinement that must determine r or a tag that need not.
