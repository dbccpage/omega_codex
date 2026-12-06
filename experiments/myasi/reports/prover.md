# Task-independent reports and the conflict graph

## Plan

Prove three equivalences, each with necessity and sufficiency, for a finite candidate set and partial task domains.

1. With no inherited report, the least number of report values that a task-independent report can use and still let a decoder recover every required answer is the chromatic number of the conflict graph.
2. If the new report must retain an existing report r (r is a function of the new report alone), that least number is the sum of the chromatic numbers of the subgraphs induced by the fibres of r.
3. If r is kept as its own channel and one auxiliary tag is added, the least number of tag values actually used is the maximum of those same fibre chromatic numbers.

Then record the five-cycle fact: each edge-task separately forces only two values, but one report that serves every edge-task at once forces three. Give an explicit 3-coloring and decoder, and prove that two values are impossible.

No Z(D(a,b)) notation is used. Nothing here is claimed as a foundation.

## Assumptions (in force for every statement below)

The candidate set C is finite. The set of tasks is arbitrary. Each task t comes with a domain C_t ⊆ C, which may be a proper subset of C, and with a required answer n_t(c) defined for every c in C_t. The map n_t is single-valued: one candidate and one task determine at most one required answer. Only equality and inequality of answers on the same task are used; answer symbols from different tasks are not identified, and the codomain of n_t may be any set.

A report ρ: C → S is a function of the candidate alone. It does not take the task as an argument. The coding scheme (the function ρ, and likewise r and τ when they are present) is known to the decoder. On an occurrence of candidate c under task t, the decoder is told t and the report value ρ(c), and is not told c, nor any other identifier of c. Correctness is universal on the domain: the decoder's output on (t, ρ(c)) must equal n_t(c) for every task t and every c in C_t. Inputs that never arise need not be specified.

The conflict graph is the undirected simple graph G with vertex set C and an edge {a,b}, a ≠ b, if and only if there exists at least one task t such that a ∈ C_t, b ∈ C_t, and n_t(a) ≠ n_t(b). There is no loop at a vertex, because n_t is single-valued. If a and b never lie together in any task domain, then {a,b} is not an edge, even when some answer symbols associated with a and with b happen to look different. An edge is unordered, so the relation is symmetric.

"Distinguishable report values actually used" means the cardinality of the image ρ(C), not the cardinality of a declared codomain that may contain unused symbols. Equivalently one may require ρ to be surjective onto S and then minimise |S|. The same counting applies to a tag τ.

Retaining an existing total report r: C → R means that ρ(x) = ρ(y) implies r(x) = r(y). Equivalently, there is a function g such that r = g ∘ ρ: the value r(c) is recoverable from ρ(c) alone, with no further look at c. Equivalently, the fibres of r are assigned pairwise disjoint palettes of report values. In the tag scheme, r is not recovered from the tag: the decoder is given the pair (r(c), τ(c)) together with t, and the quantity minimised is |τ(C)|.

These restrictions are necessary for the equalities. If the report were allowed to depend on the task, each task could be served by its own separation and the cost would not be χ(G). If the decoder were told c itself, a constant report would do. If retention only meant that r was stored beside ρ, the cost would be the maximum in (3), not the sum in (2). A fixed declared codomain can include unused symbols, so its size need not equal the minimum realized width.

Empty candidate set: if C = ∅, the empty function has empty image, there are no tasks with a nonempty domain to satisfy, and all three minima below are 0. The rest of the note treats the formulae in that case as the empty sum and the maximum of the empty family of positive integers, both read as 0. For nonempty C every nonempty edgeless induced subgraph has chromatic number 1, not 0.

## Definitions

A proper colouring of a graph H is a function f from V(H) to some set such that every edge of H has unequal colours at its ends. The chromatic number χ(H) is the least cardinality of the image of a proper colouring of H. If V(H) is nonempty then 1 ≤ χ(H) ≤ |V(H)|, since the identity colouring is proper and a nonempty edgeless graph admits a constant colouring. The colouring number is attained: C is finite, so only finitely many partitions need be considered.

For F ⊆ C, G[F] is the induced subgraph: vertex set F, and those edges of G that have both ends in F.

The fibres of r are the nonempty sets F_y = {c ∈ C : r(c) = y} as y runs over r(C). Empty preimages are ignored and do not appear in the sums or maxima below.

## Lemma (separation criterion)

Let ρ: C → S be a report. The following are equivalent.

(i) There exists a decoder d, a function of the pair (t, s), such that d(t, ρ(c)) = n_t(c) for every task t and every c ∈ C_t.

(ii) For every task t and all a, b ∈ C_t, if n_t(a) ≠ n_t(b) then ρ(a) ≠ ρ(b).

(iii) ρ is a proper colouring of G.

Proof. (i) ⇒ (ii). Suppose n_t(a) ≠ n_t(b) but ρ(a) = ρ(b) = s. Then d(t, s) would have to equal both n_t(a) and n_t(b), which is impossible.

(ii) ⇒ (iii). If {a,b} is an edge of G, the definition of G supplies a task t with a, b ∈ C_t and n_t(a) ≠ n_t(b). Clause (ii) forces ρ(a) ≠ ρ(b).

(iii) ⇒ (i). Define d(t, s) as follows. If some candidate of C_t receives the value s under ρ, choose one such candidate c_0 and set d(t, s) = n_t(c_0). This does not depend on the choice: if c_1 ∈ C_t also has ρ(c_1) = s and if n_t(c_1) ≠ n_t(c_0), then {c_0, c_1} would be an edge of G with both ends the same colour, contradicting (iii). If no candidate of C_t receives s, leave d(t, s) undefined. That input never occurs for task t. For every c ∈ C_t one then has d(t, ρ(c)) = n_t(c), because c itself is an admissible choice of c_0.

Thus a task-independent report works if and only if it is a proper colouring of the conflict graph, and the decoder reads the unique answer that the task assigns to the colour class inside C_t. Partial domains are already accounted for: only pairs inside a common C_t can form an edge, and the decoder is obliged only on C_t.

## (1) No inherited report

Claim. The minimum of |ρ(C)| over reports ρ that admit a correct decoder equals χ(G).

Sufficiency. By definition of χ(G) there exists a proper colouring ρ whose image has size χ(G). By the lemma, ρ admits a correct decoder. Hence the minimum is at most χ(G).

Necessity. Suppose ρ admits a correct decoder. By the lemma, ρ is a proper colouring of G, so |ρ(C)| ≥ χ(G).

Therefore the minimum equals χ(G). The same number is the least |S| for which some surjective ρ: C → S admits a correct decoder.

The hypothesis that ρ does not depend on t is used here: the one function ρ has to be a proper colouring for every edge at once, including edges that come from different tasks. A separate report for each task would need only enough values to separate that task's own pairs.

## (2) Reports that retain r

Claim. The minimum of |ρ(C)| over reports ρ that admit a correct decoder and that retain r equals Σ_F χ(G[F]), the sum running over the fibres F of r.

Necessity. Let ρ retain r and admit a correct decoder. Retention says that if x and y lie in different fibres then ρ(x) ≠ ρ(y): the images ρ(F) for distinct fibres F are pairwise disjoint. Hence |ρ(C)| = Σ_F |ρ(F)|.

Fix a fibre F. The restriction ρ|F is a proper colouring of G[F]. Indeed, if {a,b} is an edge of G[F], then {a,b} is an edge of G, so the lemma gives ρ(a) ≠ ρ(b). Therefore |ρ(F)| ≥ χ(G[F]), and |ρ(C)| ≥ Σ_F χ(G[F]).

Sufficiency. For each fibre F choose a proper colouring f_F of G[F] whose image has size exactly χ(G[F]), and choose these images pairwise disjoint as F varies (possible because the fibres are finitely many and each chromatic number is finite; assign each fibre its own set of that many fresh symbols). Define ρ on F by ρ|F = f_F, and do this for every fibre. Then ρ is defined on all of C, the images ρ(F) are pairwise disjoint, and |ρ(C)| = Σ_F χ(G[F]).

Retention: if ρ(x) = ρ(y), then x and y lie in the same fibre, because distinct fibres use disjoint palettes, so r(x) = r(y).

Decoder: ρ is a proper colouring of the whole of G, not only of the induced subgraphs. An edge of G with both ends in one fibre is properly coloured by construction. An edge of G with ends in different fibres receives two colours from different palettes, hence unequal colours. The lemma therefore supplies a correct decoder from (t, ρ(c)) alone. In particular the decoder does not need a separate copy of r; retention has already made r a function of ρ.

Combining the two directions, the minimum equals the sum.

Disjointness of the palettes is the whole difference between this sum and the maximum in (3). Reusing a colour on two fibres would leave r unrecoverable from ρ whenever those two vertices were assigned the same colour, and would also drop the image cardinality below the sum whenever both fibres actually used that colour.

## (3) Inherited channel plus one tag

Claim. The minimum of |τ(C)| over maps τ: C → T such that the joint report (r, τ) admits a correct decoder equals max_F χ(G[F]), the maximum running over the fibres F of r. A nonempty edgeless fibre contributes the value 1 and does not raise the maximum unless every fibre has chromatic number 1, in which case the minimum is 1 whenever C is nonempty.

Joint correctness means: there is a function d of the triple (t, y, s) such that d(t, r(c), τ(c)) = n_t(c) for every task t and every c ∈ C_t.

Auxiliary criterion. Such a d exists if and only if, for every fibre F, the restriction τ|F is a proper colouring of G[F].

Proof of the criterion. Suppose d exists, F is a fibre, and {a,b} is an edge of G[F]. Then r(a) = r(b) = y, say, and some task t has a, b ∈ C_t with n_t(a) ≠ n_t(b). If τ(a) = τ(b) = s, then d(t, y, s) would have to equal both answers. So τ(a) ≠ τ(b). Thus τ|F is a proper colouring of G[F].

Conversely, suppose each restriction τ|F is a proper colouring of G[F]. Define d(t, y, s) as follows. For each realized triple, choose a candidate c_0 ∈ C_t with r(c_0) = y and τ(c_0) = s, and set d(t, y, s) = n_t(c_0). Leave unrealized triples undefined. The choice does not matter: any other c_1 ∈ C_t with the same r-value and the same tag lies in the same fibre F = F_y, and if n_t(c_1) ≠ n_t(c_0) then {c_0, c_1} would be an edge of G[F] with equal τ-colours. For an arbitrary c ∈ C_t, the triple (t, r(c), τ(c)) selects a class inside which n_t is constant and contains c, so d returns n_t(c).

Edges that run between different fibres never constrain τ. Their endpoints already have different r-values, so the decoder sees different triples even when the tags coincide.

Necessity of the maximum. Suppose τ works. By the criterion, for every fibre F the restriction τ|F is a proper colouring of G[F], so |τ(C)| ≥ |τ(F)| ≥ χ(G[F]). Therefore |τ(C)| ≥ max_F χ(G[F]).

Sufficiency of the maximum. Let M = max_F χ(G[F]), with the convention M = 0 if there are no fibres. If M = 0 then C is empty and the empty tag has image size 0. If M ≥ 1, fix a palette K of M symbols. For each fibre F, χ(G[F]) ≤ M, so G[F] has a proper colouring f_F with values in K (use only χ(G[F]) of the symbols, or repeat symbols if one prefers; image size inside F may be smaller than M). Define τ on F by f_F. The same palette is used for every fibre. Then each τ|F is a proper colouring of G[F], so the criterion supplies a decoder from (t, r(c), τ(c)). And |τ(C)| ≤ |K| = M.

A fibre \(F^*\) attaining the maximum has \(\chi(G[F^*]) = M\), so every proper colouring of \(G[F^*]\) uses at least \(M\) values, all of which sit in \(\tau(C)\). Combined with the construction, the minimum of \(|\tau(C)|\) is exactly \(M\), not merely at most \(M\).

Why the same symbols may be reused across fibres: the decoder is handed r(c), which names the fibre, and only then reads the tag. Inside one fibre the tag must still be a genuine proper colouring, so a nonempty fibre always contributes at least one tag value to the image, and an edgeless nonempty fibre has χ = 1.

Comparison. Under the hypotheses of (2) the palettes are forbidden to overlap, and the cost adds. Under the hypotheses of (3) the channel r already separates the fibres, and the cost is the worst fibre. Statement (1) is the special case of (3) in which r is a constant function, so there is a single fibre C and the tag is the whole report: the minimum is χ(G[C]) = χ(G). It is also the special case of (2) with a single fibre, the sum reducing to one term.

## The five-cycle

Let C = {v_1, v_2, v_3, v_4, v_5}. For each k ∈ {1,2,3,4,5}, working modulo 5 with v_6 identified with v_1, there is one task t_k whose domain is exactly the pair C_{t_k} = {v_k, v_{k+1}}, with required answers

  n_{t_k}(v_k) = 0,    n_{t_k}(v_{k+1}) = 1.

There are no other tasks. Each task domain has two elements and the two required answers differ, so each task contributes exactly one conflict edge. Vertices that are not consecutive on the cycle never co-occur in a domain, so they are not adjacent. The conflict graph G is therefore the cycle of length 5: edges {v_1,v_2}, {v_2,v_3}, {v_3,v_4}, {v_4,v_5}, {v_5,v_1}, and no chords.

Each task alone needs two report values. Fix k and ignore every task except t_k. The conflict graph of that single task is one edge. A proper colouring must give v_k and v_{k+1} different colours, so at least two values are necessary. Two values suffice for that task alone: assign those two vertices different colours and assign the other three vertices either colour. By the lemma applied to a one-task family, a decoder for t_k exists. Explicitly, on input (t_k, s) output 0 if s is the colour of v_k and output 1 if s is the colour of v_{k+1}.

Any one report that is independent of the task and that serves every t_k at once needs three values. By (1), the minimum is χ(G). The next two paragraphs show χ(G) = 3 by an explicit colouring and a direct obstruction to two colours.

Explicit 3-colouring. Define ρ by

  ρ(v_1) = A,  ρ(v_2) = B,  ρ(v_3) = A,  ρ(v_4) = B,  ρ(v_5) = C.

The five edges meet different colours: A≠B, B≠A, A≠B, B≠C, C≠A. So ρ is a proper colouring and |ρ(C)| = 3. By the lemma it admits a correct decoder. The image has three elements, so this report meets the bound claimed above once two colours are ruled out.

Explicit decoder for this colouring. The decoder knows ρ, knows the five tasks, and on input (t_k, s) does the following. Only two colours appear on the domain of t_k; if s is the missing colour, the input does not occur, and the decoder may output either symbol.

- t_1 on {v_1, v_2}, colours A and B. If s = A, output 0. If s = B, output 1.
- t_2 on {v_2, v_3}, colours B and A. If s = B, output 0. If s = A, output 1.
- t_3 on {v_3, v_4}, colours A and B. If s = A, output 0. If s = B, output 1.
- t_4 on {v_4, v_5}, colours B and C. If s = B, output 0. If s = C, output 1.
- t_5 on {v_5, v_1}, colours C and A. If s = C, output 0. If s = A, output 1.

Correctness is the special case of the lemma: for each t_k the two endpoints have different colours, so the colour s names exactly one of them, and the displayed output is the required answer of that endpoint. Concretely, the unique vertex of C_{t_k} whose ρ-value equals s is v_k when the output above is 0, and is v_{k+1} when the output is 1.

Two values are impossible. Suppose toward a contradiction that some report ρ: C → S with |ρ(C)| ≤ 2 admits a correct decoder for all five tasks. By the lemma, ρ(v_k) ≠ ρ(v_{k+1}) for every k, indices modulo 5. In particular ρ(v_1) ≠ ρ(v_2). Write α = ρ(v_1) and β = ρ(v_2), so α ≠ β. Both lie in ρ(C), and |ρ(C)| ≤ 2, so ρ(C) = {α, β}. Every later value is one of these two, and each consecutive inequality flips it. Thus ρ(v_3) ≠ β forces ρ(v_3) = α; ρ(v_4) ≠ α forces ρ(v_4) = β; ρ(v_5) ≠ β forces ρ(v_5) = α. But {v_5, v_1} is an edge, so the lemma requires ρ(v_5) ≠ ρ(v_1), that is α ≠ α. Contradiction. An image of size at most 1 is already impossible at the first edge, and is included in the same supposition.

The same chain shows there is no proper colouring with image of size 2, hence χ(G) ≥ 3. Together with the explicit colouring, χ(G) = 3. By (1), every working task-independent report uses at least three values, and three values suffice.

The gap between 2 and 3 is exactly task-independence. Each individual edge is 2-colourable, and the per-task minimum is 2. A single function ρ has to colour every edge of the odd cycle at once, and the odd circuit forces a third colour. Nothing in the argument uses a task whose domain is larger than a pair, and nothing requires answer symbols to mean the same thing on different edges: on every edge the two answers are merely unequal, and the decoder, being told t_k, knows which endpoint is 0 and which is 1 once the colour selects the endpoint.

## What is proved, and what is not

Proved, under the assumptions listed at the top: the separation lemma; equality (1) with the minimum attained by any proper colouring of size χ(G); equality (2) with disjoint palettes, necessity from disjointness plus the induced restrictions, sufficiency from choosing fresh proper colourings of each fibre; equality (3) with a shared palette, the minimum being the maximum fibre chromatic number and not the sum; the comparison that (1) is both the one-fibre case of (2) and the constant-channel case of (3); and the C5 calculation, including the explicit colouring, the explicit decoder, the alternating-colour contradiction for two values, and the distinction between a single edge-task and the simultaneous task-independent report.

Not claimed: any interpretation of a notation Z(D(a,b)); any derivation of a foundation; any result about reports that are allowed to depend on the task; any result about decoders that are told the candidate; any count that includes unused declared symbols in the cost. The set of tasks may be infinite -- finiteness of C is what makes images finite and chromatic numbers attained -- but if one wants the conflict graph's edge set to be produced by a finite search, the task set must be finite as well. That extra finiteness is not required for the equalities.
