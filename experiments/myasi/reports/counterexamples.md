# Counterexamples to the report-value slogans

## Plan

Fix one task-family model, define the conflict graph, task-fibres, fused retention, and the tag-plus-retention channel, then test F1-F13 in order. Lexicographic size is (|C|, |T|), with |C|≥1. The empty task list is allowed when every symbol in the slogan is still defined. The last section answers whether the report minimum can separate from χ(G) inside the stated class.

## Model (used for every slogan)

A **task family** is a finite set C of candidates, a finite set T of tasks, and, for each t∈T, a partial function n_t from a subset dom(t)⊆C to an answer alphabet. Each n_t is single-valued. Domains may be proper subsets. Answer symbols on different tasks are not identified unless the slogan explicitly compares them.

Two distinct candidates are **in conflict** when some task has both in its domain and gives them different answers. The **conflict graph** G has vertex set C and those conflicts as edges. There are no loops: a single-valued n_t cannot disagree with itself.

A **report** is a map ρ: C→R. A **decoder** is told the task and the report value and must return n_t(c) whenever c∈dom(t). It is not required to return c.

**Report minimum** Rep(F) is the least |R| for which such a ρ and decoder exist.

**Task-fibre** F_t is the graph with vertex set dom(t) and an edge for every disagreement of n_t. It is complete multipartite with one part per answer, so its chromatic number equals the number of distinct answers on t. Write a(t) for that number, and χ(F_t)=a(t) (and χ=0 if the domain is empty). The **maximum fibre chromatic number** is max_t a(t), or 0 if T is empty. The **sum of fibre chromatic numbers** is Σ_t a(t), or 0 if T is empty.

A **glyph** is an answer symbol that actually occurs.

**Fused retention** is one map r: C→A shown to the decoder together with the task and used for every task. That is a report, so the fused-retention minimum is FR(F)=Rep(F).

**Tag beside r.** The decoder is shown (t, τ(c), r(c)), where the tag τ: C→Tag and the retention r: C→A are both functions of the candidate only. The **tag minimum** is the least |Tag| over all such pairs that decode. Retention is an unrestricted candidate-only channel unless a slogan is being read more narrowly; the narrow reading is recorded under F13 and is not used to score the other slogans.

**Size convention.** Among counterexamples, smaller |C| wins, then smaller |T|.

## F1. Minimum report values equals the number of candidates

FALSE. Smallest counterexample: |C|=2, |T|=0.

- C={c1,c2}, T=∅, so G has two vertices and no edges.
- Rep=1, because both candidates may carry the same report value and no task ever asks the decoder for an answer.
- |C|=2.

One line: no conflict, so one report value serves both candidates.

(|C|=1 is not a counterexample: the unique candidate needs one report value.)

## F2. Minimum report values equals the maximum, over tasks, of the number of distinct answers on that task

FALSE. Smallest counterexample: |C|=3, |T|=2. The 5-cycle is not needed; a triangle already separates χ from the per-task answer count.

- C={c,d,e}.
- t1: c↦0, d↦1, e↦1. Distinct answers: 2. Edges: c--d, c--e.
- t2: d↦0, e↦1. Distinct answers: 2. Edge: d--e.
- G=K3, so Rep=χ(G)=3. Max a(t)=2.

One line: the two tasks use only two answers each, but their edges form a triangle, which needs three report values.

(|C|≤2 cannot fail: a conflict graph on at most two vertices has χ equal to the largest per-task answer count.)

## F3. Minimum report values equals the number of tasks

FALSE. Smallest counterexample: |C|=1, |T|=0.

- C={c}, T=∅, G=K1, Rep=1, |T|=0.

One line: one candidate still carries one report value when there is nothing to decode.

If the empty task list is refused, the next counterexample is |C|=1, |T|=2: tasks t1,t2 with n_{t1}(c)=n_{t2}(c)=0. Then Rep=1≠2.

## F4. A separate edge for every pair of candidates with different answer symbols anywhere, even if no common task, is the right conflict graph

FALSE. Smallest counterexample: |C|=2, |T|=2.

- C={c1,c2}.
- t1: c1↦0, and c2∉dom(t1).
- t2: c2↦1, and c1∉dom(t2).
- Right conflict graph: no edge, because there is no common task. Rep=1, with decoder (t1, •)↦0 and (t2, •)↦1.
- The slogan's graph adds the edge {c1,c2} merely because the symbols 0 and 1 differ, and that graph has chromatic number 2.

One line: symbols on disjoint domains are not a decoding constraint once the decoder is told the task.

(|T|=1 cannot show this: a single task either puts both candidates on a real conflict or does not present two symbols.)

## F5. Retaining r never increases the number of report values above χ(G)

TRUE.

The report minimum is χ(G) before any retention. Delivering an extra candidate-only value r beside the report does not add conflicts, and the decoder may ignore r. An optimal proper colouring of G, with r held constant, still decodes and still uses χ(G) report values, so the minimum does not rise above χ(G).

(The joint image of a badly chosen pair (ρ, r) can be larger than χ(G). That is waste, not an increase of the minimum the other slogans are about. Necessity of χ(G) for a single candidate-only channel is the last section; with a free second channel the tag alphabet alone can drop, which is a decrease, and F5 does not forbid decreases.)

## F6. The fused-retention minimum equals the maximum fibre chromatic number (confusing formula 2 with formula 3)

FALSE. Smallest counterexample: the F2 triangle, |C|=3, |T|=2.

- Same family as F2: a(t1)=a(t2)=2, so the maximum fibre chromatic number is 2.
- Fused retention is one candidate-only map used for every task, so FR=χ(G)=3.
- 3≠2.

One line: fusing the two fibres into one retained symbol has to colour the whole triangle, not the larger of the two bipartite fibres.

Formula 2, read as the fused quantity FR=χ(G), is not formula 3, read as the lower bound max a(t). They meet on a single task and split as soon as a cycle uses more than one fibre.

## F7. The tag minimum equals the sum of fibre chromatic numbers (confusing formula 3 with formula 2)

FALSE. Smallest counterexample: |C|=2, |T|=1.

- C={c1,c2}, one task t with c1↦0, c2↦1.
- The only fibre has χ(F_t)=2, so the sum is 2.
- Deliver r=ρ as a proper 2-colouring beside the tag, and let the tag be the constant •. The decoder ignores the tag and reads the answer off r. Tag minimum =1.
- 1≠2.

One line: once r is delivered beside the tag, the tag alphabet does not have to pay the fibre sum; one constant tag is enough on a single edge.

(The same split is stricter on two copies of that edge on the same pair: sum of fibre chromatic numbers is 4, χ(G)=2, tag minimum is still 1. The one-task family is smaller.)

## F8. Three report values always require a third glyph, regardless of permitted constructions

FALSE. Smallest counterexample: the F2 triangle, |C|=3, |T|=2.

- Glyphs that occur: {0,1} only.
- Rep=3.

One line: two answer glyphs, arranged as two tasks, already force three report values; a third glyph is not required.

(|C|=3 is minimal for three report values, because Rep≤|C|.)

## F9. If every task is 2-colourable in isolation, the whole family is 2-colourable

FALSE. Smallest counterexample: the same triangle, |C|=3, |T|=2. Again the 5-cycle is legal but larger.

- F_{t1} is a path of length 2, hence 2-colourable. F_{t2} is a single edge, hence 2-colourable.
- The edge-union is K3, which is not 2-colourable, so Rep=3.

One line: each task is bipartite and the union is a triangle.

## F10. Proper colouring of the conflict graph is not sufficient for a decoder, because three vertices can create a non-pairwise constraint when each task only names a required answer per candidate

FALSE. The sufficiency map in the last section shows that a proper colouring always decodes. The smallest family in which three vertices are actually present, which is the case the slogan points at, is |C|=3, |T|=1.

- C={c,d,e}, one task, c↦0, d↦1, e↦2.
- G=K3. The colouring ρ(c)=0, ρ(d)=1, ρ(e)=2 is proper.
- Decoder: on colour k return k. Each colour class meets the task in one answer.

One line: agreement of answers is transitive, so once every conflicting pair is separated there is no further triple constraint left for the decoder.

## F11. The decoder must recover the candidate identity

FALSE. Smallest counterexample: |C|=2, |T|=1.

- C={c1,c2}, one task t, both answers 0.
- ρ(c1)=ρ(c2)=•. Decoder on (t, •) returns 0.
- The inputs the decoder sees are identical for c1 and c2, so the output does not determine the candidate, and the answer is still correct.

One line: the decoder has to return the answer, and equal answers may share a report value, which erases identity.

## F12. χ(G) ≥ sum of fibre chromatic numbers always

FALSE. Smallest counterexample: |C|=1, |T|=2.

- C={c}. t1: c↦0. t2: c↦0.
- Each fibre is a single vertex, χ(F_{t1})=χ(F_{t2})=1, sum=2.
- G has no edge, χ(G)=1.
- 1≥2 is false.

One line: repeated tasks reuse the same report value, so the chromatic number does not add the fibre numbers.

## F13. An odd cycle of cross-fibre edges can force the tag alphabet above the max fibre chromatic number when r is still delivered beside the tag

FALSE. An odd cycle does not force that rise when r is a free candidate-only channel delivered beside the tag. Smallest cycle the slogan can mean: the triangle, |C|=3, |T|=2.

- Same family as F2. Cross-fibre cycle: the triangle c--d--e, whose three edges are not contained in one task-fibre. Max fibre chromatic number =2.
- Put a proper 3-colouring into r and let the tag be constant. The decoder reads r and ignores the tag.
- Tag alphabet size 1, and 1 is not above 2.

One line: r can carry a proper colouring of the whole cycle, so the tag stays a single symbol, at or below the larger fibre chromatic number.

This is not a special feature of the triangle. Whenever a cross-fibre odd cycle exists, some fibre contains an edge, so the max fibre chromatic number is at least 2, while a constant tag plus a proper colouring in r always decodes. No family in this channel forces the tag alphabet strictly above the max fibre chromatic number.

### Narrow reading, not used as the score

If r were instead capped at max_t a(t) colours and required only to be constant on fibres that are singletons, the same triangle with one candidate per block would force three tags against a max fibre chromatic number of 1. That is a different channel: r would no longer be an unrestricted side message. Under the reading fixed in the model section, F13 stays false.

## Is the report minimum ever different from χ(G)?

Search in the stated class: finite C and T, each n_t a partial single-valued function, decoder told the task, report a function of the candidate only. No counterexample found. Rep(F)=χ(G) for every such family.

Necessity, one line: if ρ(c)=ρ(c') and some task has both candidates with different answers, the decoder sees one task and one report value and cannot return both answers.

Sufficiency, five lines:

1. Let ρ be a proper colouring of G with χ(G) colours.
2. On input (t, α), let S={x∈dom(t): ρ(x)=α}.
3. If S is empty, that pair is not produced by any candidate on t; the decoder is only required when some c∈dom(t) actually carries α.
4. If S is nonempty, every pair in S is nonadjacent, so all members of S have the same n_t value; output that value.
5. Therefore D(t, ρ(c))=n_t(c) for every c∈dom(t), and |image ρ|=χ(G).

Equality of answers is an equivalence relation, so the pairwise conflict graph already contains every constraint the decoder has. A multi-valued n_t could put a loop at one candidate and make a finite report impossible while the looped graph is not χ-colourable in the ordinary sense; that hypothesis is outside the class. Partial domains do not open a gap: a candidate outside dom(t) does not enter S.

## What is proved, what is only a reading, what is open

Proved, inside the model above: F1-F4, F6-F13 are false, with the finite families written above; F5 is true; Rep=χ(G) on the whole class, by the necessity line and the five-line map.

Reading, stated because the slogans do not define the words: a glyph is an occurring answer symbol; fused retention is one candidate-only symbol for every task; the tag minimum allows an unrestricted retention beside the tag. If a glyph were required to be a single report symbol and composite reports were forbidden, F8 would become the tautology that three report values need three symbols; the slogan's clause about permitted constructions is what makes that reading the wrong one, and the triangle kills the slogan as written.

Open: whether some published formula 2 and formula 3 use a retention alphabet capped by the fibre chromatic numbers, a tuple of per-fibre colours counted by sum rather than by product, or a vertex partition independent of the tasks. No such formula sheet was part of this brief. Under a cap |A|≤max a(t) with r obliged to stay monochrome across singleton blocks, the F13 existence claim becomes true on the triangle and the tag minimum is no longer identically 1; that variant is named under F13 and is not claimed for F5-F7.

=== END OF ANSWER ===
