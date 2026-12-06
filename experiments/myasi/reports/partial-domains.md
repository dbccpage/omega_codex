# Partial domains: conflict-graph edge cases and the fibre inequalities

Status key used below:

- **Proved:** finite check or short proof, no gap in the argument.
- **Interpretation:** the parent note does not spell the words "fused retention" and "tag" as formal definitions. The meanings used here are exactly the ones the case list forces. If a parent draft defines those words differently, only the interpretation paragraphs move; the graph lemmas do not.
- **Open:** none inside this interpretation. Overlapping (non-partition) fibre families are excluded from the lemmas on purpose and named at the end.

No external theorem is cited. Cycle and complete-graph chromatic numbers used below are proved in place.

---

## 0. Plan and the statements being proved

Objects: a finite vertex set \(V\), a finite task set \(T\), and for each task \(t\) a domain \(D_t \subseteq V\) and a required answer function \(a_t \colon D_t \to A_t\).

Conflict graph \(G\): undirected simple graph on \(V\), with
\[
\{u,v\}\in E(G) \iff u\neq v \text{ and } \exists\, t\ (u,v\in D_t \text{ and } a_t(u)\neq a_t(v)).
\]
An edge is existential and symmetric. Tasks do not create parallel edges, and the direction of a disagreement does not orient the edge.

A **report** is one function \(\rho\colon V\to R\), independent of the task. A **decoder** for task \(t\) is a function \(\delta_t\) from report values to answers. The pair is valid when
\[
\forall t\ \forall v\in D_t,\qquad \delta_t(\rho(v)) = a_t(v).
\]
The decoder is given the task id and the report value. It is not given the vertex id.

A **fibre partition** is a partition \(\pi\) of \(V\). Write \(G[F]\) for the induced subgraph and \(\chi_F = \chi(G[F])\).

**Fused retention:** the palettes \(\rho(F)\) for \(F\in\pi\) are pairwise disjoint, and \(\rho\) is proper on each \(G[F]\). (Disjointness is the retention constraint. It is not implied by validity alone.)

**Tag:** a function \(\tau\colon V\to S\) such that for every fibre \(F\), \(\tau|_F\) is a proper colouring of \(G[F]\). Cross edges are exempt. The minimum \(|S|\) is the tag number.

Statements proved in this file:

1. Valid reports are exactly the proper colourings of \(G\), so the minimum number of report values with no retention constraint is \(\chi(G)\).
2. Cases P1-P8, each by a fully specified finite instance (or a one-line impossibility from the edge definition).
3. P9: fused retention can require strictly more values than \(\chi(G)\). The witness is \(2K_2\).
4. P10: the max fibre chromatic number can be strictly smaller than \(\chi(G)\). The witness is \(C_5\) with singleton fibres. A second 3-vertex witness separates "sum exceeds \(\chi\)" from "max is smaller than \(\chi\)".
5. Lemma (comparison). For every graph and every partition of its vertex set,
   \[
   \max_F \chi(G[F]) \le \chi(G) \le \sum_F \chi(G[F]).
   \]
   Both inequalities can be strict, including at once. The right-hand side is exactly the fused-retention minimum. The left-hand side is exactly the tag minimum. Therefore the tag minimum can be strictly smaller than \(\chi(G)\), and the retention minimum can be strictly larger.

The inequality \(\sum \chi(G[F]) \ge \chi(G)\) is true. The claim that it is false is withdrawn. What is false is the converse direction, and the claim that retention cannot exceed \(\chi(G)\).

---

## 1. Master equivalence

**Lemma 1 (proved).** Let \(\rho\colon V\to R\). The following are equivalent.

1. There exist decoders \(\delta_t\) such that \(\delta_t(\rho(v)) = a_t(v)\) for every task \(t\) and every \(v\in D_t\).
2. \(\rho(u)\neq\rho(v)\) whenever \(\{u,v\}\) is an edge of \(G\).
3. \(\rho\) is a proper colouring of \(G\).

Consequently the minimum of \(|R|\) over valid reports, with no retention constraint, is \(\chi(G)\). Conventions: \(\chi(\emptyset)=0\); a nonempty edgeless graph has \(\chi=1\); a graph with at least one edge has \(\chi\ge 2\).

**Proof.** (1) \(\Rightarrow\) (2). If \(\{u,v\}\) is an edge, some task \(t\) has both vertices in its domain and \(a_t(u)\neq a_t(v)\). A single value \(\delta_t(\rho(\cdot))\) cannot equal both answers, so \(\rho(u)\neq\rho(v)\).

(2) \(\Rightarrow\) (1). Fix \(t\). Suppose \(u,v\in D_t\) and \(\rho(u)=\rho(v)\). By (2) there is no edge, so the defining existential fails for this pair. In particular it fails for \(t\), hence \(a_t(u)=a_t(v)\). So \(a_t\) is constant on every level set of \(\rho\) inside \(D_t\). Define \(\delta_t(r) = a_t(v)\) for any \(v\in D_t\) with \(\rho(v)=r\), and define \(\delta_t(r)\) arbitrarily if no such \(v\) exists. This is well-defined, and it recovers \(a_t\).

(2) \(\Leftrightarrow\) (3) is the definition of a proper colouring.

The minimum size of a proper colouring's palette is \(\chi(G)\). A valid report with that palette exists by (3) \(\Rightarrow\) (1). No valid report has a smaller palette, by (1) \(\Rightarrow\) (3). \(\square\)

Two remarks used in the cases, both proved by the same equivalence:

- Equal answers never *force* equal reports. They only refrain from adding an edge. Separating two vertices with the same answer on every common task is allowed and wastes palette size.
- Distinct tasks cannot contradict each other at the level of \(\rho\). Every constraint is a disequality \(\rho(u)\neq\rho(v)\). The system is always a colouring instance and is always satisfiable. Direction of disagreement is absorbed by \(\delta_t\), which may depend on \(t\); \(\rho\) may not.

**Lemma 2 (proved).** For every task \(t\), if \(k_t\) is the number of distinct values of \(a_t\), then \(G\) contains a clique of order \(k_t\) (pick one vertex from each nonempty answer class). Hence
\[
\chi(G) \ge \max_t k_t.
\]
Equality need not hold. Witness in P6's contrast: five edge-tasks form \(C_5\), each \(k_t=2\), and \(\chi=3\).

**Proof of the clique.** Vertices chosen from distinct answer classes of the same task differ pairwise in \(a_t\) and all lie in \(D_t\), so every pair is an edge. \(\square\)

---

## 2. The ten cases

### P1. Disjoint domains. \(G=2K_2\), \(\chi=2\), not 4

**Instance.** \(V=\{1,2,3,4\}\).

| task | domain | answers |
| --- | --- | --- |
| \(A\) | \(\{1,2\}\) | \(a(1)=0,\ a(2)=1\) |
| \(B\) | \(\{3,4\}\) | \(b(3)=1,\ b(4)=0\) |

**Edges.** The pair \(\{1,2\}\) co-occurs only in \(A\), and the answers differ, so \(1--2\) is an edge. The pair \(\{3,4\}\) co-occurs only in \(B\), and the answers differ, so \(3--4\) is an edge. No task contains \(\{1,3\}\), \(\{1,4\}\), \(\{2,3\}\), or \(\{2,4\}\), so those four pairs are non-edges. Thus \(G=2K_2\).

**Chromatic number.** The colouring
\[
\rho(1)=\rho(3)=\alpha,\qquad \rho(2)=\rho(4)=\beta,\qquad \alpha\neq\beta
\]
is proper: each edge gets both symbols. \(G\) has an edge, so \(\chi\ge 2\). Hence \(\chi(G)=2\).

**Decoders.**

| report seen by the decoder | \(\delta_A\) | \(\delta_B\) |
| --- | --- | --- |
| \(\alpha\) | \(0\) | \(1\) |
| \(\beta\) | \(1\) | \(0\) |

Check: vertex 1 carries \(\alpha\) and \(\delta_A(\alpha)=0=a(1)\); vertex 2 carries \(\beta\) and \(\delta_A(\beta)=1=a(2)\); vertex 3 carries \(\alpha\) and \(\delta_B(\alpha)=1=b(3)\); vertex 4 carries \(\beta\) and \(\delta_B(\beta)=0=b(4)\).

**Why not 4.** Giving each endpoint a private symbol is a proper colouring with 4 colours, hence valid, but Lemma 1 says the minimum is \(\chi=2\). The task id is what makes reuse legal: \(\delta_A\) and \(\delta_B\) read the same symbol \(\alpha\) as different answers. The same-direction variant \(b(3)=0,\ b(4)=1\) is the same graph and the same \(\rho\), with \(\delta_B\) identical to \(\delta_A\). Still two values, not four.

### P2. Overlapping domains, shared vertex, no triangle

**Instance.** \(V=\{1,2,3\}\).

| task | domain | answers |
| --- | --- | --- |
| \(A\) | \(\{1,2\}\) | \(a(1)=0,\ a(2)=1\) |
| \(B\) | \(\{2,3\}\) | \(b(2)=1,\ b(3)=0\) |

**There is no edge \(1--3\).** An edge requires a task whose domain contains both vertices. \(D_A=\{1,2\}\) does not contain 3. \(D_B=\{2,3\}\) does not contain 1. No other task exists. The situation "edge \(1--3\)" cannot occur for this task list. It is not an extra assumption; it is the definition.

**Edges that do exist.** \(1--2\) from \(A\), and \(2--3\) from \(B\). So \(G\) is the path \(1--2--3\).

**Chromatic number and a report that equates the non-edge.**
\[
\rho(1)=0,\quad \rho(2)=1,\quad \rho(3)=0.
\]
Both edges are bichromatic, so this is proper. \(G\) has an edge, so \(\chi=2\).

**Decoders.**

| report | \(\delta_A\) | \(\delta_B\) |
| --- | --- | --- |
| \(0\) | \(0\) | \(0\) |
| \(1\) | \(1\) | \(1\) |

Vertex 1: report 0, task \(A\), answer 0. Vertex 2: report 1, answer 1 under both tasks, matching \(a(2)\) and \(b(2)\). Vertex 3: report 0, task \(B\), answer 0.

**Requiring \(\rho(1)\neq\rho(3)\) is unnecessary.** The report above is valid and has \(\rho(1)=\rho(3)\). Imposing the extra disequality on top of properness forces all three values distinct, because \(\rho(1)\neq\rho(2)\), \(\rho(2)\neq\rho(3)\), and \(\rho(1)\neq\rho(3)\). That inflates the palette from 2 to 3. In every minimum (2-colour) proper colouring the two ends are equal anyway: the unique partitions of a 2-edge path into two independent sets, up to swapping colours, put \(\{1,3\}\) together and \(\{2\}\) alone.

### P3. Same pair, two tasks, same direction. Still one edge

**Instance.** \(V=\{1,2\}\).

| task | domain | answers |
| --- | --- | --- |
| \(A\) | \(\{1,2\}\) | \(0,1\) |
| \(B\) | \(\{1,2\}\) | \(0,1\) |

Both tasks witness the same unordered pair, and \(G\) is simple, so the edge set is \(\{\{1,2\}\}\), not a multiedge. \(\chi(K_2)=2\).

**Report.** \(\rho(1)=0,\ \rho(2)=1\).

**Decoders.** Both \(\delta_A\) and \(\delta_B\) send \(0\mapsto 0\) and \(1\mapsto 1\).

A second witness of an edge that is already present does not raise \(\chi\) and does not enlarge the minimum report set. Lemma 1 depends on the support of \(E(G)\), not on how many tasks witness a given pair.

### P4. Same pair, opposite directions. Still one undirected edge, and one 2-colouring serves both tasks

**Instance.** \(V=\{1,2\}\).

| task | domain | answers |
| --- | --- | --- |
| \(A\) | \(\{1,2\}\) | \(a(1)=0,\ a(2)=1\) |
| \(B\) | \(\{1,2\}\) | \(b(1)=1,\ b(2)=0\) |

**One edge.** Each task separately satisfies the existential, so \(\{1,2\}\) is an edge. There is still only one unordered pair. Opposite directions do not cancel: the definition is "exists a task whose answers differ", not "the tasks agree on a direction". They also do not produce two edges.

**A 2-colouring works for both.** Let \(\rho(1)=X\), \(\rho(2)=Y\), with \(X\neq Y\).

| report | \(\delta_A\) | \(\delta_B\) |
| --- | --- | --- |
| \(X\) | \(0\) | \(1\) |
| \(Y\) | \(1\) | \(0\) |

Each task only needs the two endpoints separated. The decoder is allowed to depend on the task, so it may flip the meaning of \(\{X,Y\}\). The report itself does not flip: the same \(\rho\) is used for both tasks.

**Separation is necessary as well as sufficient.** If \(\rho(1)=\rho(2)\), then \(\delta_A\) would have to send that one value to both \(0\) and \(1\). So every valid report uses exactly two values on this pair, and \(\chi=2\).

Nothing here asks for four report values. The two answer-bits are not four constraints on \(\rho\); they are two functions of the pair \((\text{task},\rho)\).

### P5. One task, answers \(0,0,1\). The graph is a star, \(\chi=2\), not 3

**Instance.** One task \(t\) on \(D=\{1,2,3\}\) with \(a(1)=0,\ a(2)=0,\ a(3)=1\).

**Edges.** Pairs whose answers differ: \(\{1,3\}\) and \(\{2,3\}\). The pair \(\{1,2\}\) is inside the domain, but \(a(1)=a(2)\), so the existential's second half fails. There is no edge \(1--2\). Hence \(G=K_{1,2}\), a star (equivalently the path \(1--3--2\)).

**Not a triangle, so not \(\chi=3\).** An explicit proper colouring:
\[
\rho(1)=\rho(2)=R_0,\qquad \rho(3)=R_1,\qquad R_0\neq R_1.
\]
The two edges are bichromatic. \(G\) has an edge, so \(\chi=2\).

**Decoder table** (one task):

| report | \(\delta_t\) |
| --- | --- |
| \(R_0\) | \(0\) |
| \(R_1\) | \(1\) |

This is well-defined because the two vertices that share \(R_0\) share the answer \(0\). Lemma 1 forbids sharing a report across an edge, and there is no edge between the two zeros.

**Sharing is optional only if extra colours are allowed.** In every 2-colouring, vertices 1 and 2 receive the unique colour that 3 does not receive, so they share it. A 3-colouring may give them different colours and is still valid, but it is not minimum. Requiring three report values is unnecessary. Requiring the two zeros to differ is an extra constraint, not a conflict.

### P6. One task, three distinct answers. \(K_3\), and \(k_t=\chi\)

**Instance.** One task on \(\{1,2,3\}\) with \(a(1)=0,\ a(2)=1,\ a(3)=2\).

Every pair lies in the domain and differs in answer, so \(G=K_3\). A proper colouring needs three distinct colours (each pair is an edge), and three colours suffice:
\[
\rho(1)=0,\ \rho(2)=1,\ \rho(3)=2.
\]
Thus \(\chi=3\). The decoder may be the identity on \(\{0,1,2\}\): the report value is already the required answer. Any bijection from a 3-set of report symbols onto \(\{0,1,2\}\) works the same way.

Here the single task's number of distinct answers equals \(\chi(G)\). That matches the clique lower bound of Lemma 2, and the one task supplies every edge, so nothing is left to push \(\chi\) higher.

**Contrast (proved): the union of tasks can exceed every task.** Five tasks, one per edge of a 5-cycle. Label vertices \(0,1,2,3,4\). Task \(t_i\) has domain \(\{i,\ i+1 \bmod 5\}\) and answers \(0\) and \(1\) respectively. Each task has \(k_{t_i}=2\). The conflict graph is exactly \(C_5\), because every cycle edge is witnessed and no chord is witnessed.

\(C_5\) is not 2-colourable: alternating two colours around an odd cycle assigns both colours to the closing edge. It is 3-colourable by \(\rho(0)=A,\ \rho(1)=B,\ \rho(2)=A,\ \rho(3)=B,\ \rho(4)=C\). The five edges are \(A--B,\ B--A,\ A--B,\ B--C,\ C--A\), all bichromatic. Hence \(\chi(C_5)=3\).

So \(\chi(G)=3 > 2 = \max_t k_t\). Lemma 2's inequality is sharp on P6 and strict on this \(C_5\). P5 is the other direction of bookkeeping inside one task: three vertices, but only two answers, and \(\chi=2=k_t\), not 3. Vertex count is not a lower bound. Distinct-answer count is.

### P7. A vertex in no task

**Instance.** Vertices \(\{1,2,4\}\). One task, domain \(\{1,2\}\), answers \(0,1\). Vertex 4 lies in no domain.

**No incident edge.** An edge at 4 would require a task containing 4 and some other vertex. There is none. So \(G\) is a single edge plus an isolated vertex. \(\chi=2\): colour the edge with \(\{0,1\}\) and assign 4 either of those two symbols. A fresh third symbol is valid and not minimum.

**It does not increase \(\chi\) above the rest.** Delete 4. The remaining graph is \(K_2\), already \(\chi=2\). Adding an isolated vertex to a nonempty graph does not change \(\chi\): a proper colouring of the rest extends by reusing any used colour, and a proper colouring of the whole graph restricts. (The one empty-graph exception is recorded in the fibre lemma: the first vertex of an empty graph raises \(\chi\) from 0 to 1. That is not "above the rest"; the rest had no vertices.)

**Fibre remark (proved).** Let \(v\) be isolated in \(G\), and let \(F\) be a fibre containing \(v\).

- If \(F\) contains some vertex besides \(v\), then \(G[F]\) is \(G[F\setminus\{v\}]\) plus an isolated vertex, so \(\chi(G[F])=\chi(G[F\setminus\{v\}])\). An isolated vertex inside an already nonempty fibre does not raise that fibre's \(\chi\). It contributes only through induced edges, and it has none.
- Concrete numbers. Fibre \(F=\{1,2,4\}\) on the instance above: \(G[F]\) is \(K_2\) plus an isolated vertex, \(\chi_F=2\), the same as \(\chi(G[\{1,2\}])\).
- If instead the fibres are \(\{1,2\}\) and \(\{4\}\), then the fibre chromatic numbers are \(2\) and \(1\), the sum is \(3\), and \(\chi(G)=2\). The isolated vertex, placed as its own fibre, still does not raise \(\chi(G)\). It does raise the retention sum, by the disjoint-palette rule in Lemma 4. That is retention accounting, not a new conflict.

Sharing an old report symbol with a conflicting component is the colouring extension in the first bullet: legal precisely because no induced edge forbids it.

### P8. Empty task domain

**Instance.** Vertices \(\{1,2\}\), task \(A\) on \(\{1,2\}\) with answers \(0,1\), and task \(E\) with \(D_E=\emptyset\).

**No edges from \(E\).** For \(E\) to witness an edge it would have to contain two distinct vertices. The empty set does not. Task \(A\) still contributes the single edge \(1--2\), and \(\chi=2\) as in P3. Delete \(A\) as well, leaving only \(E\): then \(G\) has no edges. On a nonempty vertex set, \(\chi=1\); the empty task did not put it there, and it does not raise it.

The decoder obligation for \(E\) is \(\forall v\in\emptyset,\ \delta_E(\rho(v))=a_E(v)\), which is vacuously true for every \(\delta_E\) and every \(\rho\).

An empty domain cannot be the reason an edge exists. That situation does not occur.

### P9. Sum of fibre chromatic numbers can strictly exceed \(\chi(G)\)

This is the retention gap.

**Instance.** The graph of P1: vertices \(\{1,2,3,4\}\), edges \(1--2\) and \(3--4\) only, from the two tasks of P1 (either answer orientation). Take the fibre partition
\[
F=\{1,2\},\qquad H=\{3,4\}.
\]
Each induced subgraph is \(K_2\), so \(\chi_F=\chi_H=2\). The sum is \(4\).

\(G=2K_2\) is 2-colourable by \(\rho(1)=\rho(3)=0\), \(\rho(2)=\rho(4)=1\), and it has an edge, so \(\chi(G)=2\).

**Numbers.** \(\sum \chi = 4 > 2 = \chi(G)\). The max fibre \(\chi\) equals \(\chi(G)\) on this example; P10 supplies the examples where the max is the quantity that drops.

**Why retention is responsible.** With no retention, Lemma 1 says the minimum number of report values is \(2\). The colouring just displayed reuses both symbols across the two fibres. Fused retention forbids that reuse. Inside \(F\) the two vertices are adjacent, so they need two distinct values; inside \(H\) they need two distinct values; the two palettes are disjoint; therefore at least \(2+2=4\) values are required. The construction that assigns \(\{c_{F,1},c_{F,2}\}\) to \(F\) and \(\{c_{H,1},c_{H,2}\}\) to \(H\) meets the bound. Under fused retention the minimum is exactly 4, which is strictly above \(\chi(G)\).

**Counterexample, stated as such.** If a draft claims that retention cannot increase the number of report values above \(\chi(G)\), this instance refutes it: the same task list and the same conflict graph have unrestricted minimum \(2\) and retention minimum \(4\).

### P10. Max fibre \(\chi\) can be strictly smaller than \(\chi(G)\); cross edges do not raise fibre \(\chi\)

Two instances. Both have at most 5 vertices. They answer different comparisons.

#### P10a. Three vertices: \(\chi\) equals the max and is strictly below the sum

**Instance.** Vertices \(\{1,2,3\}\). Tasks as in P2, so edges \(1--2\) and \(2--3\) only. Fibres
\[
F=\{1,2\},\qquad H=\{3\}.
\]
\(G[F]=K_2\), so \(\chi_F=2\). \(G[H]\) is a single vertex, so \(\chi_H=1\). Max is \(2\). Sum is \(3\).

\(G\) is a 2-edge path. The colouring \(\rho(1)=\rho(3)=0\), \(\rho(2)=1\) is proper, and there is an edge, so \(\chi(G)=2\).

**Exact comparison.** \(\max = 2 = \chi(G) < 3 = \sum\). The cross edge \(2--3\) (ends in different fibres) is invisible to both induced subgraphs. It does not increase either fibre chromatic number. It also does not increase \(\chi(G)\) above \(\chi_F\), because the singleton can reuse vertex 1's colour.

(The prompt's phrase "a path of 3 edges" is the wrong graph for these numbers. A path of three edges has four vertices and the same chromatic number 2; the instance that matches the stated fibres \(\{1,2\}\) and \(\{3\}\) is the path on three vertices, used here.)

#### P10b. \(C_5\) in singleton fibres: max is 1, \(\chi\) is 3, sum is 5

**Instance.** The five edge-tasks of the P6 contrast. \(G=C_5\), \(\chi(G)=3\), proved there by the odd-cycle obstruction and the explicit colouring \(A,B,A,B,C\).

Fibre partition: five singletons. A singleton induced subgraph has no edge, so each \(\chi_F=1\). Every conflict edge has its ends in different fibres, so every edge is a cross edge. Cross edges do not appear in any \(G[F]\).

**Exact comparison.**
\[
\max_F \chi(G[F]) = 1 < 3 = \chi(G) < 5 = \sum_F \chi(G[F]).
\]
Both inequalities of the comparison lemma are strict on one instance.

**Tags.** A tag alphabet of size 1 (every vertex gets the same tag) properly colours every fibre, because no fibre has an edge. Size 0 is impossible on a nonempty fibre. So the minimum tag alphabet has size \(1\), equal to the max fibre \(\chi\), and strictly smaller than \(\chi(G)\).

The report \(r\), not the tag, separates adjacent vertices. "\(r\) injective on edges" is read here as: \(r(u)\neq r(v)\) whenever \(\{u,v\}\) is an edge, i.e. \(r\) is a proper colouring. That needs 3 values on \(C_5\), not 5. A globally injective \(r\) also separates edges, and uses 5 values, but injectivity on vertices is stronger than Lemma 1 requires. Either reading leaves the tag minimum at 1: fibres have no internal edge for a tag to cut. The tag scheme is not claiming that one shared tag colour is a proper colouring of \(G\). It is not. The product alphabet \(R\times S\), with \(|R|=\chi(G)=3\) and \(|S|=1\), has size 3 and separates every edge because the \(R\) coordinate already does. That product is a proper colouring of \(G\); it is not a reason to replace \(\chi(G)\) by \(\chi(G)\cdot\max\chi_F\) in the unrestricted minimum, nor by the tag number.

---

## 3. Comparison lemmas

**Lemma 3 (proved).** Let \(H\) be any induced subgraph of \(G\). Then \(\chi(H)\le\chi(G)\). In particular, for every block \(F\) of a partition, \(\chi(G[F])\le\chi(G)\), and therefore
\[
\max_F \chi(G[F]) \le \chi(G).
\]

**Proof.** A proper colouring of \(G\) restricts to a proper colouring of \(H\): an edge of \(H\) is an edge of \(G\), so its ends already receive different colours. The restricted palette has size at most \(\chi(G)\). \(\square\)

This is why a cross edge, which is absent from every \(G[F]\), can make \(\chi(G)\) larger than every fibre chromatic number without touching the left-hand numbers. P10b is the witness: left side 1, right side of this lemma's conclusion 3.

**Lemma 4 (proved).** Let \(\pi\) be a partition of \(V\). Then
\[
\chi(G) \le \sum_{F\in\pi} \chi(G[F]).
\]
The same integer is the exact minimum number of report values under fused retention.

**Proof of the inequality.** For each fibre \(F\) choose a proper colouring \(c_F\) of \(G[F]\) with palette \(P_F\) of size \(\chi(G[F])\), and choose the sets \(P_F\) pairwise disjoint. Define \(c(v)=c_F(v)\) for the unique \(F\) containing \(v\).

- If an edge lies inside \(F\), its ends get different colours from \(c_F\).
- If an edge has ends in \(F\neq H\), the colours lie in disjoint sets, so they differ.

Thus \(c\) is a proper colouring of \(G\). Its palette has size \(\sum |P_F| = \sum \chi(G[F])\). Hence \(\chi(G)\) is at most that sum.

**Proof of the retention claim.** The function \(c\) just built has disjoint fibre palettes and is proper on each fibre, so it is a legal retained report of that size. Conversely, any retained report has pairwise disjoint palettes \(P_F=\rho(F)\), and \(\rho|_F\) proper forces \(|P_F|\ge\chi(G[F])\). Disjointness turns the sum of the sizes into the size of the union. Therefore every retained report uses at least \(\sum\chi(G[F])\) values, and the construction shows this is tight. \(\square\)

**Corollary (proved).** \(\chi(G) > \sum_F \chi(G[F])\) is impossible for a partition. The disjoint-palette colouring is the obstruction.

Special cases, both included in the proof rather than extra hypotheses:

- If every fibre is a singleton, the sum equals \(|V|\) and \(\chi(G)\le |V|\).
- If every fibre is an independent set, then each \(\chi_F=1\) and the sum equals the number of fibres. Colouring each fibre with one private colour is a proper colouring, because an edge would have to be internal (forbidden by independence) or cross (separated by private colours). Hence \(\chi(G)\) is at most the number of fibres.

**Lemma 5 (proved).** The tag minimum equals \(\max_F \chi(G[F])\). It can be strictly smaller than \(\chi(G)\).

**Proof.** Let \(M=\max_F \chi(G[F])\). Each fibre requires at least \(\chi(G[F])\) tag values in any shared alphabet, so at least \(M\) values are necessary. For sufficiency, colour \(G[F]\) properly with a subset of \(\{1,\ldots,\chi(G[F])\}\subseteq\{1,\ldots,M\}\), using the same numeral set for every fibre. Internal edges are separated. Cross edges are not this alphabet's job. P10b has \(M=1<3=\chi(C_5)\). \(\square\)

**Lemma 6 (proved).** For a partition of \(V\),
\[
\max_F \chi(G[F]) \le \chi(G) \le \sum_F \chi(G[F]).
\]
Each of the three relations \(=\), left-strict, and right-strict is realized, and both strictnesses can hold together.

| instance | partition | max | \(\chi(G)\) | sum |
| --- | --- | --- | --- | --- |
| \(2K_2\) (P9) | two edges | \(2\) | \(2\) | \(4\) |
| path on 3 vertices (P10a) | an edge and a singleton | \(2\) | \(2\) | \(3\) |
| \(C_5\) (P10b) | five singletons | \(1\) | \(3\) | \(5\) |
| \(C_5\), colour classes of \(A,B,A,B,C\) | \(\{0,2\},\ \{1,3\},\ \{4\}\) | \(1\) | \(3\) | \(3\) |
| \(K_3\) (P6) | one fibre, the whole vertex set | \(3\) | \(3\) | \(3\) |
| \(K_2\) | two singletons | \(1\) | \(2\) | \(2\) |

The fourth row is a check, not a new construction: those three sets are independent sets in the colouring from P6's contrast, each induced \(\chi\) is 1, the sum is 3, and \(\chi(C_5)=3\). So equality on the right can hold while the left inequality is strict. The fifth row is equality on both sides. The sixth row is equality on the right with a cross edge and no internal edge.

**Lemma 7 (proved).** Colour reuse across fibres is essential for optimality if and only if the right-hand inequality is strict:
\[
\chi(G) < \sum_F \chi(G[F])
\]
if and only if every proper colouring that uses only \(\chi(G)\) colours places the same colour on two vertices from different fibres.

**Proof.** Suppose some proper colouring with \(\chi(G)\) colours has pairwise disjoint fibre palettes \(P_F\). Properness on \(F\) gives \(|P_F|\ge\chi_F\). Disjointness gives \(\chi(G)=\sum|P_F|\ge\sum\chi_F\). Lemma 4 is the other direction, so \(\chi(G)=\sum\chi_F\), and this colouring does not reuse a colour across fibres.

Conversely, suppose \(\chi(G)<\sum\chi_F\). In any proper colouring, \(|P_F|\ge\chi_F\). If the palettes were pairwise disjoint the total would be at least the sum, hence strictly larger than \(\chi(G)\). Every \(\chi(G)\)-colouring therefore fails disjointness: some colour meets two fibres.

The forward construction of Lemma 4 always provides a proper colouring with no cross-fibre reuse. It uses \(\sum\chi_F\) colours. It is a *minimum* colouring if and only if equality holds. Existence of some proper colouring with no reuse is therefore not a characterization of equality: that colouring exists for every partition. The corrected equivalence is about minimum colourings. \(\square\)

**A wrong biconditional, with a counterexample (proved).** "\(\chi=\sum\) if and only if no proper colouring reuses a colour across fibres" is false in both directions' careless forms.

- Reuse-free proper colourings exist even when equality fails. P9's private 4-colouring of \(2K_2\) reuses nothing and is proper; \(\chi=2<4\).
- Equality can hold while some proper colouring, even some minimum colouring, still reuses a colour. Instance: vertices \(\{1,2,3\}\), only edge \(1--2\), fibres \(F=\{1,3\}\) and \(H=\{2\}\). Then \(G[F]\) is edgeless, \(\chi_F=\chi_H=1\), sum \(=2\), and \(\chi(G)=2\). Equality. The colouring \(\rho(1)=0,\ \rho(2)=1,\ \rho(3)=0\) is a minimum colouring with disjoint palettes. The colouring \(\rho(1)=0,\ \rho(2)=1,\ \rho(3)=1\) is also proper, because 3 is not adjacent to 2, uses 2 colours, and places colour 1 on both fibres.

What equality does say: a minimum reuse-free colouring exists (Lemma 4's construction becomes optimal). What it does not say: that every proper colouring is reuse-free, or that reuse is forbidden.

---

## 4. Corrected comparison

Unrestricted reports, no retention. The minimum number of report values is \(\chi(G)\). Lemma 1. It is not the number of tasks, not the number of vertices, not the sum of the per-task answer counts, and not  the number of disagreeing pairs counted with multiplicity. P1 shows two disjoint disagreements cost 2, not 4. P3 and P4 show two tasks on one pair cost 2, not 4, and opposite directions do not change the count. P5 shows three vertices and a repeated answer cost 2, not 3. P6 shows three distinct answers on one task cost 3, and that this coincidence of \(k_t\) with \(\chi\) is special: the \(C_5\) of edge-tasks has every \(k_t=2\) and \(\chi=3\).

Fused retention, palettes forced disjoint across a partition into fibres. The minimum number of report values is exactly \(\sum_F \chi(G[F])\). Lemma 4. This is always at least \(\chi(G)\). Equality holds if and only if some minimum proper colouring has pairwise disjoint fibre palettes (Lemma 7); the disjoint-palette construction is then optimal. Equality fails when every minimum colouring must reuse a colour across fibres. The failure is realized by \(2K_2\) with the two edges as fibres: unrestricted minimum \(2\), retention minimum \(4\). A claim that retention cannot raise the number of report values above \(\chi(G)\) is false, and P9 is the counterexample.

Tags, one shared alphabet, obliged only to colour each induced fibre. The minimum alphabet size is exactly \(\max_F \chi(G[F])\). Lemma 5. This is always at most \(\chi(G)\), by restriction (Lemma 3). It can be strictly smaller: singleton fibres on \(C_5\) have tag minimum \(1\) and \(\chi(G)=3\). Cross edges are separated by the report, which is a proper colouring of \(G\), not by the tag. A constant tag does not colour \(C_5\).

The product of a \(\chi(G)\)-colouring with a tag alphabet of size \(\max\chi_F\) separates every conflict edge, because the first factor already does. Its cardinality \(\chi(G)\cdot\max\chi_F\) is an upper bound on a particular redundant encoding, not the unrestricted minimum (that is \(\chi(G)\)) and not the retention minimum (that is the sum). On P9 the product \(2\cdot 2=4\) happens to equal the sum. On P10b the product \(3\cdot 1=3\) happens to equal \(\chi\). Neither coincidence is the definition.

Side by side, for a fibre partition:

| scheme | minimum number of values | relation to \(\chi(G)\) | witness that the relation can be strict |
| --- | --- | --- | --- |
| unrestricted report | \(\chi(G)\) | equal | -- |
| fused retention | \(\sum \chi(G[F])\) | \(\ge \chi(G)\) | \(2K_2\), two edge fibres: \(4>2\) |
| shared tag | \(\max \chi(G[F])\) | \(\le \chi(G)\) | \(C_5\), singleton fibres: \(1<3\) |

Both inequalities at once: \(C_5\) with singleton fibres, \(1<3<5\).

---

## 5. What is proved, what is interpretation, what is open

### Proved

- Lemma 1: valid task-indexed decoders exist for \(\rho\) if and only if \(\rho\) properly colours \(G\); unrestricted minimum \(=\chi(G)\).
- Lemma 2: \(\chi(G)\ge\max_t k_t\), strict for the five edge-tasks of \(C_5\), tight for one ternary task.
- P1-P8 by the instances in section 2, including the impossibilities: no edge \(1--3\) in P2, no second edge from a repeated task in P3-P4, no edge between the two equal answers in P5, no edge out of a vertex that is in no domain in P7, no edge out of an empty domain in P8.
- P9: retention minimum \(4 > 2=\chi(2K_2)\).
- P10: on the 3-vertex path, \(\max=2=\chi<3=\mathrm{sum}\); on \(C_5\) with singletons, \(\max=1<3=\chi<5=\mathrm{sum}\); tag minimum equals the max and is \(1\) on that \(C_5\).
- Lemmas 3-7: the two inequalities, the identification of the two minima, the corrected equality criterion, and the counterexample to the biconditional that treats every reuse-free colouring as minimum or every colouring under equality as reuse-free.
- \(\chi(C_5)=3\) and the tiny colourings of \(2K_2\), \(K_3\), \(K_{1,2}\), and \(K_2\), written out in the cases.

### Interpretation, fixed so the lemmas have a referent

- Fused retention means a report whose fibre palettes are pairwise disjoint and which is proper on each induced fibre. Under that meaning the minimum is the sum, not \(\chi(G)\).
- A tag is a colouring of the disjoint union of the induced fibres, cross edges exempt. Under that meaning the minimum alphabet is the max, and it is not by itself a proper colouring of \(G\) when a cross edge exists.
- "\(r\) injective on edges" means \(r(u)\neq r(v)\) for each conflict edge. It does not mean \(r\) is injective on vertices. Global injectivity also separates edges and can use more values than \(\chi(G)\) (5 rather than 3 on \(C_5\)).

### Open, and only these

- If a parent draft's retention allows overlapping fibres, or fibres that do not cover \(V\), Lemma 4's construction does not apply as written. A vertex in two fibres cannot be given two private colours by one function \(\rho\). Overlapping families are not given a minimum here.
- If a parent draft's tag is required to separate cross edges as well as internal edges, then the tag is just another report and its minimum is \(\chi(G)\), not the max. That reading contradicts P10's own tag sentence (constant tag, \(r\) separates edges), so it is not the reading used above.
- Empty partition of an empty vertex set: both sides of Lemma 6 are 0. Not otherwise checked against a parent encoding of the empty report.

No case in P1-P10 is left unresolved. No inequality direction from section 4 is left conditional on a further example.
=== END OF ANSWER ===
