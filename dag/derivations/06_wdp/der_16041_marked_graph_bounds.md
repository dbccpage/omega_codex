# DER-16041: Marked-ball readings, the path radicands, and the score at six

- **Statement** Barbour and Smolin v1, section 4, specifies the connections between vertices in the marked ball. The source note pairs all five definitions with text or equation (5), and identifies the graph extension of the ring terminology. On the triangle-tail example Lean computes both induced and traversed-edge readings, giving first distinctions at one and two. Every reachable vertex is within n−1 steps. Any common covering radius bounds K. The certified markedDecision enumerates b^(a−1) assignments on balls of sizes a,b, fixes the mark and reconstructs an inverse by scanning the source ball. Component isomorphisms at radius n−1 extend to automorphisms by acting inside a component or interchanging two components and fixing the rest. Rigidity and being told apart are equivalent on every finite simple graph. For the deterministic DER-39 action increasing the radius and reading cumulative ball size, discreteness of behavioral equivalence on the initial vertex states implies every distinct pair is told apart. The exact reciprocal-radius score lies between n/(n−1) and n. A connected maximizer exists for every n≥6 and the maximum at six is six. The static finite action is the score. The other variety is represented by powers of the adjacency table and a list of exact square-root radicands, evaluated on the three-vertex path. The Rust census reads the triangle-tail induced and traversed-edge charts at radii zero, one, and two, the three-vertex path's six squared row distances at power one and the middle return of two walks, and the six-vertex score (6, 1); that census does not list every finite simple graph and does not show that rigidity is equivalent to being told apart on every such graph.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** OWE-111, OWE-112, OWE-113, OWE-114, and OWE-115 are the historical obligations discharged on their stated terms by the Lean module. DER-332 supplies the finite simple adjacency table. This note records the finite census below. It does not replace `within_bound`, `variety_envelope`, `asymmetric_iff_told_apart`, `component_iso_extends`, `maximum_every_large_order`, or `graph_every_large_order`.
- **Counterexamples / Excluded Scope** countermodel: a radius above 2, and any graph other than the triangle with a two-edge tail. obstructs: reading the first distinctions at one and two as every finite simple graph. countermodel: an ordered pair on a graph other than the three-vertex path, and an adjacency power other than the radicands at power one together with the single entry `view path3 2 1 1`. obstructs: reading `[3, 0, 3, 3, 0, 3]` and the walk count 2 as every graph and every power. countermodel: a six-vertex graph other than `six`. obstructs: reading the score `(6, 1)` as a scan of every connected graph, and reading the census as `asymmetric_iff_told_apart` on every finite simple graph. countermodel: a vertex set whose order is not 3, 5, or 6. obstructs: `within_bound` as a host-wide reachability theorem.
- **Lean / Rust / Receipt Pointers** [Lean](../../../fm/lean/Math/WitnessedDifference/MarkedGraphBounds.lean) · [Rust census](../../../code/rust/math/information_theory/succession/marked_graph_bounds.rs) · [test target](../../../code/rust/tests/spine/succession.rs) · [receipt](evidence/lean_receipts/marked_graph_bounds_verification.json)

## Census

The triangle tail is the graph on vertices \(\{0,1,2,3,4\}\) with edges

\[
(0,1),\ (0,2),\ (1,2),\ (2,3),\ (3,4).
\]

The census compares the marked balls of vertex 0 and vertex 3 at radii \(0,1,2\). A source ball of size \(a\) and a target ball of size \(b\) is scanned by \(b^{a-1}\) maps that fix the mark and send the other source vertices into the target ball. The inverse is the first preimage in source order. The three rows are

\[
\begin{align*}
\mathrm{markedDecision} &: [\top,\bot,\bot], \\
\mathrm{edgePolicy}(\bot) &: [\top,\bot,\bot], \\
\mathrm{edgePolicy}(\top) &: [\top,\top,\bot].
\end{align*}
\]

The induced charts first disagree at radius one. The traversed-edge charts first disagree at radius two. The ball sizes are \((a,b) = (1,1)\), \((3,3)\), and \((4,5)\), so the nine charts scan \(3(1 + 9 + 125) = 405\) maps. Vertex 4 is not within two steps of 0, and it is within three steps, hence within \(5-1\). On this five-vertex graph, every pair reached by step 7 is already within step 4. A radius above 2 is not a row. No other graph is read. This does not replace `within_bound`.

The three-vertex path has edges \((0,1)\) and \((1,2)\). At power one the adjacency rows are

\[
(0,1,0),\quad (1,0,1),\quad (0,1,0).
\]

The squared Euclidean gaps of the six ordered pairs, in source order, are the exact integers

\[
[3,0,3,3,0,3].
\]

Four radicands are 3 and two are 0. The census does not evaluate \(\sqrt{3}\). The middle vertex returns to itself by two walks of length two, so the adjacency power at \((1,1)\) is 2. The cost is one squared gap per ordered pair, plus that entry. The ends are not within one step, and they are within \(3-1\). A power above 2 is not read.

The six-vertex witness has edges

\[
(0,1),\ (0,3),\ (0,4),\ (0,5),\ (1,2),\ (1,3),\ (1,5),\ (2,3),\ (2,4).
\]

Each absolute indifference in the witness is 1. The unreduced sum of six copies of \(1/1\) is the score

\[
\frac{6}{1}.
\]

The cost is one reciprocal addition per vertex. The envelope inequalities on this one score are \(6 \cdot 1 \le 5 \cdot 6\) and \(6 \le 6 \cdot 1\), that is \(6/5 \le 6/1 \le 6\). The radius-one induced degree histograms are

\[
\begin{align*}
0 &: [0,1,2,1,1,0,0], \\
1 &: [0,0,2,2,1,0,0], \\
2 &: [0,1,2,1,0,0,0], \\
3 &: [0,0,2,2,0,0,0], \\
4 &: [0,2,1,0,0,0,0], \\
5 &: [0,0,3,0,0,0,0].
\end{align*}
\]

All \(\binom{6}{2} = 15\) unordered pairs differ, and every ordered pair of distinct vertices fails the radius-one marked comparison. Every pair of vertices lies within three steps, hence within \(6-1\). No other graph on six vertices is scanned. `asymmetric_iff_told_apart`, the maximizer at every order \(n \ge 6\), and the extension of a component isomorphism stay in Lean. The receipt `marked_graph_bounds_verification.json` records Lean 4.33.0 and allows `propext` and `Quot.sound`. This note does not add a theorem.

## Atlas summary

Source: [der_16041_marked_graph_bounds.md](atlas_summaries/der_16041_marked_graph_bounds.md).

The Lean module `WitnessedDifference.MarkedGraphBounds` is unchanged. `within_bound` says a reachable vertex lies within \(n-1\) steps. `two_edge_readings` separates the triangle-tail vertices 0 and 3 at radius one for induced edges and at radius two for traversed edges. `path_first_variety` lists the six squared row distances of the three-vertex path at power one and records two closed walks at the middle vertex. `variety_envelope` places the exact reciprocal-radius score between \(n/(n-1)\) and \(n\). `six_distinguished` separates the six radius-one signatures of one named graph. `six_maximum` attains the score \(6/1\) on that graph. `asymmetric_iff_told_apart` says rigidity and being told apart agree on every finite simple graph. The Rust census does not list every graph, so it does not show that equivalence, and it does not show the envelope or the reach bound as host-wide theorems.

`component_iso_extends`, `maximum_every_large_order`, and `graph_every_large_order` stay in Lean.

The Rust census is `code/rust/math/information_theory/succession/marked_graph_bounds.rs`, compiled by the existing test target `code/rust/tests/spine/succession.rs`.

- Task: read the triangle-tail charts. Comparison class: vertices 0 and 3, radii 0, 1, and 2, under the marked decision and both edge policies. Cost: \(b^{a-1}\) maps on each chart, 405 maps in all. The rows are \([\top,\bot,\bot]\), \([\top,\bot,\bot]\), and \([\top,\top,\bot]\). The induced charts split at radius one and the traversed charts split at radius two. Vertex 4 lies at distance three from 0, which is within \(5-1\). A radius above 2 is not a row.
- Task: read the three-vertex path. Comparison class: the six ordered pairs and the entry at power two on the middle vertex. Cost: one squared gap per pair, plus that entry. The radicands are \([3,0,3,3,0,3]\). Four of them are 3. The census does not evaluate a square root. The middle return is 2. The ends meet at distance two, which is \(3-1\).
- Task: read the six-vertex score named by `six_maximum`. Comparison class: the one graph `six`, six unit radii, and six radius-one degree histograms. Cost: six reciprocal additions and 15 signature comparisons. The score is \(6/1\). On this score, \(6/5 \le 6/1 \le 6\). The histograms are pairwise distinct, and distinct vertices fail the radius-one marked comparison. Every pair lies within three steps. No other six-vertex graph is scanned.

The dossier is `dag/derivations/06_wdp/der_16041_marked_graph_bounds.md`. The Lean receipt is `dag/derivations/06_wdp/evidence/lean_receipts/marked_graph_bounds_verification.json`. Rigidity on every finite simple graph, the maximizer at every order \(n \ge 6\), and component extension remain the Lean proofs.
