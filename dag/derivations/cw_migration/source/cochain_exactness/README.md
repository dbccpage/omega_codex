# Coboundary defect and cochain exactness

The [RSI monograph](../../../atlas/archive/000_relational_reasoning_and_rsi_impossibility/docs/pre_integration_monograph.md) states that a positive triangle defect obstructs regraduation by a vertex potential. Its higher-cochain discussion also asserts that any nonexact perturbation has positive defect. The first claim follows from the coboundary identity. The second is false on general complexes.

For a rational cochain \(c\) on oriented simplices, the coboundary is

\[
(dc)(v_0,\ldots,v_{k+1})=\sum_i(-1)^i c(v_0,\ldots,\widehat v_i,\ldots,v_{k+1}).
\]

For \(i<j\), omitting \(i\) first and then \(j\) contributes sign \((-1)^{i+j-1}\). Omitting \(j\) first and then \(i\) contributes \((-1)^{i+j}\). Thus \(d(dc)=0\) in every degree. Over a finite set of admitted simplices, \(\sum_\sigma |dc(\sigma)|>0\) gives one simplex with nonzero coboundary and rules out \(c=db\). Zero defect establishes closedness. Exactness of all closed cochains would additionally require vanishing cohomology in the relevant degree.

Take one filled triangle on vertices \(0,1,2\) and an unfilled three-edge cycle on \(3,4,5\). Give all oriented edges value zero except \(c(3,4)=1\). The only filled triangle has zero coboundary. The closed walk \(3\to4\to5\to3\) has value \(1\), since the final step reverses the edge \(3\to5\). A potential \(p\) would give edge values \(p(v)-p(u)\). These telescope to zero on every closed walk, so no potential exists for this example.

[Lean](../../../lean4/CochainExactness.lean) proves alternating cancellation over arbitrary finite vertex lists, the nonzero-face obstruction, walk telescoping, and the rational six-vertex example. The coboundary identity applies to simplicial complexes by evaluating on admitted simplices and using their faces. In the [Rust implementation](../../../code/rust/src/cochain_exactness.rs) a caller specifies the simplex orientations and supplies the face values. Missing face values propagate as an unavailable result.

For edge cochains, Rust also constructs a rational potential on a spanning forest. Each component starts at potential zero. Discovery along an oriented edge sets the new potential to the known potential plus the signed edge value. If an edge disagrees with the potentials already assigned to both endpoints, the forest path from the root to its source, the edge itself, and the reversed forest path from its target back to the root form a closed walk. Its sum is \(p(u)+c(u,v)-p(v)\ne 0\). If all edges agree, the assigned vertex values give a potential for the entire edge list. The verifier checks every potential difference or replays the supplied walk, without rerunning the forest search. The edge-potential procedure covers degree one. The cancellation proof covers every degree.

Run the [Rust fixtures](../../../code/rust/tests/cochain_exactness.rs) and the Lean axiom audit through the repository verifier.

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
~~~
