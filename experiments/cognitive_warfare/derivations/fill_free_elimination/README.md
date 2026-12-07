# Fill-free elimination and minimum maximum bag size

A vertex is simplicial if its current neighbors form a clique. A perfect elimination order removes only simplicial vertices, so the usual fill step creates no edges. Deleting vertices from such an order preserves the property on the induced graph. Hence a nonempty residual graph with a perfect order always has a simplicial vertex, and any simplicial choice can be prepended to a perfect order of the remainder. A residual with no such vertex rules out a perfect order for the original graph.

Each generated bag is an original clique. In any comparison order, its first eliminated vertex has every other clique member as a later neighbor and hence hosts the entire clique. Therefore the largest fill-free bag is a lower bound on the largest bag of every elimination order. The fill-free order attains that bound. Rust picks the smallest remaining measurement ID among the simplicial choices and passes the resulting order to the existing bag constructor. Its failure reports the residual graph vertices. A graph with no perfect order can still have a valid decomposition using fill.

Tests compare recognition and minimum maximum bag size against all orders on all 64 simple labeled four-vertex graphs. They also check the CHSH four-cycle residual and the size bound on a triangle.

[Lean](../../../lean4/WeightedProfileDefect.lean) · [Rust](../../../code/rust/src/deficiency_lp/probabilistic_gluing/elimination.rs) · [Tests](../../../code/rust/tests/probabilistic_gluing.rs) · [Elimination with fill](../elimination_bags_probabilistic_repair/README.md)
