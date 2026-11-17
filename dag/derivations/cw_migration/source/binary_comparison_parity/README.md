# Parity of binary comparison evidence

The [archived endpoint gate](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_005325_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md) (lines 129–131) distinguishes agreement, mismatch, and undefined views. The [archived correction](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/REVIEW_CORRECTIONS_2026_10_24.md) (line 7) gives an alternating two-value trace with agreement across every full lag-two window. Fixing the report alphabet to two labels gives an exact criterion for those consequences.

An observed comparison between slots \(a,b\) imposes \(r_a\oplus r_b=p\), where \(p=0\) means agreement and \(p=1\) means mismatch. The XOR of the flags on a walk equals the XOR of the endpoint labels in every consistent assignment. Thus a closed walk with odd parity contradicts the evidence. Conversely, if every closed walk has even parity, the parity from a chosen root to each slot is independent of the walk. Assign zero to the root and that parity to the slot. This gives a consistent model on every component, including isolated slots.

For consistent evidence, the comparison between two slots is forced precisely when an observed walk connects them. Its outcome equals the walk parity. Across components, complementing all labels in one component reverses the queried comparison and preserves every observed comparison. The model class here has exactly two available labels. For instance, two consecutive mismatches force agreement between the first and third labels. On an alternating trace this explains the full lag-two agreement while adjacent comparisons differ.

The Rust checker propagates values along the input graph, returns a full model and each forced required parity, and reports an unresolved parity between components. On contradictory evidence, it returns a walk assembled from two root paths and the comparison that conflicts with them. A separate checker verifies adjacency, closure, and odd parity against the original input indices. The walk may repeat vertices or edges.

The fixtures check all 729 mixtures of known agreement, known mismatch, and unknown comparison on four slots against all 16 binary assignments. They also exercise parallel comparisons, self-mismatch, and invalid indices. Packet delivery remains a separate requirement when the protocol calls for it.

[Lean proof](../../../lean4/LatencyEndpoints.lean) · [Unrestricted alphabet](../comparison_evidence/README.md) · [Delivery condition](../declared_comparison_entailment/README.md) · [Rust audit](../../../code/rust/src/latency_endpoints.rs) · [Rust fixtures](../../../code/rust/tests/latency_endpoints.rs)

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
~~~
