# Exact contextual fraction on symmetric binary cycles

The earlier archived CHSH calculation bounds the noncontextual weight by \(78/125\). The same bound and its attaining split extend to every symmetric binary cycle table, using the nearest odd template of the disagreement profile. [Earlier archived calculation, lines 93–95](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_004952_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md).

Write \(p_i\in[0,1]\cap\mathbb Q\) for the disagreement probability on edge \(i\). The two diagonal cells have mass \((1-p_i)/2\) and the two off-diagonal cells have mass \(p_i/2\). A decomposition gives weight \(\lambda\) to the local tables of a normalized nonnegative joint law and weight \(1-\lambda\) to a normalized nonnegative residual table. In the contextual-fraction problem the residual must have matching marginals on shared vertices.

For an odd binary template \(w\), let \(D(p,w)=\sum_i |p_i-w_i|\) be the sum of the masses of the outcomes that contradict its edge parities. Every joint law has total losing mass at least one, since its vertex words give even parity around the cycle. Its contribution to the total losing mass in any proposed decomposition is therefore at least \(\lambda\). The residual contributes nonnegative mass, giving \(\lambda\le D(p,w)\) for every odd \(w\). This upper bound allows any normalized nonnegative residual, and applies in particular when the residual has matching singleton marginals.

Let \(D\) be the nearest odd template distance and let \(\ell=\max(0,1-D)\) be the minimum attainable odd mass. If \(\ell=0\), a joint law realizes the entire table. Otherwise choose a nearest odd template \(w\). For \(D>0\), form a normalized local edge law by assigning weight \(|p_i-w_i|/D\) to the even word obtained by flipping \(w\) at edge \(i\). Integrate those edge words from a uniform initial vertex bit. The contribution of this local law at weight \(D\) exactly supplies the target losing mass in each row. Use the ideal odd-template table with disagreement bit \(w_i\) as the remaining residual. It has uniform singleton marginals at both endpoints of every edge and thus meets the shared-vertex condition. If \(D=0\), the target already equals the ideal odd template. The construction uses its first-bit-flipped even word for the zero-weight local law.

The maximum local weight is \(1-\ell\), so the contextual fraction is \(\ell\). In the two archived CHSH tables this gives \(47/125\) and \(2/5\). The unweighted entrywise \(L_1\) repair cost is twice this fraction by the priced repair theorem with all prices set to one. [Exact cycle repair](../complete_cycle_repair/README.md).

Lean proves the residual's normalization and uniform singleton marginals, the universal local-weight bound, and the attaining decomposition. Rust returns the normalized residual profile and a factored joint law for the local part. Tests reconstruct every cell on all 125 quarter-grid triangle profiles and replay both archived CHSH contextual fractions and the zero-weight endpoints.

[Lean proof](../../../lean4/BinaryCycleFeasibility.lean) · [Rust implementation](../../../code/rust/src/binary_cycle_feasibility.rs) · [Rust tests](../../../code/rust/tests/binary_cycle_feasibility.rs)

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
cargo test --locked --manifest-path code/rust/Cargo.toml --test binary_cycle_feasibility
~~~
