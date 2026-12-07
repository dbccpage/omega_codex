# Exact priced repair for symmetric binary cycle tables

Let \(p_i\in[0,1]\cap\mathbb Q\) be the disagreement probability of edge \(i\) on a simple binary cycle with \(n\ge3\). The table has diagonal cells \((1-p_i)/2\) and off-diagonal cells \(p_i/2\). For an odd binary word \(w\), set \(D(p,w)=\sum_i|p_i-w_i|\). Write \(d_{\rm odd}(p)\) for its minimum over odd words, \(\ell(p)\) for the minimum odd mass of an edge law with marginals \(p_i\), and \(c_*=\min_i c_i\) for the cheapest nonnegative edge price. The exact minimum priced sum of entrywise absolute differences from a global law's marginals is
\[
2c_*\ell(p)=2c_*\max(0,1-d_{\rm odd}(p)).
\]
This specializes the archived four-cycle calculation, whose prices are all one. [Archive, lines 109–119](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_005325_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md).

For a prefix, let \(E,O\) be the distances to its nearest even and odd binary words. Appending disagreement \(b\) updates the distances to \(E'=\min(E+b,O+1-b)\) and \(O'=\min(O+b,E+1-b)\). Choosing the minimizing predecessor at each step gives a nearest word. The empty state uses \(E=0\) and an odd sentinel of two, which is unused at the first minimizing transition for \(b\in[0,1]\). Substitution in the parity interval recurrence gives \(\ell=\max(0,1-O)\) and \(u=\min(1,E)\). This identifies the exact feasibility obstruction with distance to the nearest odd template. [Parity interval proof](../binary_cycle_feasibility/README.md).

For any joint candidate, let \(q_i\) be its disagreement probability on edge \(i\). Every vertex word has even edge xor, so \(d_{\rm odd}(q)\ge1\) by the interval identity. For an odd template \(w\), the two cells with parity different from \(w_i\) have total mass \(|q_i-w_i|\). The signed contrast between those cells and the other two bounds \(2(|q_i-w_i|-|p_i-w_i|)\) by the row's absolute difference. The row distances are nonnegative, so their priced sum is at least \(2c_*(1-D(p,w))\). The argument allows all normalized nonnegative joint candidates, including candidates with nonuniform singleton marginals.

If \(\ell=0\), the original tables have a joint law. For \(\ell>0\), choose a closest odd template \(w\) and a cheapest edge \(j\). Put \(r_i=|p_i-w_i|+\ell\,\mathbf{1}_{i=j}\). These weights are nonnegative and sum to one. The even edge word obtained by flipping \(w\) at edge \(i\) is given weight \(r_i\). This edge law has disagreement \(r_i\) when \(w_i=0\) and \(1-r_i\) when \(w_i=1\). Integrating from a uniform starting bit gives the symmetric cycle marginals. The sole changed disagreement moves edge \(j\) away from its template bit by \(\ell\), and the four changed cells have total absolute difference \(2\ell\). A zero-priced edge can therefore make the cost zero while the original table still lacks a joint law.

Rust computes the same nearest odd recurrence and the same one-edge change, then reuses the factored feasibility solver for the repaired law. The tests compare complete unweighted optima with the general exact LP on all 125 quarter-grid triangle profiles, replay the repaired marginals, and check positive, zero, and invalid edge prices.

[Lean proof](../../../lean4/BinaryCycleFeasibility.lean) · [Rust implementation](../../../code/rust/src/binary_cycle_feasibility.rs) · [Rust tests](../../../code/rust/tests/binary_cycle_feasibility.rs)

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
cargo test --locked --manifest-path code/rust/Cargo.toml --test binary_cycle_feasibility
~~~
