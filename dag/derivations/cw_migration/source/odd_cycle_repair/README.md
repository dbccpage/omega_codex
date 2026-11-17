# Exact priced repair on an odd-parity binary cycle

The archived CHSH calculation is the four-cycle instance. Order its measurements \(a_0,b_0,a_1,b_1\) around the cycle. The contexts appear as \(00,10,11,01\), with parity word \(0,0,1,0\). Adjacent distinct contexts share one measurement, opposite contexts share none, and every intersection of three distinct contexts is empty. The archive's sentence claiming an overlap for each pair is corrected at that scope. [Archived CHSH model and calculation, lines 109–119](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_005325_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md).

Let \(v_0,\dots,v_{n-1}\) be binary measurements around a cycle, with \(n\ge3\) and indices taken modulo \(n\). Edge \(i\) wants a parity \(t_i\), where \(\bigoplus_i t_i=1\). In its observed table the two outcomes of parity \(t_i\) have probability \((1-\ell_i)/2\) each, and the two of opposite parity have probability \(\ell_i/2\) each. Assume \(\ell_i\ge0\) and \(L=\sum_i\ell_i\le1\). These tables have uniform singleton marginals. Let \(p_i\ge0\) be the edge prices and \(p_*=\min_i p_i\). The least repair cost over normalized nonnegative global laws is
\[
\min_Q \sum_i p_i\sum_{a,b\in\{0,1\}}\left|Q_i(a,b)-e_i(a,b)\right|
  = 2p_*(1-L).
\]

Every deterministic assignment has even parity around the cycle, since each vertex bit occurs twice in the xor of the observed edge parities. It must therefore lose at least one edge. Under any normalized global law let \(u_i\) be its probability of losing edge \(i\). Then \(\sum_i u_i\ge1\). The signed row difference obtained by taking the two losing cells with coefficient \(+1\) and the two winning cells with coefficient \(-1\) is \(2(u_i-\ell_i)\). Its value is bounded by the row's entrywise \(L_1\) distance. Each row distance is nonnegative, so the priced sum is at least \(p_*\) times the unpriced sum, hence at least \(2p_*(1-L)\).

For any edge \(j\), flip the target parity at \(j\). The resulting word has even parity and can be realized by starting at bit zero and walking the cycle, assigning the next bit by xor with the required edge parity. The same walk from bit one gives the complemented assignment. Each of these assignments loses only edge \(j\). Choose any cheapest edge \(j_*\), set \(m_j=\ell_j+\mathbf{1}_{j=j_*}(1-L)\), and give each member of pair \(j\) weight \(m_j/2\). The masses sum to one. Every repaired row is symmetric with losing mass \(m_j\). All of the added losing mass is in row \(j_*\), where the two winning and two losing cell changes give total distance \(2(1-L)\).

The boundary \(L=1\) already admits a joint extension. If \(L<1\), the losing-probability bound rules out an exact extension even when a zero-priced edge makes the priced repair cost zero. The derivation concerns the declared odd parity and symmetric rows with \(L\le1\).

Lean checks the parity obstruction, the single-loss witness, the priced bound and its attainment, and the CHSH intersection correction. Rust returns exact rational repaired rows and a sparse normalized joint law with at most \(2n\) atoms. Tests replay all 252 odd parity words on cycles of lengths three through eight. The triangle and both archived CHSH optima also agree with the generic rational LP.

[Lean proof](../../../lean4/RationalChshGluing.lean) · [Rust construction](../../../code/rust/src/odd_cycle_repair.rs) · [Rust tests](../../../code/rust/tests/odd_cycle_repair.rs) · [Rational CHSH derivation](../rational_chsh_gluing/README.md)

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
cargo test --locked --manifest-path code/rust/Cargo.toml --test odd_cycle_repair
~~~
