# Exact joint feasibility on symmetric binary cycles

The archived CHSH tables have uniform singleton marginals on a four-cycle. Every binary row with both singleton marginals uniform is determined by its disagreement probability \(p_i\). Its diagonal cells have mass \((1-p_i)/2\) each and its off-diagonal cells have mass \(p_i/2\) each. This derivation decides joint feasibility for arbitrary \(p_i\in[0,1]\cap\mathbb{Q}\) on a simple binary cycle of length \(n\ge3\). [Archived empirical and CHSH models, lines 36–41 and 109–119](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_005325_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md).

Let \([\ell_i,u_i]\) be the attainable range for the probability that the first \(i\) edge bits have odd xor, subject to their prescribed individual probabilities. The empty prefix has range \([0,0]\). For next edge probability \(b=p_i\), update
\[
\ell_{i+1}=\max(0,\ell_i-b,b-u_i),\qquad
u_{i+1}=\min(1,u_i+b,2-\ell_i-b).
\]
The lower endpoint \(\ell_n\) is the exact minimum attainable final odd mass. A joint law on vertices exists exactly when \(\ell_n=0\).

For an old prefix parity bit of mean \(a\), a new edge bit of mean \(b\), and their xor of mean \(c\), the four pair probabilities for \(11,10,01,00\) are respectively
\[
\frac{a+b-c}{2},\quad\frac{a+c-b}{2},\quad
\frac{b+c-a}{2},\quad\frac{2-a-b-c}{2}.
\]
Their nonnegativity gives the interval update. In the reverse direction, for any \(c\) in the updated interval the choice \(a=\max(\ell_i,b-c,c-b)\) is in the old interval and makes the four probabilities nonnegative. Normalize the two rows of this pair table to get the law of the new bit conditional on the old prefix parity. A zero-mass row can assign the new bit zero with probability one. Applying the transition preserves the earlier bit marginals and realizes both new probabilities. Induction therefore proves the entire interval is attainable.

The edge bits of any vertex word around a cycle have even xor. Conversely each even edge word determines a vertex word for each of the two starting bits. Choosing the starting bit uniformly splits each edge's agreement and disagreement masses between its two corresponding cells. Thus a law confined to even edge words gives exactly the requested local tables. With nonnegative atom weights, final odd mass zero confines the law to even words up to atoms of mass zero.

Rust computes one interval per prefix, backtracks from final odd mass zero, and stores the two conditional probabilities of a one at each edge. A vertex atom is evaluated by following its edge bits through those transitions and multiplying by \(1/2\) for the starting bit. This uses a linear number of rational operations and stores a linear number of values. The bit complexity depends on the input and intermediate rational sizes.

The Rust tests compare against the general exact marginal LP on all 125 quarter-grid triangle profiles, classify all 504 deterministic edge words on cycles of length three through eight and replay their feasible laws, recover the full table of a fractional example, and evaluate an atom on a 130-vertex cycle. The two archived CHSH tables have minimum final odd masses \(2/5\) and \(47/125\).

[Lean proof](../../../lean4/BinaryCycleFeasibility.lean) · [Rust implementation](../../../code/rust/src/binary_cycle_feasibility.rs) · [Rust tests](../../../code/rust/tests/binary_cycle_feasibility.rs) · [General repair LP](../probabilistic_gluing/README.md)

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
cargo test --locked --manifest-path code/rust/Cargo.toml --test binary_cycle_feasibility
~~~
