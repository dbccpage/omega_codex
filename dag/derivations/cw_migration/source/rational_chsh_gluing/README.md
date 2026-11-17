# Exact repair and contextual fraction for rational CHSH tables

The [earlier draft](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_004952_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md) (lines 93–95) gives a lower bound on contextual fraction. The [later draft](../../../atlas/archive/research/source_repo_support/quantum_relational_rsi/outputs/20261017_005325_round_3_round_3_contextuality_simplicial_coboundary_defect_claude-fable-5-1.md) (lines 109–119) uses a different table and gives its exact unweighted entrywise repair cost, with an invalid description of the attaining mixture.

For context \(j=(x,y)\), the winning outcomes satisfy \(a\oplus b=xy\). Consider tables giving each losing outcome probability \(\ell_j/2\) and each winning outcome probability \((1-\ell_j)/2\), where \(\ell_j\ge0\) and \(L=\sum_j\ell_j\le1\). Their one-site marginals are uniform. Their CHSH score is \(4-2L\). Every deterministic local strategy wins either one or three contexts, so every normalized positive local mixture has score at most \(2\). Since the witness coefficients are \(\pm1\), the score excess \(2(1-L)\) is a lower bound on the sum of absolute differences across all sixteen cells. There is no factor of \(1/4\) for averaging over contexts and no factor of \(1/2\) for total variation in this cost convention.

Use deterministic tuples in the order \((a_0,a_1,b_0,b_1)\). The complementary pairs below lose exactly the indicated context.

| Context lost | Pair |
|---|---|
| \(00\) | 0110, 1001 |
| \(01\) | 0001, 1110 |
| \(10\) | 0100, 1011 |
| \(11\) | 0000, 1111 |

Give each strategy in pair \(j\) weight \(\ell_j/2\). These eight weights have total \(L\). In context \(j\), this submixture contributes \(\ell_j/2\) to each losing outcome and \((L-\ell_j)/2\) to each winning outcome. Add \(1-L\) times the PR table, whose two winning outcomes have probability \(1/2\) in each context, to recover every entry of the target. A decomposition with local weight \(\lambda\) and a residual of normalized nonnegative rows has score at most \(2\lambda+4(1-\lambda)\). Thus \(\lambda\le L\), and the constructed residual is also no-signalling, so contextual fraction is exactly \(1-L\). The subnormalized weights cover the zero-local-mass endpoint directly.

For a nearest local table, add the missing weight \(1-L\) equally to the two strategies in the \(11\) pair. The other three rows stay fixed. The two losing entries of row \(11\) each increase by \((1-L)/2\), and the two winning entries each decrease by that amount. The resulting cost is \(2(1-L)\), attaining the lower bound.

| Archived model | Losing mass in \(00,01,10,11\) | CHSH score | Contextual fraction | Minimum unweighted \(L_1\) cost |
|---|---|---|---|---|
| Earlier asymmetric | \(1/10,1/10,1/10,81/250\) | \(344/125\) | \(47/125\) | \(94/125\) |
| Later isotropic | \(3/20,3/20,3/20,3/20\) | \(14/5\) | \(2/5\) | \(4/5\) |

For the later draft's particular isotropic repair, give all eight strategies weight \(1/8\) each. The resulting rows have winning entries \(3/8\) and losing entries \(1/8\). The four tuples written in the draft give a uniform table with every entry \(1/4\) under equal weights. Its other proposed criterion equates \(a_0=b_0=b_1=a_1\), which admits only 0000 and 1111, both losing context \(11\). The corrected eight-strategy witness preserves the claimed \(4/5\) optimum.

Every cell of each target has positive probability, so a fixed global assignment, for example 0000, restricts to an allowed outcome in each context. The minimum deterministic support-gluing defect is zero. Arbitrary independently chosen supported outcomes can still disagree, and the score bound excludes a positive joint distribution reproducing either table. A promotion rule requiring that distribution therefore refuses. The formal comparison is over the rational tables and rational distributions. The same separating inequalities apply algebraically to real distributions, and the rational certificates give attainment there as well. Quantum realization claims belong to the archived physics discussion.

Lean checks 20 results, including the parameterized constructions and both concrete optima in the normalized-mixture formulation. Rust constructs exact certificates, checks all 16 deterministic scores, and replays the two archived targets and all 1,001 denominator-ten losing-mass quadruples with total at most one.

[Lean proof](../../../lean4/RationalChshGluing.lean) · [Rust construction](../../../code/rust/src/rational_chsh_gluing.rs) · [Rust tests](../../../code/rust/tests/rational_chsh_gluing.rs)

~~~text
cargo run --locked --quiet --manifest-path code/rust/Cargo.toml --bin verify_repository
cargo test --locked --manifest-path code/rust/Cargo.toml --test rational_chsh_gluing
~~~
