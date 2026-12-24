# Slice C. Conditional gap and a counterexample to C2

**Statement.** The proposed C2 classification of row quotients of every dephased order-six complex Hadamard fails for the order-six Fourier matrix. The independent clock-extraction question for exact MUB triples remains open.

**Holds on (terms).** Write the unnormalized matrix as $H_{rc}=\zeta^{rc}$ for $0\le r,c<6$, with $\zeta=e^{2\pi i/6}$. Its first row and column are one, and $H^*H=HH^*=6I$ by the finite geometric sum. For distinct rows the quotient at column $c$ is $\overline{H_{rc}}H_{sc}$.

**Discharges / extends.** Rows 0 and 3 have quotient $\zeta^{3c}=(-1)^c$. The six entries consist of two distinct values with multiplicities $(3,3)$. A common phase and a permutation preserve these multiplicities. The doubled cube roots have multiplicities $(2,2,2)$, and a rotated regular hexagon has six distinct vertices.

**Counterexamples / excluded scope.** This example obeys column orthogonality as well as row orthogonality. It blocks the proposed two-pattern inference from the Hadamard conditions. A common order-three unitary acting on three bases is a separate statement. C3–C5 have no proofs in this slice.

**Lean / Rust / receipt pointers.** The Rust verifier checks the six alternating quotients using exact arithmetic in the sixth roots of unity. [Rust verifier](../../implementation/code/rust/mub_gap_identities.rs) · [Lean module](../../implementation/lean4/ConditionalGap.lean)

## What the conditional gap proves

A Lean `Reading` supplies 126 rational entries and a rational Gram defect. Set $N=9^{156}$ and $\eta=10^{-6379N}$. With zero Gram defect and the lower bound
$$
10^{-12756N}\le 10\,\mathrm{gramDefect}
  +360\sum_{k=0}^{125}(p_k-1/6)^2,
$$
`exists_dev_gt_two_eta` gives an index with $|p_k-1/6|>2\eta$, and `conditional_gap` gives $|p_k-1/6|>\eta$. Indeed, $181440<10^6<10^{2N}$ and $2\cdot6379=12756+2$. The module takes the displayed inequality as `ResidualLower`. Connecting actual complex bases and their generally real probabilities to the geometric residual bound remains a separate obligation. [Quantitative proof](proof.md)

For unnormalized Hadamards $H,K$ in **one common coordinate system**, the transition of the normalized column bases is $H^*K/6$. If both matrices have first column all ones, their normalized first columns coincide. The Lean border identities give $|(H^*K)_{00}|^2=36$, hence physical probability one, while unbiasedness would require the raw squared modulus to be six. Independent row dephasings of the two inputs can change their cross probabilities.

## Remaining formal steps

The order-three Fourier inversion in `fourier_column_opposite` is proved over Eisenstein integers. The geometric argument requires a common order-three unitary that fixes one basis raywise and cycles the original rays of the other two bases. The paper uses published symmetry coverage and Sun’s Theorem 8.2 to exclude an extra unbiased ray. This module assumes the residual bound downstream of those steps. [Geometric terms](proof.md#2-the-dimension-six-obstruction)

The height argument still needs its multivariate critical equations and the link to a real minimum in Lean. On a fixed face of the cube, at a relative-interior minimizer of $10F_S+t\sum_i x_i^{10}$ with $t>0$, each free coordinate satisfies $x_i^9=-t^{-1}\partial_iF_S$. Replacing $x_i^9$ preserves evaluation at that point. The univariate lemma `cleared_critical` checks differentiation. The lemma `positive_rat_root_lower` applies to a positive rational root. The argument that the real minimum $10\mu$ is a root of the bounded-height polynomial remains in the paper. [Height estimate](proof.md#3-an-explicit-algebraic-lower-bound)
