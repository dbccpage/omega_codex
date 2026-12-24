# A finite Fisher form and its exact change (fourth slice of the three-principles study)

Module: `fm/lean/Math/WitnessedDifference/DiscreteFisher.lean`, DAG node DER-336.
Receipt: `dag/derivations/09_information/evidence/lean_receipts/wdp_discrete_fisher_verification.json` (32 theorems; 3 use no axiom, 4 use
`propext`, 25 use `propext` and `Quot.sound`).
Finite check: `code/rust/checks/checks_g07/check_discrete_fisher.rs` (binary
`check_discrete_fisher`), label FINITE_COMPUTATION.
OWE-116 records a checked price at DER-16113. The finite comparison includes mixed visible and invisible pairs. Recovering a continuum correction also requires specifying the particle quadrature and its normalisation.

This is the fourth slice of the study "Three action principles, one witness?" (2026-11-12).
It takes one term of one equation of Smolin's 2015 paper and asks what it says on a finite
table of numbers, with no limit taken. It imports no other module. The statement of the
related claim in theory_of_finite_quantum_mechanics was not read before this slice was
written; the two are to be compared afterwards.

Nothing here is about a physical system or an experiment. The module states no integral, no
derivative, no limit and no equation of motion.

## Source, and what is Supplied

### Verification against Smolin v1

The supplied 24-page PDF identifies itself as arXiv:1506.02938v1 [quant-ph], 9 June 2015. Its SHA-256 is `58c2fb1bd736763d430c1499a5eb19917bd56243e455925075d4c2316ce5c03a`, matching the upload ledger entry for `file-TNCAYbsohNUiqugsAH7seh`. The following transcriptions were checked against the rendered PDF pages. [Versioned source](https://arxiv.org/pdf/1506.02938v1)

On p. 10 equation (31) reads

$$
\mathcal U^{\mathcal V}=-\frac{\hbar^2}{8m}\mathcal V
=\frac{\hbar^2}{8m}\int d^dz\,\rho
  \left(\frac{1}{\rho}\partial_a\rho\right)^2
+O\!\left(\frac{1}{N^{2/d}}\right).
$$

The line immediately after the display reads “which we recognize as the term whose variation gives the Bohmian quantum potential.” On p. 12 the source writes “where the quantum potential $U^Q$ is given by” and equation (52) reads

$$ U^Q=-\frac{\hbar^2}{2m}\frac{\nabla^2\sqrt{\rho}}{\sqrt{\rho}}. $$

Equations (6) and (7) on p. 6 define the view for $k\ne i$ by $V_i^{ka}=(x_i^a-x_k^a)/D(i,k)^2$, with reciprocal squared distance equal to $\Theta(R-|x_i-x_k|)/|x_i-x_k|^2$. Equation (8) gives $\mathcal I_{ij}=N^{-1}\sum_k(V_i^{ka}-V_j^{ka})^2$. Equation (9) sums this over ordered $i\ne j$, giving $\mathcal V=A N^{-3}\sum_{i\ne j,k}|V_i^k-V_j^k|^2$. The self-view in the triple sum needs a convention since (6) defines only $k\ne i$. Taking zero self-view or omitting self-indices gives the same leading comparison below. The particle construction specifies a sum of view differences. The three nearest-neighbour density denominators examined in this note do not appear in that definition. The midpoint version exactly reproduces the Fisher energy on a ring. This is an identity for the chosen stencil.

**Particle average and the reported correction.** For a fixed $k$, expanding the squared norm gives $\sum_{i,j}|v_i-v_j|^2=2M\sum_i|v_i|^2-2|\sum_i v_i|^2$ for $M$ view entries. The same expansion of the two integrals in (27), over the annulus $a(z)<|x|<R$ with weight $\rho(z+x)$ and $K(x)=x/|x|^2$, gives $2(I_0 I_2-|I_1|^2)$, where $I_0=\int\rho$, $I_1=\int K\rho$, $I_2=\int |K|^2\rho$ on that annulus. For smooth density the constant part of $I_1$ integrates to zero. Isotropy gives its linear part as the annulus volume times $\nabla\rho/d$. This is the negative squared-gradient contribution in the variety and gives a positive contribution to the energy in (10). The remaining normalization, density-dependent inner cutoff $a(z)=(N\rho(z))^{-1/d}$, and outer cutoff $R=N^{-1/d}r'$ enter the particle-to-integral step (22)–(29).

At fixed $r'$, equation (30) prints the correction inside the variety integrand as $N^{-2/d}\,[d/(d+2)]\,r'^2(\nabla^2\rho)^2/\rho^2$. Equation (32) prints the corresponding energy correction as $-N^{-2/d}\hbar^2 r'^2/(8m)\int d^dz\,\rho(\nabla^2\rho/\rho)^2$. The displayed coefficients differ by $d/(d+2)$ after multiplication by $-\hbar^2/(8m)$. Both the order and the discrepancy can be read directly on page 10. Equation (31) alone specifies only the order.

**Why a finite-particle estimate requires a sampling condition.** In one dimension compare an evenly spaced sample with spacings alternating between $(1-c)/N$ and $(1+c)/N$, $0<c<1/2$, on a unit interval with even $N$. Both empirical measures converge weakly to the uniform law and have spacing comparable to $N^{-1}$. Take $R=3/(2N)$. Every interior site sees just its two neighbours. The two nonzero signed view entries at a site are $N/(1-c)$ and $-N/(1+c)$ in either orientation. The exact expansion above gives
$$
\lim_{N\to\infty}\frac{\mathcal V}{A N}
=2\left((1-c)^{-2}+(1+c)^{-2}\right).
$$
The two end sites change the normalized result by $O(N^{-1})$. For $c=0$ the limit is 4. The difference is $4c^2(3-c^2)/(1-c^2)^2>0$. The same separation persists at arbitrarily large fixed cutoffs. For $r'=L+1/2$ with integer $L\ge1$, every interior column has $L$ neighbours on each side. At offset $j$ the two distances are $(j-\gamma_j)/N$ and $(j+\gamma_j)/N$, where $\gamma_j=c$ for odd $j$ and zero for even $j$. The limiting normalized variety is twice the sum of $(j-\gamma_j)^{-2}+(j+\gamma_j)^{-2}$ for $1\le j\le L$. Strict convexity increases each odd summand. Even with $c=c_N=N^{-1/4}$, so that every gap divided by $1/N$ tends to one, the $L=1$ normalized excess is of order $N^{-1/2}$ above the $O(N^{-1})$ endpoint contribution. A common renormalization and a one-point density do not identify even the fixed-$c$ leading coefficients. A rigorous remainder of order $N^{-2/d}$ needs assumptions on the local particle distribution and quantitative control of the replacements in (23) and (27). The deterministic ring estimates concern spatial sampling of a smooth density and do not make that replacement. For the variation in any dimension, positive $C^2$ density and a compactly supported smooth density perturbation give $\delta\int|\nabla\rho|^2/\rho=-4\int(\Delta\sqrt\rho/\sqrt\rho)\delta\rho$ by writing $\rho=a^2$ and integrating by parts. Multiplication by $\hbar^2/(8m)$ yields the coefficient in (52).

### The horizon restriction changes the particle sum

Fix the source index $k$. Let $B_k$ contain the $m_k$ visible entries in its view column, and take zero self-view. Equation (9) sums over all ordered pairs in the column. Equation (27) integrates both entries over the annulus. Even if its inner cutoff retains every nonzero view, restricting both finite indices to that visible set loses the following amount. A nonzero view below the chosen inner cutoff would require a further comparison.

$$
\sum_{i,j=1}^N |v_i-v_j|^2-\sum_{i,j\in B_k}|v_i-v_j|^2
=2(N-m_k)\sum_{i\in B_k}|v_i|^2 .
$$

Each visible entry pairs with every outside zero in both orders. Every pair of outside entries contributes zero. The unrestricted and restricted columns agree exactly when there are no outside entries or every visible entry vanishes. The same argument applies componentwise in any dimension, and with $N-1$ entries if the self-index is omitted. The smallest column distinguishing the sums is $(1,0)$, with values 2 and 0. Lean checks the formula, the equality criterion and invariance under reordering the column. For the particle variety multiply these missing column terms by $A/N^3$ and sum over $k$. Their values depend on the neighbourhood counts and the squared view lengths. [Finite column proof](../../../../fm/lean/Math/WitnessedDifference/CyclicFisher.lean)

### Expanding the printed continuum integral in any dimension

Work on the flat unit $d$-torus to remove boundary terms, with positive $C^6$ probability density $\rho$, $d\ge1$. The following calculation is local on Euclidean balls and applies on interior patches as well. Put $\epsilon=N^{-1/d}$ and $L=r'$, fixed. Assume $L>\max_z\rho(z)^{-1/d}$ so every annulus has positive width. At a centre $z$ write $u=\rho(z)$, let $D=\{\xi:u^{-1/d}<|\xi|<L\}$ and put $m_j=\int_D|\xi|^j\,d^d\xi$. The physical annulus is $\epsilon D$. Retain the **first equality** in (29) and write $Z_V=\epsilon^d K(u)$ with $K(u)=d^2/[\Omega^2(L^d u-1)^2]$, using $r=L u^{1/d}$. The following coefficients use the unnormalised Lebesgue integrals printed in (27).

Under $x=\epsilon\xi$, the three moments $I_0,I_2,I_1$ above acquire respective prefactors $\epsilon^d,\epsilon^{d-2},\epsilon^d$, the last after its odd constant part cancels. Their remaining factors are

$$
\begin{aligned}
I_0/\epsilon^d &= u m_0+\epsilon^2 m_2\Delta u/(2d)
                 +\epsilon^4 m_4\Delta^2u/[8d(d+2)]+O(\epsilon^6),\\
I_2/\epsilon^{d-2} &=u m_{-2}+\epsilon^2m_0\Delta u/(2d)
                 +\epsilon^4m_2\Delta^2u/[8d(d+2)]+O(\epsilon^6),\\
I_1/\epsilon^d &=m_0\nabla u/d
              +\epsilon^2m_2\nabla\Delta u/[2d(d+2)]+O(\epsilon^4).
\end{aligned}
$$

Taylor-expand $\rho(z+\epsilon\xi)$ at the fixed centre. Odd scalar moments vanish. The second angular moment is the identity tensor divided by $d$, and the fourth is the sum of the three pairings of Kronecker deltas divided by $d(d+2)$, with averages over unit directions. These identities follow from rotational invariance and contraction of two indices. All Taylor remainders are uniform because the annuli stay bounded and away from zero and the first six derivatives are bounded. Here $\Delta^2u$ denotes the iterated Laplacian.

Multiplying the moments in $2(I_0I_2-|I_1|^2)$ gives equation (27), with (29) inserted, as

$$
2\epsilon^{3d-2}\int d^dz\,uK(u)
  [T_0+\epsilon^2T_2+\epsilon^4 T_4+O(\epsilon^6)],
$$

where

$$
\begin{aligned}
T_0 &=u^2m_0m_{-2},\\
T_2 &= \frac{u(m_0^2+m_2m_{-2})}{2d}\Delta u
       -\frac{m_0^2}{d^2}|\nabla u|^2,\\
T_4 &=\frac{u(m_0m_2+m_4m_{-2})}{8d(d+2)}\Delta^2 u
       +\frac{m_0m_2}{4d^2}(\Delta u)^2
       -\frac{m_0m_2}{d^2(d+2)}\,\nabla u\cdot\nabla\Delta u .
\end{aligned}
$$

The powers are already distinguishable at constant density. For $u=1$, (27) with (29) gives a positive constant times $N^{-3+2/d}$, whereas (30) starts with $R^{-2}=N^{2/d}/L^2$. There is also a discrepancy after allowing removal of a density-independent constant. In $d=1$, $m_0=2(L-1/u)$ and $m_{-2}=2(u-1/L)$, so the leading term is $8\int\rho^2\,dz/(N\Omega^2L)$. Densities $1$ and $1+\delta\cos(2\pi z)$ at the same admissible $L$ have integrals of their squares equal to $1$ and $1+\delta^2/2$. Periodic total derivatives integrate to zero and cannot account for this difference. Thus the displayed normalisation and replacing both indices by annulus integrals do not derive (30) as printed. Amending the particle comparison would require specifying the treatment of mixed pairs, a normalisation, and particle quadrature accurate to the claimed order. The calculation below gives a direct particle result on one specified sampling law.

### A controlled particle expansion on a smooth one-dimensional sample

Use periodic boundary conditions on the unit line and choose a smooth, strictly increasing lift $q(t+1)=q(t)+1$. Its quantile grid has sites $q(i/N)$ and density $\rho(q(t))=1/q'(t)$. Write $v=q'$, $h=1/N$ and suppose $\max v<r'<2\min v$. The choice $R=r'h$ makes exactly one neighbour on the left and one on the right visible for every sufficiently large $N$. This follows by integrating $v$ over one or two grid cells. It is an explicit microscopic sampling law and horizon.

Put $b_i=h/[q((i+1)h)-q(ih)]$, using cyclic indices. The column at site $i$ has the two nonzero entries $-b_{i-1}/h$ and $b_i/h$, in either overall sign convention, and $N-2$ zero entries. Summing the exact column variance gives
$$
\frac{\mathcal V}{AN}=4h\sum_i b_i^2-2h^2\sum_i (b_i-b_{i-1})^2 .
$$
This formula uses zero self-views in the $N$-entry column. Omitting the self-index changes the column length to $N-1$ and multiplies the first summand by $1-h$, leaving the second unchanged. Thus the convention matters for subleading terms. Lean checks the variance and the cyclic identity after clearing common denominators. Polynomial expansion gives the same identity for real entries. [Finite particle identities](../../../../fm/lean/Math/WitnessedDifference/CyclicFisher.lean)

At the midpoint $t_i=(i+1/2)h$, the inverse of $b_i$ is the cell mean of $v$. Taylor expansion gives $b_i^{-1}=v+h^2v''/24+h^4v^{(4)}/1920+O(h^6)$ there. The positive minimum of $v$ bounds the reciprocal remainders uniformly. Expanding its inverse square gives the first sum to order $h^4$. For the second sum, the two midpoints around $ih$ give $b_i-b_{i-1}=h(1/v)'(ih)+O(h^3)$, since the $h^2$ correction is a smooth function of the midpoint. Periodic midpoint and rectangular quadratures for these smooth functions have errors of order $O(h^6)$ by Euler–Maclaurin, as all endpoint derivative differences vanish. Thus
$$
\begin{aligned}
\frac{\mathcal V}{AN}
 &=4\int_0^1\rho(x)^3\,dx-h^2 I-2h^3 I+h^4 J_q+O(h^5),\\
 I&=\int_0^1\frac{\rho'(x)^2}{\rho(x)}\,dx,\qquad
 J_q=\int_0^1\left(\frac{(v'')^2}{48v^4}-\frac{v^{(4)}}{240v^3}\right)dt .
\end{aligned}
$$
Indeed, the $h^2$ term of $4b_i^2$ is $-v''/(3v^3)$. Periodic integration by parts gives $\int v''/v^3=3\int(v')^2/v^4$. The substitution $x=q(t)$ identifies $\int(v')^2/v^4$ with $I$ and $\int v^{-2}\,dt$ with $\int\rho^3\,dx$. The column-mean square contributes the displayed $-2h^3I$. In this normalization the extracted quantity $(4\int\rho^3-\mathcal V/(AN))/(h^2(1+2h))$ equals $I-h^2J_q+O(h^3)$. This gives a particle derivation of a Fisher term and an explicit order-$N^{-2}$ correction for this sampling model. The leading subtraction is density-dependent. Identifying this correction with (30) or (32) would also require a derivation for the paper's sampling and normalization in dimension $d$.

The closed-ring identity, positive-site density slope, and explicit stencil error bounds appear in the [queue derivation](../../08_spine/ready_obligations_2026_11_20.md#owe-116--cyclic-fisher-variation-and-discretization-error).

### Original reconstruction from text extraction

L. Smolin, "Quantum mechanics and the principle of maximal variety", arXiv:1506.02938,
version 1 (9 June 2015). The equations below were read from a text extraction of that
version, not checked against the published version, and are Supplied.

| Equation | As read | Used here |
| --- | --- | --- |
| (31) | U_V = (hbar^2 / 8m) times the integral of rho ((1/rho) d rho)^2, plus a term of order N^(-2/d); "the term whose variation gives the Bohmian quantum potential" | the integrand, on a finite table |
| (52) | U_Q = -(hbar^2 / 2m) (second derivative of sqrt rho) / sqrt rho | the form the change is compared with |
| (6) to (9) | the variety as a sum over particle positions | not treated |

Readings chosen here, each a declared assumption:

1. A table `a` of integers stands for sqrt rho, so rho_k = a_k^2. In the source's notation
   (d rho)^2 / rho = 4 (d sqrt rho)^2; the finite form used is 4 times the sum of
   (a_{k+1} - a_k)^2. The constant hbar^2 / 8m is left out.
2. "Variation" is read as the exact change of the sum when one entry is moved by e.
3. The second derivative is read as the second difference a_{j+1} + a_{j-1} - 2 a_j.
4. Lean states the chain (entries in a row, an interior entry moved). The closed ring is
   covered by the finite check only.

## Statements

1. `amp_step`, `energy_bump`: moving an interior entry `a j` by `e` changes the sum of
   squared differences by exactly `e * (2 * (2 a_j - a_{j-1} - a_{j+1})) + 2 e^2`. The
   coefficient of `e` is minus twice the second difference. There is no further remainder.
2. `first_order_zero_iff`, `amp_step_min`, `amp_step_min_strict`, `amp_step_not_flat`: the
   coefficient of `e` is zero exactly when the second difference is zero; then every
   nonzero move raises the two neighbouring terms; otherwise the moves by +1 and -1 give
   different values.
3. `rho_step`: moving `a j` by `e` moves `rho j` by `e * (2 a_j) + e^2`. With statement 1,
   the first-order change of 4 times the sum per unit change of `rho j` is
   -4 (second difference of a at j) / a_j. The two coefficients and their cross-multiplied
   link are Lean statements (statement 7); the quotient as a fraction is computed by the Rust
   check `checks_g07::check_discrete_fisher`.
4. `mid_exact`: (b^2 - a^2)^2 = (b - a)^2 (a + b)^2. Dividing the squared difference of two
   neighbouring rho values by the square of the mean of their square roots gives
   4 (b - a)^2 with no remainder.
5. `forward_split`, `forward_defect_positive`, `forward_defect_negative`:
   (b^2 - a^2)^2 = 4 (b - a)^2 a^2 + (b - a)^3 (b + 3a). Dividing by the left value rho = a^2
   leaves a remainder of third order in the difference, positive on the table 1, 2 and
   negative on the table 2, 1.
6. `mean_split`, `mean_le`: 2 (b^2 - a^2)^2 = 4 (b - a)^2 (a^2 + b^2) - 2 (b - a)^4. Dividing
   by the mean of the two rho values leaves a remainder of fourth order that is never
   positive.
7. The density coefficient, cross-multiplied, over the integers with no division. For a
   move `e` of the middle entry `c` between neighbours `p` and `q`:
   - `density_coeff_cross`: `d * (2c) = 2 (2c - p - q)` iff `d c + (p + q - 2c) = 0`;
   - `density_coeff_all_moves`: `e * (2 (2c - p - q)) = d * (e * (2c))` for every integer
     `e` iff `d c + (p + q - 2c) = 0`, so the first-order change of the sum is `d` times the
     first-order change of the density exactly when `d c` is minus the second difference;
   - `density_coeff_unique`: for `c ≠ 0` at most one such `d`;
   - `density_coeff_zero_iff`: for `c ≠ 0` such a `d` is zero iff `p + q = 2c`;
   - `density_coeff_unique_needs_nonzero`: without `c ≠ 0` uniqueness fails (`c = 0`,
     `p + q = 0`, `d = 0` and `d = 1`);
   - `density_coeff_not_integral`: for `p = 0, c = 2, q = 1` (second difference -3) no
     integer `d` has `d * 2 = 3`. The coefficient is a fraction in general; the integer
     statement is the cross-multiplied one.
   No limit and no continuum expression is stated (OWE-116), and nothing about the slopes
   of the forward and mean forms. Factor of four: `d` is the coefficient for the pair sum
   G = `energy` itself; the finite check reports slopes of 4 G per unit of rho, so its slope
   is 4 d (at the witness `0, 2, 1`: slope 6, d = 3/2).

Supporting: `sq_nonneg`, `sq_pos`, `bump_at`, `bump_off`, `energy_bump_before`,
`energy_bump_at`, `energy_bump_after`, and six lemmas that write 2x, 3x, 4x as sums.

Task, comparison class and cost measure of the one minimum (statement 2). Task: choose the
entry a_j given its two neighbours. Comparison class: all integer moves e of that one
entry. Cost measure: the sum of the two squared differences that contain it.

## What this says about the source's sentence

On a finite table the sentence "the variation of this term gives the quantum potential" is
exact for one way of writing the term and not for the other two tried:

| Way of writing one term from rho | Compared with 4 (b - a)^2 | First-order change equals -4 (second difference) / a |
| --- | --- | --- |
| divide by the squared mean of the square roots | equal | at every site (5994 of 5994) |
| divide by the left rho | remainder (b - a)^3 (b + 3a) / a^2, either sign | at 666 of 5994 sites |
| divide by the mean of the two rho | remainder -2 (b - a)^4 / (a^2 + b^2), never positive | at 666 of 5994 sites |

The price of reading either of the last two rows as the quantum potential is the stated
remainder. This slice does not say which way of writing the term the source intends, and it
states no limit in which the remainders vanish.

## Finite check

`cargo run --offline --release --manifest-path code/rust/Cargo.toml -p checks_g07 --bin check_discrete_fisher`,
exact fractions. Rings of N = 3, 4, 5, 6 points with entries 1, 2, 3: 1080 rings.

- Ring step: 29970 cases (ring, site, move), 0 failures of
  G(a + e at j) - G(a) = -2 e (second difference) + 2 e^2.
- Forward remainder: positive on 925 rings, negative on 143, zero on the 12 constant rings.
- Mean remainder: positive on 0 rings.
- Rings with zero second difference at every site: 12, the constant rings.
- Family a = (M, M + 1, M, M - 1) at the site of M + 1: the forward form's first-order
  change differs from -4 (second difference) / a by the fraction 7111/532400 of it at
  M = 10, 6105601/41212040000 at M = 100, and 6010506001/4012012004000000 at M = 1000.
  Three values; no limit is claimed.
- Cross-multiplied, as exact integers, at all 5994 sites: the first-order coefficient of
  4 G in a_j is -8 (second difference), that of rho_j is 2 a_j, and slope * a_j =
  -4 (second difference) for the first form, with 0 failures. The slope itself is not an
  integer at 1332 of the 5994 sites.

## Mutations

`code/rust/checks/checks_g09/tests/test_discrete_fisher_mutations.rs`, 9 mutants, each fails to compile; 8 of them are
also refuted in the mutant file by concrete integers. The docstring of the test lists the
variants left out because the changed statement is still true.

The same suite holds 6 further mutants (M10 to M15), one for each statement-7 theorem: each fails
to compile, and each is refuted in the mutant file by concrete integers applied to the mutated
theorem. 15 mutants in all. Run with
`OMEGA_TEST_LEAN_MUTATIONS=1 cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_discrete_fisher_mutations`.
