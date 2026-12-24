# What finite divisor checks can decide

**Statement** At height 2 the rival multiplier agrees with the genuine multiplier up to the cutoff and differs at the prime 3. Its prime-only logarithmic sum stays bounded. More generally, even a finite collection of exact divisor-law checks can be passed by a rival whose centered prime sum has linear drift.

**Holds On (Terms)** The arithmetic control uses the ordinary real logarithm and integer prime powers. The two Lean modules use natural numbers, rational scalars and a pair of rationals for a character-table example. The gate has a separate two-edge binary carrier.

**Discharges / Extends** The supplied adversarial construction now has a kernel-checked finite envelope at height 2. The argument for arbitrary finite divisor probes below is in ordinary mathematics.

**Counterexamples / Excluded Scope** The genuine Dirichlet-character remainder and its implication for zeros remain open on this independent route.

**Lean / Rust / Receipt Pointers** [Finite envelope](RivalWitness.lean) · [Formal sign and character controls](SignedStep.lean) · [Search DAG](rival_dag.json) · [Gate input](rival_work.json) · [Gate proposal](rival_proposal.json)

## The finite envelope and the actual sum

Write $a_H(p)=1$ for $p\le H$ and $a_H(p)=2^{-p}$ otherwise. At $H=2$ and real $x\ge2$ let $N=\lfloor x\rfloor$. The actual prime sum obeys
$$
0\le\widetilde\theta_2(x)=\log 2+\sum_{2<p\le N}2^{-p}\log p
<2+\sum_{2<p\le N}p2^{-p}<3.
$$
The strict first comparison uses $\log p<p$. For the second, the numerator of the selected tail with denominator $2^N$ is initially zero at $N=2$. Each step doubles it and adds $n$ if the new index $n$ is selected. For every Boolean selector, Lean proves that its numerator plus $N+2$ is at most $2^N$. Selecting the primes gives the displayed inequality. The bound applies at each real cutoff because the sum depends only on its floor.

At cutoff 8 the selected numerator **including the head bound** is $662$ at denominator $256$, or $331/128$. The actual sum is $\log 2+(\log 3)/8+(\log 5)/32+(\log 7)/128$. The printed $-5$ is $3-8$. With the center $x-1$ used by the GRH mission, the actual discrepancy at 8 is strictly below $331/128-7=-565/128$. The output fields `law_left` and `law_right` instantiate a formal rational input at 3. The prime-3 theorem works for every nonzero rational input.

## What another prime check could establish

countermodel: Given a finite audit of cutoffs and divisor identities, take $H$ at least 2 and at least every integer or cutoff tested. Define $\widetilde\Lambda_H(p^j)=a_H(p)\log p$ for $j\ge1$, and zero elsewhere. Every divisor of each audited integer lies below or at $H$. All audited weights, prefixes and divisor sums therefore agree with the genuine ones. The first prime beyond $H$ has a different multiplier. Beyond $H$, the entire prime tail is bounded by $\sum_{n>H}n2^{-n}$, so $\widetilde\theta_H(x)-(x-1)=-x+O_H(1)$.

obstructs: Prefix agreement, support, positivity, the pointwise ceiling, additivity, and any fixed finite list of divisor-law checks together cannot imply the square-root bound for all sequences satisfying those reports. The real von Mangoldt sequence additionally satisfies the divisor law at every integer. The hard inference is extracting a quantitative bound from genuine arithmetic.

## Which calculations reached the remainder?

The two rational polynomial expansions and the inequality $-w\le w$ for $w\ge0$ contain no sum over a growing range. The mod-5 calculations evaluate two character-table products. The mod-4 example sets the even term to zero at the integer 2. These are checks of signs and local factors. The submitted modules prove no estimate for the genuine signed remainder at any unbounded range of cutoffs.

For a concrete first open case, take modulus one, $J=\lfloor\sqrt x\rfloor$, $K=\lfloor x/(J+1)\rfloor$, $M(y)=\sum_{d\le y}\mu(d)$ and $g(y)=y\log y-y+1$. The remainder after the supplied hyperbola split is
$$
R_1(x)=\sum_{k\le K}\log k\,[M(x/k)-M(J)]
+\sum_{d\le J}\mu(d)g(x/d)-(x-1).
$$
The next operation is to derive a bound for these signed terms **together**, keeping the centering contribution, over an unbounded range of $x$. State the saving and its uniformity at the first inequality. Rechecking the multiplier at 3 reproduces `exact_law_fails_at_three`. The full target requires, for each $q\ge1$ and each $\varepsilon>0$, a finite $C_{q,\varepsilon}$ bounding $|R_\chi(x)|/x^{1/2+\varepsilon}$ for all characters modulo $q$ and all real $x\ge2$, followed by the analytic implication for their zeros.

## Replay scope

With the pinned Lean toolchain, run `lean -DwarningAsError=true RivalWitness.lean` and `lean -DwarningAsError=true SignedStep.lean` here. The modules print theorem dependencies. Run `dda_gate verify --work-packet rival_work.json --proposal rival_proposal.json` for the binary packet. It checks one residual projection and returns `Pass / OpenObstruction` with promotion disabled.

The [submitted tape](rival_ddc_trace.jsonl) is historical evidence. Its two refusal rows change state, its final projection follows a refusal without a restart, and it omits the Woland opening sequence. The `C1` label records a sibling calculation. The tape supplies no cochain lift. Its single-operation gate receipt does not certify the five-row history or its analytic prose.
