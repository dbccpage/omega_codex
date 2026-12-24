# The unweighted prime-power sum for χ₄

**Statement** For every natural cutoff $x$, the absolute value of the unweighted $\chi_4$ sum over prime powers up to $x$ is at most the number of odd prime powers up to $x$. At $x=30$ the signed sum is $0$ and the count is $12$.

**Holds On (Terms)** Both sums include each integer $p^k\le x$ once, for primes $p$ and integers $k\ge1$. The character is $0$ on even inputs, $+1$ on $1\bmod4$ and $-1$ on $3\bmod4$. Lean uses natural-number cutoffs. The standalone Rust replay accepts `u32` cutoffs.

**Discharges / Extends** `signed_within_majorant` proves the bound by induction. An even prime power contributes zero. An odd prime power contributes one to the count and a term of absolute value one to the sum. The integer triangle inequality gives the induction step. `prime_power_checkpoints` checks the counts and sums at the displayed cutoffs together with `chi4_prime_sum_to_twenty`.

**Counterexamples / Excluded Scope** The target estimate for the logarithmically weighted sum remains open on this route. A comparison at a single cutoff only tests the specified threshold at that cutoff.

**Lean / Rust / Receipt Pointers** [Lean proofs](DirichletC0.lean) · [Rust replay and tests](chi4_lambda_sum.rs) · [Dirichlet strip review](DIRICHLET_STRIP_DEBATE.md)

countermodel: Through $20$ the prime-only sum is $-1$. The extra odd prime power $9$ contributes $+1$, giving a prime-power sum of $0$.

obstructs: Substituting the prime-only sum for the prime-power sum changes the observable even before introducing weights.

## Exact values

| Cutoff $x$ | Observable | Value |
| --- | --- | ---: |
| 20 | Sum of $\chi_4(p)$ over primes $p\le x$ | $-1$ |
| 20 | Sum of $\chi_4(p^k)$ over prime powers $p^k\le x$ | $0$ |
| 30 | Same prime-power sum | $0$ |
| 30 | Number of odd prime powers | $12$ |

At $30$ the positive terms occur at $5,9,13,17,25,29$ and the negative terms at $3,7,11,19,23,27$. The unit-constant comparison $N(30)\le\sqrt{30}$ fails because $12^2=144>30$. This calculation gives no restriction on the constant or starting cutoff of an asymptotic estimate.

## Open weighted estimate

For this character, the analytic task is to prove that for every $\varepsilon>0$ there are $C_\varepsilon>0$ and $x_\varepsilon$ such that for every real $x\ge x_\varepsilon$,

\[
\left|\sum_{p^k\le x}(\log p)\,\chi_4(p^k)\right|
=\left|\sum_{n\le x}\Lambda(n)\chi_4(n)\right|
\le C_\varepsilon x^{1/2+\varepsilon}.
\]

The factor $\log p$ is positive. Cancellation must come from the signs of the character terms. The full Dirichlet strip implication also ranges over other characters.

## Ten refused rounds

The weighted estimate above is still open. Ten rounds in `attack_rounds/` check selected exact integer coefficients in $\sum_p c_p\log p$ and refuse the estimate at the end of each round. The new identity past height $100$ is the coefficient vector at $200$: signed count $3$, odd count $53$, $c_3=0$, $c_5=3$, $c_7=0$, $c_{11}=0$, $c_{13}=2$, primes-only sum $-3$, gap $6$, with $53^2>200$. Later rounds move one finite coefficient or one higher-power gap at the height named by the previous authorizer. The rational displacement example $\sigma=3/4$ gives $1/16$. It only tests the displacement formula. The link from an actual Dirichlet zero to that formula remains open. `CLAIM-RH` stays open.

## Replay

Run in this directory with the pinned Lean 4.33.0 toolchain and Rust. The commands check the proofs, run the Rust tests and compare the two reports.

```sh
set -eu
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
lean -DwarningAsError=true DirichletC0.lean > "$out/lean.log"
rustc --edition=2021 -D warnings --test chi4_lambda_sum.rs -o "$out/tests"
"$out/tests"
rustc --edition=2021 -D warnings chi4_lambda_sum.rs -o "$out/report"
report=$("$out/report")
test "$report" = 'signed=0 count=12 primeTo20=-1 powerTo20=0'
grep -Fx "\"$report\"" "$out/lean.log"
```
