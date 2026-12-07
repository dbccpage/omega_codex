# Round 2

Quoted from round 1: "The one next calculation is the same coefficient vector at height 400, as integer coefficients of \(\log p\), checked by the shipped Rust functions, not by a float."

This round attacks that vector and nothing else. The universal bound stays open.

## Attackers

Ten attackers. Roles: proposer, evaluator, falsifier, authorizer.

| id | role | attack |
| --- | --- | --- |
| `01a24d6f-d90f-7f13-931f-667778ccec9f` | proposer | Coefficient vector at height \(400\). |
| `01a24d6f-d90f-7f13-931f-6689ce0cdb75` | falsifier | New higher powers \(243,289,343,361\) sum to \(0\) in \(\chi_4\). The gap stays \(6\). |
| `01a24d6f-d90f-7f13-931f-6692cafd1e1c` | evaluator | Odd prime-power count \(89\), and \(89^2=7921>400\). |
| `01a24d6f-d90f-7f13-931f-66a7290d08b3` | falsifier | One character at one height does not imply every character. |
| `01a24d6f-d90f-7f13-931f-66be07dae8f0` | authorizer | Names the gap at height \(800\) and refuses the bound. |
| `01a24d6f-d90f-7f13-931f-66c1910c728e` | proposer | \(c_5(400)=3\). The next power is \(625=5^4>400\), so \(c_5\) does not move off its value at \(200\). |
| `01a24d6f-d90f-7f13-931f-66d1496f74b2` | falsifier | A float scan of \(\lvert S(x)\rvert/\sqrt{x}\) is not a proof. |
| `01a24d6f-d90f-7f13-931f-66e3fe6869d4` | evaluator | No sorry-free theorem states the universal bound. |
| `01a24d6f-d90f-7f13-931f-66f3774ebae8` | proposer | Squares of odd primes stay \(+1\) under \(\chi_4\). |
| `01a24d6f-d90f-7f13-931f-6709b7272535` | falsifier | A gap of \(6\) is not a uniform positive floor for \(D(\sigma,1/2)\). |

## Checked fact

The shipped test `coeff_vector_at_four_hundred` calls `chi4_on_prime_powers`, `odd_prime_power_count`, `chi4_coeff_of`, `chi4_coeff_sum`, and `chi4_prime_sum_to` and requires

\[
x=400,\quad \mathrm{signed}=3,\quad \mathrm{count}=89,\quad c_3=-1,\quad c_5=3,\quad c_7=-1,\quad c_{11}=0,\quad c_{13}=2,
\]

\[
\mathrm{coeffSum}=3,\quad \mathrm{primeSum}=-3,\quad \mathrm{gap}=6,
\]

with \(89^2>400\), and \(c_3(200)\neq c_3(400)\). The jump in \(c_3\) is the single power \(243=3^5\), where \(\chi_4(243)=-1\). The jump in \(c_7\) is \(343=7^3\), where \(\chi_4(343)=-1\). The four new higher powers \(243,289,343,361\) contribute \(-1+1-1+1=0\), so the gap stays \(6\). The sign sum stays \(3\).

## Missing implication

A zero of \(L(\beta+it,\chi)\) in the strip has not been forced to satisfy \(Z(D(\beta,1/2))\). The vector at \(400\) is one character.

## Countermodel

\(\sigma=3/4\), \(D(3/4,1/2)=1/16\), and \(Z\) fails.

## Authorizer

The one next calculation is the gap (prime-power sign sum minus primes-only sign sum) at height 800.

the bound is refused
