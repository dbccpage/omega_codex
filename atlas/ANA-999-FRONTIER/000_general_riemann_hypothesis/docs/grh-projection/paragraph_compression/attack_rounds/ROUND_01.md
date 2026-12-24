# Round 1

Attack on the still-open bound \(\bigl|\sum_{n\le x}\Lambda(n)\chi_4(n)\bigr|\le C_\varepsilon x^{1/2+\varepsilon}\). \(\Lambda(p^k)=\log p\), and \(\Lambda\) is \(0\) off prime powers. \(\chi_4\) is \(0\) on evens, \(+1\) on \(n\equiv 1\pmod 4\), and \(-1\) on \(n\equiv 3\pmod 4\).

This round checks five exact coefficients of \(S(x)=\sum_{n\le x}\chi_4(n)\Lambda(n)=\sum_p c_p\log p\) at height \(200\), past \(100\). A finite vector is not that bound.

## Attackers

Twelve attackers. Roles: proposer, evaluator, falsifier, authorizer.

| id | role | attack |
| --- | --- | --- |
| `01a24d6d-e4c7-72d3-8162-000cd943e3ec` | proposer | Higher powers through \(200\) and the coefficients \(c_3,c_5,c_7,c_{11},c_{13}\). |
| `01a24d6d-e4c7-72d3-8162-0015a1a26ad7` | falsifier | Triangle inequality erases the signs of \(\pm\log p\). The odd-count majorant at \(200\) sits above \(\sqrt{200}\). |
| `01a24d6d-e4c7-72d3-8162-0027b4ddb214` | falsifier | Primes-only sign sum is not the prime-power sign sum. The gap at \(200\) is \(6\). |
| `01a24d6d-e4c7-72d3-8162-003ae1acafee` | falsifier | The vector does not move \(\sigma=3/4\). \(D(3/4,1/2)=1/16\). |
| `01a24d6d-e4c7-72d3-8162-0043326971ed` | falsifier | `no_uniform_positive_gap`: no \(\varepsilon>0\) bounds \(D(\sigma,1/2)\) from below for every rational \(\sigma>1/2\). |
| `01a24d6d-e4c8-73d2-81ca-55282c990ecc` | evaluator | Shipped functions `chi4_coeff_of` and `chi4_coeff_sum` return sign totals. They do not quantify the bound. |
| `01a24d6d-e4c8-73d2-81ca-553db4ce395b` | proposer | Square bias: an odd square is \(1\pmod 4\), so \(\chi_4(p^2)=+1\). |
| `01a24d6d-e4c8-73d2-81ca-5548f22b5ac0` | proposer | \(c_3(30)=-1\), \(c_3(100)=0\), \(c_3(200)=0\), because \(243=3^5>200\). |
| `01a24d6d-e4c8-73d2-81ca-555596082af1` | authorizer | Names the next calculation and refuses the bound. |
| `01a24d6d-e4c8-73d2-81ca-5560e9f08a00` | evaluator | Residue counts of primes modulo \(4\) are a sign shadow, not a log-weighted bound. |
| `01a24d6d-e4c8-73d2-81ca-557e043535b4` | falsifier | The explicit formula still needs every zero. One finite vector does not exclude a zero of real part \(3/4\). |
| `01a24d6d-e4c8-73d2-81ca-5580dc67e751` | evaluator | The trivial majorant \(\sum\log p\) over odd prime powers already exceeds \(x^{1/2}\). |

## Checked fact

The shipped functions in `chi4_lambda_sum.rs` are `chi4_coeff_of`, `chi4_coeff_sum`, `chi4_on_prime_powers`, `odd_prime_power_count`, and `chi4_prime_sum_to`. The test `coeff_vector_at_two_hundred` calls them from their real start and requires

\[
x=200,\quad \mathrm{signed}=3,\quad \mathrm{count}=53,\quad c_3=0,\quad c_5=3,\quad c_7=0,\quad c_{11}=0,\quad c_{13}=2,
\]

\[
\mathrm{coeffSum}=3,\quad \mathrm{primeSum}=-3,\quad \mathrm{gap}=6,
\]

together with \(53^2=2809>200\), and \(c_3(30)\neq c_3(100)\). The coefficient sum equals the prime-power sign sum. The gap is that sign sum minus the primes-only sign sum: \(3-(-3)=6\).

The same distinguished coefficients are the hand count: \(c_2=0\) because every power of \(2\) is even; \(c_3=0\) from \(\chi_4\) on \(3,9,27,81\); \(c_5=3\) from \(5,25,125\); \(c_7=0\) from \(7,49\); \(c_{11}=0\) from \(11,121\); \(c_{13}=2\) from \(13,169\). For each prime \(p\) with \(17\le p\le 200\), \(p^2>200\), so \(c_p=\chi_4(p)\). The eight odd higher powers \(9,25,27,49,81,121,125,169\) contribute \(+1+1-1+1+1+1+1+1=6\), which is the gap.

Lean `decide` at height \(100\) already exceeded the recursion depth. Height \(200\) is not forced through with `sorry` or `sorryAx`. This identity stays on the shipped Rust path.

## Missing implication

For every integer \(q\ge 1\), every character \(\chi\) modulo \(q\), and every real \(\beta,t\), if \(0<\beta<1\) and \(L(\beta+it,\chi)=0\), then \(Z(D(\beta,1/2))\). That implication is absent. A coefficient vector for \(\chi_4\) alone is not the strip for every character.

## Countermodel

In the rational displacement model, \(D(3/4,1/2)=1/16\), so \(Z(D(3/4,1/2))\) fails there. The model supplies no zero of a Dirichlet \(L\)-function.

## Authorizer

The one next calculation is the same coefficient vector at height 400, as integer coefficients of \(\log p\), checked by the shipped Rust functions, not by a float.

the bound is refused
