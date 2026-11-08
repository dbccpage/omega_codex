# The claimed proof of the Aaronson–Ambainis conjecture, checked

D. Turturean, *A proof of the Aaronson–Ambainis conjecture*, 6 November 2026, with a Lean 4 formalization (repository `physical-superintelligence/aaronson-ambainis`, commit `2a6ceaef`). The paper states that its proof was produced with AI models and that the author reviewed it and takes responsibility for it.

**Verdict in one paragraph.** We checked each place where a claim like this usually goes wrong, and found no problem. The Lean statement is the conjecture as Aaronson and Ambainis printed it, not a weaker variant. The Lean source has no unfinished proof, no new axiom and no way around the kernel. We built it ourselves from source, and the main theorem rests only on the three standard axioms that every Mathlib proof uses. Every step of the argument that a computer can test on small cubes holds, and two of them hold with equality, so the tests are sharp enough to catch a false step. The argument does not run into any known obstruction; it replaces the one step of an earlier plan that was known to be false with a different, true statement. On this evidence the result holds. What remains open is ordinary: expert reading of the paper, which is under way, and better exponents.

Each claim below carries a tag saying what it rests on.

- **Witnessed**: we ran it or read it ourselves, and the record is in this folder (`8_checks.py`, `8_proofs.lean`, or a quoted line).
- **Derived**: follows by a short argument given here.
- **Supplied**: stated by the authors or by others, and not checked by us.

Agreement between reviewers counts for nothing here. A claim stands on its record.

## 1. What was conjectured

Take a real polynomial $p$ in $N$ variables, of degree at most $d$, with $0 \le p(X) \le 1$ at every 0/1 input $X$. Let its variance over uniform random inputs be at least $\varepsilon$. The *influence* of variable $i$ is the average of $(p(X) - p(X^i))^2$, where $X^i$ is $X$ with bit $i$ flipped. The conjecture says: some variable has influence at least $(\varepsilon/d)^{C}$ for an absolute constant $C$.

Why it matters. The acceptance probability of a quantum algorithm that makes $T$ queries is such a polynomial, of degree at most $2T$. If the conjecture holds, a classical algorithm can query the most influential bit, fix it, and repeat, and so imitate the quantum algorithm on most inputs with polynomially many queries. In plain terms: large quantum speedups in the query model need a promise on the inputs. They cannot happen on almost all inputs. (Supplied: Aaronson and Ambainis, *Theory of Computing* 10 (2014), Theorem 3.3; the reduction is theirs and is not new here.)

What was known. For 0/1-valued functions the conjecture was already known (through O'Donnell–Saks–Schramm–Servedio and Nisan–Szegedy). For bounded real polynomials the best bounds lost a factor exponential in $d$. Special classes were done. A 2019 attempt was withdrawn. (Supplied: the paper's Section 1.4 and the references there; consistent with what we know of the literature.)

## 2. Is the Lean statement the real conjecture?

This is the first place a formal "proof" usually goes wrong: a statement that looks right but says less.

**Yes, it is the real conjecture.** (Witnessed: `Conjecture.lean`, read line by line; `8_proofs.lean` checks that the proved theorem has exactly this type.)

- The polynomial is any `MvPolynomial (Fin N) ℝ` of total degree at most `d`. Any $N$, any $d$.
- The bound $0 \le p \le 1$ is required only on 0/1 inputs, as in the conjecture.
- Variance and influence are written out as finite sums over all $2^N$ inputs, with the bit flip as `Function.update X i (!X i)`. They are the printed definitions, not lookalikes.
- The conclusion gives the concrete constant $C = 7$: some $i$ has influence at least $(\varepsilon/d)^7$.
- The file imports only Mathlib and defines nothing of its own, so no project definition can quietly change the meaning.

Three edge cases, each harmless. (Derived.) If $d = 0$, Lean reads $\varepsilon/0$ as $0$ and the bound as $0$, but a degree-0 polynomial is constant and has variance $0 < \varepsilon$, so the case never fires. If $N = 0$, there is no variable to name, but the variance is again $0$. "Degree $d$" is read as "degree at most $d$", which is equivalent here because $(\varepsilon/d)^7$ decreases in $d$.

**Not vacuous.** A false-looking theorem can be "proved" if its hypotheses can never hold. `8_proofs.lean` applies the theorem to $p = X_0$ on one variable ($d = 1$, variance $1/4$) and gets a concrete conclusion, so the hypotheses can be met. (Witnessed: `8_proofs.lean`, theorem `dictator_check`, proved on our build with no `sorry`.)

## 3. The argument in plain terms

The proof has six links. The first three are about 0/1 functions. The fourth is about bounded polynomials. The last two are about any real function.

The key notion is a **row** (also called a fractional certificate). At a point $x$, a row is a list of non-negative weights, one per coordinate, such that flipping any set $S$ of coordinates changes the function by at most the total weight on $S$. A row is a price list: it says how much each coordinate is allowed to matter at $x$. Its **cost** is the sum of the weights.

1. **A bijection on the 1-set** (Section 3). For a 0/1 function $g$, let $O$ be the set where $g = 1$. At each point of $O$ pick a "wing": coordinates you can flip in any combination without leaving $O$. Then there is a shuffle of $O$ that moves every point off its whole wing, and keeps each coordinate $j$ fixed at most $b_j$ times, where $b_j$ counts the edges in direction $j$ along which $g$ changes. The proof reads the shuffle off a non-zero lowest-degree term of a determinant. Without the counting condition this is Reimer's Butterfly Lemma, the tool behind his 2000 proof of the van den Berg–Kesten conjecture. (Supplied: the proof. Witnessed: `8_checks.py` finds such a shuffle on all 256 functions of 3 variables, for 1,020 wing choices, and on 102 random functions of 4 variables. If $b_j$ is halved, a counterexample appears at once, so the check can fail.)
2. **Antipodal pairs** (Section 4). The shuffle turns into an inequality between rows at a point and at its opposite corner.
3. **All pairs** (Section 5). Every pair (one point where $g = 1$, one where $g = 0$) is an opposite-corner pair in exactly one subcube. Summing link 2 over subcubes gives an inequality over all such pairs. (Witnessed: 233 random cases; the worst case is equality, and making the bound 5% stricter makes the check fail.)
4. **The row bound** (Section 6). A function with values in $[-1, 1]$ and degree $d$ has, at every point, a row of cost at most $\pi^2 d^2$. This is a known result of Agarwal and Ben-David, reproved here with a constant twice as large, by Markov's inequality for polynomials, Chebyshev polynomials and linear-programming duality. (Supplied: the proof. Witnessed: on random bounded polynomials of up to 5 variables the least row cost found by linear programming is at most $0.21\,\pi^2 d^2$. Section 9.4's example shows that the best constant is at least 2: the cost tends to $2d^2$, checked.)
5. **Integrate over levels** (Section 7). For a real function $f$ and a level $t$, the 0/1 function "is $f > t$?" inherits rows from $f$ (divide by the distance from $f(x)$ to $t$). Apply link 3 at every level and integrate over $t$. The left side becomes a sum of cubed differences, the right side the average absolute change of $f$ along each coordinate. A median then gives some coordinate $j$ with $E|f(x) - f(x^j)| \ge \mathrm{Var}(f)^{3/2}/(6K^2)$, where $K$ bounds the row costs. (Witnessed: the third-moment inequality on 180 random functions at every level, worst ratio 0.17.)
6. **Average out the weak coordinates** (Section 8). Coordinates whose squared influence is small compared with their absolute change are averaged away. This keeps 3/5 of the variance and does not raise any row cost, so link 5 applied to what is left points at a coordinate that was not averaged away, and that coordinate has large influence. (Witnessed: Theorem 1.4 on 165 random functions.)

With $K = \pi^2 d^2$ and total absolute change at most $4d^2$, link 6 gives the main theorem: some coordinate has influence at least $\frac{\sqrt{15}}{500\pi^4}\,\mathrm{Var}(f)^{5/2}/d^6$ on $\{-1,1\}^n$. In the original 0/1 form this is at least $(\varepsilon/d)^7$. (Witnessed: the change of variables multiplies the constant by $4^{5/2}$, and $(v/d)^7$ stays below the bound for all $v \le 1/4$, $d \ge 1$; `corollary_and_query_arithmetic`.)

## 4. The Lean development

| What | Result | Tag |
|---|---|---|
| Size | 84 library files, about 9,600 lines | Witnessed |
| `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `set_option`, macros, `#eval`, `run_cmd` in the library | none. The only `sorry`s are four in the comparator challenge file, which no library file imports. | Witnessed (our search of the source) |
| Imports | Mathlib v4.33.0 and the project's own files only | Witnessed |
| Our build | succeeds: Lean 4.33.0 and Mathlib v4.33.0 built from source on a clean checkout, 8,790 jobs, no warning about `sorry` | Witnessed |
| `#print axioms` on the three unconditional theorems | `propext`, `Classical.choice`, `Quot.sound` only; no `sorryAx`, no project axiom | Witnessed (`8_proofs.lean`) |
| Second kernel (lean4lean), comparator, nanoda | accepted, per the authors | Supplied |

What a clean build and axiom list mean. They mean the Lean kernel accepted a proof of the statement in Section 2 from the three standard axioms of Mathlib. They do not check the paper's prose. They do not need to: if the statement is the conjecture and the kernel accepts the proof, the conjecture is proved, whatever the prose says. The remaining trust is in the Lean kernel and in reading `Conjecture.lean` correctly, which is why Section 2 comes first.

## 5. Known obstructions

We asked whether any known result stands in the way of the argument.

- **Is the bound too strong to be true?** No. The known lower examples need the exponent of the variance to be at least 2 (the average of $n$ bits: variance $1/n$, every influence $1/n^2$), and the bound must depend on $d$ (majority: variance 1, every influence below $1/\sqrt{n}$). The claimed $\mathrm{Var}^{5/2}/d^6$ respects both. (Witnessed: `lower_bound_examples`.)
- **Does it lean on a false step?** The closest earlier plan, Lovett and Zhang (ITCS 2023), reduced the conjecture to an inequality about two sets with no influential variable (their Conjecture 37). The paper shows that inequality is false as stated, using the tribes function. We confirmed the tribes distance $1/w$ for width 2. The new proof does not use Conjecture 37. It uses the all-pairs inequality of link 3 instead, at every level at once. (Witnessed: `tribes_distance_one_over_w`. Supplied: that the tribes influences are small in Lovett–Zhang's sense.)
- **Does it prove too much?** A proof whose lemmas also gave a statement known to be false would be suspect. Restricted to 0/1 functions, the two-sided inequality gives a bound that the paper compares with O'Donnell–Saks–Schramm–Servedio in its Section 9.1: weaker in one direction, implied by it in the other. We found no consequence that contradicts a known result. (Supplied for the comparison; our search for a contradiction is a reading, not a proof.)
- **Is the method plausible?** Yes. Fractional certificates, the Agarwal–Ben-David row bound and Reimer's butterfly lemma are established tools. The new idea is the all-pairs inequality, and it is the part we tested hardest.

## 6. What we could not check, and what would change our mind

- We did not check the prose proofs of Sections 3 and 6 line by line. We rely on the Lean kernel for them.
- The expert endorsement in the paper's acknowledgements (a Stanford group writing a shorter exposition) is reported by the author and by news pages. We have not seen it in the experts' own words. (Supplied.)
- Our numeric tests cover up to 5 variables. A failure of a link at large $n$ would not be caught by them, but it would be caught by the kernel.

What would change our verdict: the build failing on a clean checkout; `#print axioms` showing `sorryAx` or a project axiom; or a reading of `Conjecture.lean` under which it says less than the conjecture. We found none of these.

## 7. Bottom line

The claim is strong and so is the evidence. The statement is right, the formal proof is complete, the argument avoids the known dead end, and every link we could test holds, two of them with equality. On the evidence, it stands.

The author made this check easy. The repository states the theorem in a separate file that imports only Mathlib, ships an axiom report, and includes deliberately wrong solutions to show that its checker rejects them. Our work here only repeats those checks independently and adds small tests of each step. Any mistake in this write-up is ours, and we would be glad to hear of it.
