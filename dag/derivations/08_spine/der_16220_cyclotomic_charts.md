# DER-16220: Cyclotomic and real-quadratic chart maps and common readout transport

- **Statement** Integral polynomial charts are commutative rings. Divisibility and unit-exponent substitution give ring maps with root-lifting and modular-inverse terms. A primitive eighth root in a domain yields an exact square root of two. Rational scalar extension and dyadic inclusions are typed. On the common map the descent, certified-answer transport and equality of finite-word emissions specialize to the Galois automorphisms. The complex realization and root lifts are specified in the derivation. The Rust census checks, on integers \(x\) from \(-3\) through \(3\), that `eval` of `power n` equals \(x^n\) for \(n\) from 0 through 8 (63 rows) and that `eval` of `sub` on each such power and on `realGenerator` equals the evaluation of that target at the evaluated substituent, for each integer constant from \(-2\) through \(2\) and for `var` (420 rows); records that at \(x=1\) the value \((1+1^7)^2\) is 4 and not 2; checks that the 17 integer charts of constants from \(-8\) through \(8\) are pairwise distinct at the one integer point 0 (136 pairs); records that modulo 5 the constants 0 and 5 agree, so that injectivity fails; checks on the 25-element product with parameter 2 that \(r=(0,1)\) satisfies \(r^k=1\) for \(k\) from 0 through 16 exactly when 8 divides \(k\), that \(r^4=-1\), and that \((r+r^7)^2\) equals the ring element 2 with 2 nonzero; checks that none of the 5 residues is a primitive eighth root on those exponents; checks that for \(a\in\{1,3,5,7\}\) the element \(r^a\) has that same order-8 pattern on exponents 0 through 16 and that applying the power \(a\) twice returns \(r\), using \(a\cdot a=1+8k\); and checks, without scanning the 625 products, that in the 625-element stage with parameter \(r\) the root \(s=(0,1)\) satisfies \(s^k=1\) for \(k\) from 0 through 16 exactly at \(k=0\) and \(k=16\) and that \((s^a)^2=(s^2)^a\) for those four exponents, while leaving every `CommRing`, every chart, `RationalHost`, `common_readouts`, `galois_readouts`, and every word in Lean.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** The Lean module is the chart calculus on every commutative ring. This note records the finite census. It does not replace `sqrtTwo_relation`, `fourth_of_eighth`, `integerChart_injective`, `galois_inverse`, or `galois_inclusion`. It does not construct `RationalHost`. It does not discharge `common_readouts` or `galois_readouts`.
- **Counterexamples / Excluded Scope** countermodel: the integer 1. \((1+1^7)^2=4\), not \(2\). obstructs: reading `sqrtTwo_relation` at every integer, or reading 1 as a primitive eighth root. countermodel: the constants 0 and 5. Their values at the integer point 0 differ, and their casts modulo 5 agree. obstructs: reading `integerChart_injective` without the characteristic-zero term on the codomain. countermodel: each residue \(0,1,2,3,4\). None has \(x^k=1\) exactly on the multiples of 8 for exponents 0 through 16. obstructs: reading every element of the five-element field as a primitive eighth root. countermodel: the exponent 2. \(2\cdot 2=4\) is not \(1+8k\). obstructs: reading every exponent as a Galois power. countermodel: \(s^8\) in the 625-element stage. The checked window equals 1 at 0 and 16 only, so exponent 8 is not a hit. obstructs: reading the stage-2 root as an eighth root. countermodel: a product scan of the 625-element stage. obstructs: reading the power checks as a full multiplication table. countermodel: `RationalHost`, `common_readouts`, `galois_readouts`, and a word. The census does not construct them. obstructs: reading the census as a quantification over every ring, every chart, or every word.
- **Lean / Rust / Receipt Pointers** [Lean](../../../fm/lean/Math/FiniteToContinuum/CyclotomicCharts.lean) · [Rust census](../../../code/rust/math/information_theory/succession/cyclotomic_charts.rs) · [test target](../../../code/rust/tests/spine/succession.rs) · [receipt](obligation_derivations/evidence/CyclotomicCharts.json) · [sibling product](der_16216_dyadic_tower.md) · [chart note](obligation_derivations/algebra.md)

## Source, assumptions, result, checks, unresolved

The source is `../../../fm/lean/Math/FiniteToContinuum/CyclotomicCharts.lean`. The receipt allows only `propext` and `Quot.sound`. The census assumes the term operations written in that file, exact integer arithmetic, and the DER-16216 product on residues modulo 5. The intended result is the finite census in the statement, not a second proof of the chart ring and not a rational host. The check is the Rust test target above. Unresolved here, and left in Lean: every `CommRing`, every chart, `RationalHost`, `common_readouts`, `galois_readouts`, and every word.

## Census

A term is an integer constant, `var`, `add`, `mul`, or `neg`. On a commutative ring,

\[
\mathrm{eval}(x,\mathrm{int}\,k)=k,\quad \mathrm{eval}(x,\mathrm{var})=x,
\]

and `add`, `mul`, and `neg` are the ring operations. `power 0` is the constant 1, and `power (n+1)` is `power n` times `var`. `realGenerator` is `var` plus `power 7`. Substitution replaces `var` by a term and leaves an integer constant fixed. The Lean identity is \(\mathrm{eval}(x,\mathrm{sub}(p,q))=\mathrm{eval}(\mathrm{eval}(x,p),q)\).

The census checks that identity, and \(\mathrm{eval}(x,\mathrm{power}\,n)=x^n\), only for \(x\in\{-3,\ldots,3\}\) and \(n\in\{0,\ldots,8\}\). The substituted term is an integer constant from \(-2\) through \(2\), or `var`. The targets are those nine powers and `realGenerator`. That is \(7\cdot 9=63\) power rows and \(7\cdot 6\cdot 10=420\) substitution rows. An integer outside \(-3\) through \(3\) is not a power row. The constant \(3\) is not a substituent. The power \(9\) is not a row.

At \(x=1\),

\[
(1+1^7)^2=2^2=4\neq 2.
\]

The integer 1 is therefore not a witness of `sqrtTwo_relation`. The element 2 in that display is the integer 2, not a float square root.

An integer chart of a constant \(k\) is the term \(\mathrm{int}\,k\). At the one integer point \(0\), its value is \(k\). For the 17 constants from \(-8\) through \(8\), distinct constants have distinct values. That is \(17\cdot 16/2=136\) pairs. In particular the values of 0 and 5 differ. Modulo 5, subtracting 5 once sends both constants to the residue 0, so those casts agree. `integerChart_injective` does not apply to that codomain. The constant 9 is not a chart row.

The 25-element product is the DER-16216 stage-1 product. Its parameter is the residue 2, and

\[
(a,b)\cdot(c,d)=(a c+2\,b d,\ a d+b c),
\]

with the residue operations reduced modulo 5. Let \(r=(0,1)\). The ring element 2 is \(1+1=(2,0)\), and it is not zero. For \(k\) from 0 through 16, \(r^k=1\) exactly when 8 divides \(k\), hence at \(k=0\), \(k=8\), and \(k=16\). Also \(r^4=-1=(4,0)\), and

\[
(r+r^7)^2=(2,0).
\]

These are the window forms of `Roots 8`, `fourth_of_eighth`, and `sqrtTwo_relation` on this one element. They are not those theorems for every domain.

None of the five residues \(0,1,2,3,4\), powered in the five-element field, satisfies the same pattern on exponents 0 through 16. That is \(5\cdot 17=85\) residue powers and 0 eighth roots.

The exponents \(a\in\{1,3,5,7\}\) are the coprime residues modulo 8 in that range. They meet

\[
1\cdot 1=1+8\cdot 0,\quad 3\cdot 3=1+8\cdot 1,\quad 5\cdot 5=1+8\cdot 3,\quad 7\cdot 7=1+8\cdot 6.
\]

For each of them, \((r^a)^k=1\) on the window exactly when 8 divides \(k\), and \((r^a)^a=r\). That is 68 power rows and 4 double applications. The exponent 2 is not in the set: \(2\cdot 2=4\) is not \(1+8k\).

The 625-element stage is the set of pairs of 25-element elements. Its parameter is \(r\), and its product is the same pair formula with that parameter. The census names the carrier as \(25\cdot 25=625\) and does not scan those products. Let \(s=(0,1)\), where 0 and 1 are the zero and one of the 25-element ring. For \(k\) from 0 through 16, \(s^k=1\) exactly at \(k=0\) and \(k=16\). Exponent 8 is not a hit, so \(s\) is not an eighth root on this window. For the same four exponents \(a\),

\[
(s^a)^2=(s^2)^a.
\]

That is the window form of the exponent swap in `galois_inclusion` at \(k=2\), on this one element. An exponent above 16 is not a row.

The receipt `CyclotomicCharts.json` records Lean 4.33.0. It allows `propext` and `Quot.sound`. This note does not add a theorem. Every commutative ring, every chart, `RationalHost`, `common_readouts`, `galois_readouts`, and every word remain outside the census.

## Atlas summary

Source: [der_16220_cyclotomic_charts.md](atlas_summaries/der_16220_cyclotomic_charts.md).

The Lean module `FiniteToContinuum.CyclotomicCharts` is unchanged. A term is an integer constant, `var`, `add`, `mul`, or `neg`. `eval` is the ring operation. `power 0` is 1 and `power (n+1)` is `power n` times `var`. `realGenerator` is `var` plus `power 7`. The receipt allows only `propext` and `Quot.sound`. This census does not build a rational host. The element 2 is the ring element, not a float square root.

The Rust census is `code/rust/math/information_theory/succession/cyclotomic_charts.rs`, compiled by the existing test target `code/rust/tests/spine/succession.rs`.

- Task: on integers \(x\) from \(-3\) through \(3\), check `eval` of `power n` equals \(x^n\) for \(n\) from 0 through 8, and check `eval` of `sub` on each such power and on `realGenerator` when the substituted term is an integer constant from \(-2\) through \(2\) or `var`. Record that at \(x=1\), \((1+1^7)^2=4\), not \(2\). Check that the integer charts of the constants from \(-8\) through \(8\) are injective at the one integer point \(0\). Record that modulo 5 the constants 0 and 5 agree. On the 25-element product from DER-16216, with parameter 2 and \(r=(0,1)\), for exponents \(k\) from 0 through 16 only, check \(r^k=1\) exactly when 8 divides \(k\), check \(r^4=-1\), and check \((r+r^7)^2=2\) with 2 nonzero. Check that none of the 5 residues is a primitive eighth root on that window. For \(a\in\{1,3,5,7\}\), check that \(r^a\) has the same order-8 pattern and that the power \(a\) applied twice returns \(r\), using \(a\cdot a=1+8k\). On the 625-element stage with parameter \(r\), check that \(s=(0,1)\) satisfies \(s^k=1\) for \(k\) from 0 through 16 exactly at \(0\) and \(16\), and that \((s^a)^2=(s^2)^a\) for those four exponents. Do not scan the 625 products. Comparison class: those integers, those powers, those substituents, those constant charts, the five residues, the 25-element product, and exponents 0 through 16. The Galois exponents are only \(1,3,5,7\). The 625-element stage is not a product table. Cost: 63 power rows, 420 substitution rows, 1 square at \(x=1\), 17 constant charts, 136 separated pairs, 1 modulo-5 agreement, 17 powers of \(r\), 1 fourth-power row, 1 square-two row, 85 residue powers, 0 residue eighth roots, 68 Galois power rows, 4 double applications, 17 powers of \(s\), 4 exponent-commutation rows, and 0 stage-2 products.

On this class the power and substitution identities hold, the 17 constant charts are pairwise distinct at the point 0, and the same pair \(0\) and \(5\) collapses modulo 5. The integer 1 is not a primitive eighth root. The element \(r\) is one on the checked window exactly at the multiples of 8, its fourth power is \(-1\), and \((r+r^7)^2\) is the ring element \(1+1\). No residue among \(0,1,2,3,4\) has that order-8 pattern. Each of \(r, r^3, r^5, r^7\) does, and each Galois power applied twice returns \(r\). The stage-2 root \(s\) is 1 at exponents 0 and 16 only, so exponent 8 is not a hit there. The census does not list every ring, every chart, or every word.

The dossier is `dag/derivations/08_spine/der_16220_cyclotomic_charts.md`. The Lean receipt is `dag/derivations/08_spine/obligation_derivations/evidence/CyclotomicCharts.json`. `RationalHost`, `common_readouts`, `galois_readouts`, and the statements quantified over every ring and every chart stay the Lean proof.
