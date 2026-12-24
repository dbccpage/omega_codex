# DER-16216: An exact domain with compatible primitive dyadic roots

- **Statement** Starting in the five-element field, adjoining successive square roots of an anisotropic parameter doubles the order at each stage. The constructive direct limit of the injective extensions is one commutative scalar domain and satisfies the PrimitiveRoot and DyadicRoots interfaces of DER-176 at every level. The Rust census checks the five residues on all 25 products and all 25 anisotropy pairs, embed of those residues, all 25 stage-1 elements on all 625 products, all 625 norm pairs, all 625 anisotropy pairs, and all 15625 triples, the 625-element stage-2 carrier and its embed of those 25 elements without scanning stage-2 products, and zeta for n from 0 through 4 at orders 1, 2, 4, 8, and 16; carrier orders 5, 25, and 625 square and do not double, 4 is not 1, and the census does not claim the direct limit or PrimitiveRoot at every level.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** OWE-49 is the historical obligation extended on its stated terms by the Lean module. This note records the finite census. It does not replace `exact_tower` or `primitive`. It does not claim every level.
- **Counterexamples / Excluded Scope** countermodel: the parameter 1, since \(1\cdot 1=1\cdot(1\cdot 1)\). obstructs: reading every residue as anisotropic. countermodel: a stage-3 element, carrier \(625\cdot 625=390625\). obstructs: reading the census as every stage. countermodel: reading the carrier orders \(5\), \(25\), \(625\) as doubling. obstructs: confusing the carrier order with the primitive-root orders \(1, 2, 4, 8, 16\). countermodel: identifying \(4\) with \(1\) in the five-element field. obstructs: collapsing order 2 into order 1. countermodel: the direct limit, `Tail`, and the quotient. obstructs: reading a stage check as `NoZeroDivisors` of the limit or as `PrimitiveRoot` at every \(n\). countermodel: `domain_step` or `anis_step` at a stage past the 25-element carrier. obstructs: reading the stage-1 scan as every later stage.
- **Lean / Rust / Receipt Pointers** [Lean](../../../fm/lean/Math/FiniteToContinuum/DyadicTower.lean) · [imported interface](../../../fm/lean/Math/FiniteToContinuum/DyadicCharacterStabilization.lean) · [Rust census](../../../code/rust/math/information_theory/succession/dyadic_tower.rs) · [test target](../../../code/rust/tests/spine/succession.rs) · [receipt](obligation_derivations/evidence/DyadicTower.json)

## Source, assumptions, result, checks, unresolved

The source is `../../../fm/lean/Math/FiniteToContinuum/DyadicTower.lean`, which imports `FiniteToContinuum.DyadicCharacterStabilization`. The receipt allows only `propext` and `Quot.sound`. The census assumes the `Quad` operations written in that file and exact residues modulo 5. The intended result is the finite census in the statement, not a second proof of the limit. The check is the Rust test target above. Unresolved here, and left in Lean: the direct limit, `Tail`, the quotient, `NoZeroDivisors` of the limit, `domain_step` and `anis_step` beyond the checked stage, and `PrimitiveRoot` at every \(n\).

## Census

Stage 0 is the five residues \(0,1,2,3,4\), with sum and product reduced modulo 5. It is a domain on all \(5\cdot 5=25\) products: a product is zero only when a factor is zero. The parameter \(2\) is anisotropic on all \(25\) pairs: \(a\cdot a=2\cdot(b\cdot b)\) forces \(a=b=0\). And \(2\cdot 2=4\), while \(4+1=0\), so \(4=-1\). Both \(2\) and \(1\) are nonzero. The parameter \(1\) is not anisotropic, because \(1\cdot 1=1\cdot(1\cdot 1)\) with witness \((1,1)\).

An element of the next stage is a pair. Addition is componentwise. Multiplication by a parameter \(u\) is

\[
(a,b)\cdot(c,d)=(a\cdot c+u\cdot b\cdot d,\ a\cdot d+b\cdot c).
\]

The embed of a lower element \(x\) is \((x,0)\), the root is \((0,1)\), and the norm is \(a\cdot a-u\cdot(b\cdot b)\). On stage 1 the parameter is \(u=2\). The carrier has \(5\cdot 5=25\) elements. Embed preserves \(0\), \(1\), addition, negation, and multiplication, and it is injective on all five residues. The root squares to the embed of \(2\). The norm is multiplicative on all \(625\) pairs. The stage is a domain on all \(625\) products. The new root is anisotropic on all \(625\) pairs of stage-1 elements. On all \(25\cdot 25\cdot 25=15625\) triples, addition and multiplication are associative and commutative, and both distributive laws hold.

Stage 2 is the set of pairs of stage-1 elements. Its carrier order is \(25\cdot 25=625\). Embed of each of those \(25\) elements preserves \(0\) and \(1\) and is injective, and the stage-2 root squares to the embed of the stage-1 parameter \((0,1)\). The census does not scan a stage-2 product, and it does not scan a stage-2 triple. It does not build stage 3. That carrier would have \(625\cdot 625=390625\) elements.

The carrier orders are \(5\), \(25\), and \(625\). The passage is

\[
5\cdot 5=25,\qquad 25\cdot 25=625.
\]

Neither step equals a doubling: \(25\neq 10\) and \(625\neq 50\). The order that doubles is the primitive-root order.

Zeta is checked only for \(n\) from 0 through 4. Zeta 0 is the residue \(1\), of order \(1\). Zeta 1 is the residue \(4\), of order \(2\). Zeta 2 is the residue \(2\), of order \(4\). Zeta 3 is \((0,1)\) in the 25-element stage, of order \(8\). Zeta 4 is the root in the 625-element stage, of order \(16\). These orders are \(1,2,4,8,16\). Each is twice the one before it. For each of them, every positive power through the order equals one only at the order. That is \(1+2+4+8+16=31\) powers. The next double, \(32\), is not a checked level.

The square relation is the stage form of `compatible`, not an equality inside the limit. For \(n=0\) and \(n=1\) both values are residues, and zeta \((n+1)\) squared equals zeta \(n\): \(4\cdot 4=1\) and \(2\cdot 2=4\). For \(n=2\) and \(n=3\) the square equals the embed of zeta \(n\). The residue \(4\) is not the residue \(1\), so order \(2\) is not order \(1\). The limit map `inc` is not evaluated.

`PrimitiveRoot` in the imported interface asks for a positive order, a power at that order equal to one, and no smaller positive exponent equal to one. The five checked levels meet that shape. `DyadicRoots` asks for it at every \(n\). This census stops at \(n=4\).

The receipt `DyadicTower.json` records Lean 4.33.0. It allows `propext` and `Quot.sound`. This note does not add a theorem. The claim at every level remains the Lean proof.

## Atlas summary

Source: [der_16216_dyadic_tower.md](atlas_summaries/der_16216_dyadic_tower.md).

The Lean module `FiniteToContinuum.DyadicTower` is unchanged, and so is `FiniteToContinuum.DyadicCharacterStabilization`. Starting from the five-element field, the carrier of each checked quadratic stage is the set of pairs from the stage before it. That carrier order squares. The order that doubles is the order of zeta. The receipt allows only `propext` and `Quot.sound`. This census does not claim the direct limit, and it does not claim `PrimitiveRoot` at every level.

The Rust census is `code/rust/math/information_theory/succession/dyadic_tower.rs`, compiled by the existing test target `code/rust/tests/spine/succession.rs`. Residues stay integers modulo 5. No floating value is formed.

- Task: check the domain law, anisotropy of the parameter 2, the square `2 * 2 = 4 = -1`, embed into the 25-element stage, the norm, the domain law and anisotropy of the new root there, the ring laws on that stage, the 625-element carrier and its embed and root square, and the orders of zeta for `n` from 0 through 4. Comparison class: residues modulo 5. Stage 0 is all 5 residues. Stage 1 is all 25 pairs. Stage 2 is those pairs of pairs, 625 elements, and is not a product table. Zeta levels are 0 through 4 only. Cost: 25 stage-0 products, 25 anisotropy pairs, 5 negations, 25 embed pairs, 625 stage-1 products, 625 norm pairs, 625 anisotropy pairs, 15625 triples, 625 stage-2 elements with no product scan, 25 embedded predecessors, and 31 positive zeta powers. A sixth residue is not a row. A stage-3 element, whose carrier would have 390625 elements, is not a row.

On this class the carrier orders are 5, 25, and 625. Each is the square of the one before it, and neither step is a doubling. Zeta at levels 0 through 4 has orders 1, 2, 4, 8, and 16. Each positive power through that order equals one only at the order, and zeta at the next level squares to the current one for levels 0 through 3, after embed when the two values sit in different stages. Zeta 3 is `(0, 1)` in the 25-element stage. Zeta 4 is the root in the 625-element stage. The residue 4 is not the residue 1, so the order-2 value is not the order-1 value. The parameter 1 is not anisotropic: `1 * 1 = 1 * (1 * 1)`.

The dossier is `dag/derivations/08_spine/der_16216_dyadic_tower.md`. The Lean receipt is `dag/derivations/08_spine/obligation_derivations/evidence/DyadicTower.json`. The direct limit, `Tail`, the quotient, `NoZeroDivisors` of the limit, `domain_step` and `anis_step` beyond the checked stage, and `PrimitiveRoot` at every `n` stay the Lean proof.
