# From repair minima to squared-coordinate readouts: what is provable and what each premise buys

## Strongest conditional statement and scope

**Premises.**
- (P1) F is an ordered field of scalars. Only three consequences are used: "≥ 0" makes sense, x²+y²=0 forces x=y=0, and 4≠0.
- (P2) K = F×F with (a,b)(c,d) = (ac−bd, ad+bc), conj(a,b) = (a,−b), N(a,b) = a²+b², and quarter-turn J(a,b) = (−b,a). Write i = (0,1).
- (P3) The list w₁…wₙ is finite, each wᵢ ≥ 0, and W = Σwᵢ > 0. Put pᵢ = wᵢ/W.

**Conclusions.**
1. **One-coordinate host.** If roots rᵢ (rᵢ² = pᵢ) and norm-one pairs φᵢ are supplied, then zᵢ = rᵢφᵢ satisfies N(zᵢ) = pᵢ and ΣN(zᵢ) = 1. The readout ignores the φᵢ.
2. **Refined host.** If the wᵢ are rational, no root is needed. Take integer weights mᵢ of total N and give sector i exactly mᵢ·N coordinates equal to 1/N. The fibre sum of squares is mᵢ/N = pᵢ.
3. **Update criterion.** On a one-coordinate host the squared readout descends through a linear update M exactly when every row of M has at most one nonzero entry. This is also exactly when the post-update readout is invariant under independent anchors.
4. **Isometries.** The square updates that both descend and preserve the total are exactly permutations with norm-one phases.
5. **Polarization.** A capacity built from separately (or jointly) attained minima has a conjugate pairing recovered from the four-return orbit. It is invariant under a common anchor and not under independent anchors.
6. **Composition.** Masses from jointly attained weighted minima add across siblings and multiply along nesting and matched products.

**Scope.** Finite lists and exact arithmetic only. Nothing here selects the field, the pair structure, the exponent 2, or any dynamics; each enters only through a named extra premise (ledger below).

**Readings I fixed, since the terms were not defined.**
- A charge is qᵢ = Σₑ πₑκᵢₑ with integer prices and circulations; only integrality is used. The phase is φᵢ = u^{qᵢ} for one supplied norm-one pair u, with negative powers via conj.
- "Shared-root family" means all sectors' repairs range over one common repair set R.

## 1. Commuting diagram through explicit functions

- nrm(w)ᵢ = wᵢ/W.
- lift(p; r, φ)ᵢ = rᵢφᵢ ∈ K.
- sq(z)ᵢ = N(zᵢ).
- E = {(i,k) : 1 ≤ k ≤ mᵢN}, and ref(m) is the constant vector 1/N in K^E.
- fib(t)ᵢ = Σₖ t₍ᵢ,ₖ₎.
- pad(z)₍ᵢ,₁₎ = zᵢ, with all other entries 0.
- S(M)ₖⱼ = N(Mₖⱼ).

The diagram commutes along these paths:
- sq ∘ lift = nrm, because N(rφ) = r²N(φ) = p.
- fib ∘ sq_E ∘ ref = nrm.
- fib ∘ sq_E ∘ pad = sq, so the one-coordinate host embeds in the refined host.
- sq ∘ M = S(M) ∘ sq when M is row-sparse.

**Finite proof with positive total.** For rational wᵢ = aᵢ/bᵢ, take D = ∏bᵢ > 0 and mᵢ = wᵢD. Then N = WD > 0, and mᵢ/N = wᵢ/W because D ≠ 0. Sector i's fibre gives mᵢN·(1/N)² = mᵢ/N. The total is Σᵢ mᵢN/N² = N²/N² = 1; this step divides by N, which is why W > 0 is needed.

**The comparison is one-way.** No linear P: K^E → Kⁿ satisfies sq∘P = fib∘sq_E once some fibre has two or more coordinates. A 1×d row with d ≥ 2 kills a nonzero vector whose fibre mass is positive.

**Inactive sectors.** They have empty fibres, so the refined host performs the active-sector quotient automatically.

## 2. Why one rational pair is not enough

**Claim.** No rational x, y satisfy x²+y² = 1/3.

**Proof.** Clear denominators to get a²+b² = 3c² with c ≥ 1 least. Squares leave remainder 0 or 1 on division by 3, so 3 divides a and b. Then 9 divides 3c², so 3 divides c, and (a/3, b/3, c/3) is a smaller solution. Contradiction. ∎

The same argument excludes 2/3. The least failing list is therefore (1,2): n = 2, total 3. Lists with total 1 or 2 succeed, since 1/2 = (1/2)²+(1/2)².

The refined host for (1,2) has 9 coordinates, in fibres of 3 and 6. That is an upper price, not the minimum: 1/3 = 3·(1/3)² and 2/3 = (2/3)²+(1/3)²+(1/3)² need only 6 rational components.

## 3. Capacity, polarization and the four-return orbit

Each sector has a repair set Rᵢ and a cost cᵢ ≥ 0 with minimum μᵢ attained at ρᵢ*. The diagonal capacity is Q(v) = Σ μᵢN(vᵢ).

Because the weights N(vᵢ) are nonnegative and the cost is separable, Q(v) = min over tuples of Σ cᵢ(ρᵢ)N(vᵢ). The same matched tuple (ρᵢ*) attains it for every v.

Define H(v,w) = Σ μᵢ vᵢ conj(wᵢ). Let (a,b,c,d) = Q(v + iᵏw) for k = 0,1,2,3; the orbit closes because J⁴ = id.

- **Odd coordinates.** Expanding N(x + iᵏy) gives (a−c, b−d) = 4H(v,w) as a pair. Recovering H needs 4 ≠ 0.
- **Even coordinates.** a+c = b+d = 2Q(v)+2Q(w), which carries no pairing information.
- **Quarter-turn.** Replacing w by Jw shifts the orbit to (b,c,d,a). The odd pair (x,y) becomes (y,−x), which is H(v,Jw) = conj(i)·H(v,w).
- **Correspondence of polarizations.** The first component of H is the F-bilinear polarization of Q, and the second is that same polarization evaluated at (v, Jw). So the pair-valued pairing is the F-polarization plus J.

**Active-sector quotient.** Let A = {i : wᵢ > 0}; it is nonempty because W > 0.
- With μᵢ replaced by wᵢ, Q(v) = 0 exactly when v vanishes on A. This uses order and N(x) = 0 ⇒ x = 0.
- Restriction v ↦ v|_A carries Q and H to the active list, and there H(v,·) = 0 forces v = 0.
- Every coordinate host is zero off A, so hosts of the list correspond to hosts of the active sublist.

**Scope limits of the quotient.**
- It is per mass list, not update-stable. The swap on z = (1,0) moves the active set.
- Charges on inactive sectors are unobservable.
- Conditional shares exist only on A.
- It fails without (P1). Over integers mod 5, N(1,2) = 0. Over the two-element scalars, 1²+1² = 0.

**Matched product.** For nonnegative costs, c(ρ)c′(ρ′) ≥ μc′(ρ′) ≥ μμ′, with equality at (ρ*, ρ′*). Coordinates multiply, since N(zz′) = N(z)N(z′).
- Control: costs (2,3) and (5,7) give products {10,14,15,21} with minimum 10 = 2·5.
- Nonnegativity is required: costs (−1,2) and (−3,1) have product of minima 3 but minimum product −6.

## 4. Anchors

- **Common anchor** (g with N(g) = 1 applied to every coordinate). The readout, every zᵢconj(zⱼ), H, and every updated readout are unchanged, because M(gz) = g(Mz).
- **Independent anchors** (gᵢ per sector). The readout is unchanged. Conversely, sq(z) = sq(z′) forces z′ᵢ = gᵢzᵢ, so the fibres of sq are exactly the independent-anchor orbits. But zᵢconj(zⱼ) is multiplied by gᵢconj(gⱼ).

**Exact control.** Let M = ((1+i)/2)·[[1,1],[1,−1]]; it is a Gaussian rational isometry (M*M = I).

| Input | Pre-update readout | Mz | Post-update readout |
|---|---|---|---|
| z = ((1+i)/2)(1, 1) | (1/2, 1/2) | (i, 0) | (1, 0) |
| z′ = ((1+i)/2)(1, −1), anchor g₂ = −1 | (1/2, 1/2) | (0, i) | (0, 1) |
| z″ = ((1+i)/2)(1, i), anchor g₂ = i | (1/2, 1/2) | (i/2)(1+i, 1−i) | (1/2, 1/2) |
| i·z, common anchor | (1/2, 1/2) | (−1, 0) | (1, 0) |

Charges inherit this: shifting every qᵢ by one integer is a common anchor, while sector-wise shifts are independent anchors.

## 5. Row-sparse criterion with common denominator

**Theorem.** For M over Gaussian rationals on a one-coordinate host, the following are equivalent:
- (a) sq(Mz) is a function of sq(z);
- (b) sq(Mz) is invariant under independent anchors;
- (c) each row of M has at most one nonzero entry.

**Proof.**
- (a) ⇔ (b): the fibres of sq are the independent-anchor orbits (§4).
- (c) ⇒ (a): N((Mz)ₖ) = N(Mₖⱼ)N(zⱼ), so sq∘M = S(M)∘sq.
- (b) ⇒ (c), constructively:
  - Let D be the product of all denominators of real and imaginary parts, and G = D·M, a Gaussian-integer matrix.
  - Scaling: sq(Gz) = D²·sq(Mz) with D² ≠ 0. So G and M have the same zero pattern and the same descent behaviour.
  - Suppose row k has α = Gₖⱼ ≠ 0 and β = Gₖₗ ≠ 0 with j ≠ l. Take z = β·eⱼ + α·eₗ and z′ = β·eⱼ − α·eₗ.
  - These have equal readouts (N(β), N(α)).
  - But (Gz)ₖ = 2αβ has norm 4N(α)N(β) ≠ 0 by (P1), while (Gz′)ₖ = 0. No division was used. ∎

The normalized readout sq/Σsq is unchanged by z ↦ cz for c ≠ 0, so the same witnesses settle the normalized version.

**Refined hosts.** For the sector readout fib∘sq, the exact test is on Tₖ = Mₖ*Mₖ, where Mₖ is the block of rows in fibre k. The readout descends exactly when each Tₖ is a scalar on each input fibre and zero between fibres.
- Vanishing off the diagonal: evaluate on e_c + g·e_{c′} for g ∈ {1, i, −1, −i}. The sector readout is constant on this four-return orbit, so the odd coordinates vanish.
- Equal diagonal entries within a fibre: compare e_c with e_{c′}.

Row-sparsity is then neither sufficient nor necessary:
- diag(1,0) on one two-coordinate fibre is sparse and fails.
- [[3/5,4/5],[−4/5,3/5]] on the same fibre is not sparse and passes.

## 6. Conjugate pairing and permutation isometries

The pairing is ⟨v,w⟩ = Σₖ vₖconj(wₖ), so ⟨v,v⟩ is the total readout. An update preserves it exactly when M*M = I.

**One-coordinate host.** A square M both descends and preserves the total exactly when (Mz)ₖ = gₖz_{σ(k)} with σ a permutation and N(gₖ) = 1. Proof: n rows hold at most n nonzero entries, and n unit columns need at least n, so there is one per row and column, each of norm 1. On masses this acts as the permutation σ.

**Refined host.** Permutations must carry whole fibres to fibres of equal size. For (1,2), with fibres of 3 and 6, the two sectors cannot be exchanged. The 3!·6! within-fibre permutations, and all within-fibre isometries, act trivially on the readout. This symmetry is bought by the refinement and must be declared invisible.

## 7. Exact composition under joint attainment

Take a common repair set R, costs cᵢ: R → F≥0 with minima μᵢ, and weights λᵢ ≥ 0.

**Lemma.** min_ρ Σλᵢcᵢ(ρ) ≥ Σλᵢμᵢ always. Equality holds exactly when one ρ* attains every μᵢ with λᵢ > 0. Proof: at an attaining ρ°, Σλᵢ(cᵢ(ρ°) − μᵢ) = 0 with nonnegative terms.

Under joint attainment:
- **Masses.** wᵢ = λᵢμᵢ, W is the minimum total weighted repair, and pᵢ = λᵢμᵢ/W.
- **Siblings add.** For a block B, w_B = Σ_{i∈B} wᵢ is again a minimum at the same ρ*.
- **Nesting multiplies.** pᵢ = p_B·(wᵢ/w_B) for active B. When the factors exist as pairs, zᵢ = z_B·z_{i|B} and charges add. In the refined host the fibres are simply united.
- **Matched products multiply.** p₍ᵢ,ⱼ₎ = pᵢp′ⱼ, z₍ᵢ,ⱼ₎ = zᵢz′ⱼ, and the refined entry is 1/(NN′) with multiplicity mᵢN·m′ⱼN′.

**Least failure.** R = {ρ₁,ρ₂}, c₁ = (0,1), c₂ = (1,0), λ = (1,1).
- The sum of minima is 0, but the minimum of the sum is 1.
- The capacity becomes min(N(v₁), N(v₂)). At v = (1,0), w = (0,1), Q(v+w)+Q(v−w) = 2 but 2Q(v)+2Q(w) = 0. So no pairing exists.

Separately attained minima on separate sets Rᵢ are the special case R = ∏Rᵢ, where joint attainment is automatic.

## 8. Premise ledger and least counterexamples to stronger claims

| Candidate stronger claim | Status | Least counterexample or required premise |
|---|---|---|
| Rational pairs suffice in a one-coordinate host | False | Masses (1,2): 1/3 is not a sum of two rational squares |
| Roots or a complete field are forced | False | The refined host uses only rationals |
| The pair structure is forced by the readout | False | Masses (1,1): the refined host with four single entries 1/2 works with no J. Pairs are needed only for §3 and for updates containing i |
| Any field works | False | Mod 5, N(1,2) = 0, so the quotient and §5 witnesses break |
| Independent anchors are harmless | False | §4 control: (1,0) versus (0,1) |
| Exponent 2 is forced by the masses | False | Coordinates cᵢ = pᵢ with readout \|cᵢ\| admit the same permutation-with-sign symmetries |
| Exponent 2 is forced by some update | Only with a mixing, total-preserving update | [[3/5,4/5],[−4/5,3/5]] sends (1,0) to (3/5,−4/5): squares sum to 1, first powers to 7/5, cubes to 91/125 |
| Masses alone evolve under every update | False | Exactly the row-sparse updates (§5) |
| Positive total can be weakened | False | (0,0) has no normalization; (2,−1) gives p₂ = −1, not a sum of squares |

The update that would select the exponent 2 is non-sparse, so it is precisely one through which masses do not descend. A dynamics premise of that kind forces coordinates with commonly anchored phases to be the state, not the masses.

Commutativity of K is also a premise. With non-commuting quarter-turns, g·zᵢconj(zⱼ)·conj(g) differs from zᵢconj(zⱼ), so common-anchor invariance of the polarization fails.

## 9. One-coordinate and refined hosts compared

| | One-coordinate | Refined |
|---|---|---|
| Coordinates | n | N² uniform (fewer if non-uniform) |
| Extra scalars | Up to n roots, plus n phases or one u with charges | None |
| Exists over rationals | Only if each pᵢ is a sum of two rational squares | Always |
| Readout | zᵢ ↦ N(zᵢ) | Fibre sum |
| Descent test | Row-sparse | Tₖ scalar on fibres |
| Readout-invisible symmetry | Independent anchors | All within-fibre isometries |
| Sector permutations | All | Equal-size fibres only |

## 10. Rust oracle and Lean proof

I did not write or run either; this is the division of labour.

**An executable Rust oracle** (exact big-integer rationals and Gaussian rationals) can validate, per instance:
- D, mᵢ, N and the exact fibre sums;
- M*M = I, row supports and the blocks Tₖ;
- the witnesses z, z′ of §5, with equal readouts, unequal outputs and 4N(α)N(β) ≠ 0;
- the four-return identity on given v, w;
- every control in §§2–8;
- brute-force minima, matched products and joint attainment on finite repair sets;
- a bounded search for a²+b² = 3c², which is evidence only.

**A generic Lean proof** is required for everything quantified over all n, all z, or all F satisfying (P1):
- Σpᵢ = 1 and the refined-host identity;
- the insolubility of x²+y² = 1/3;
- the equivalence (a) ⇔ (b) ⇔ (c) and its fibre version;
- the polarization formula and the quotient correspondence;
- the fact that fibres of sq are anchor orbits;
- the permutation-with-phases classification;
- the product-of-minima and joint-attainment lemmas;
- the uniqueness of exponent 2 for 3ᵖ+4ᵖ = 5ᵖ over natural p.

The oracle certifies failures by explicit witness. Successes "for all z" rest on the Lean lemmas.