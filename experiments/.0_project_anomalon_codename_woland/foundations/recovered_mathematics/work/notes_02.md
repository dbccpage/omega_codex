# Chunk 02: foundations_v2.md 1-7400 (investigations 000-005)

All lines read. No Lean was compiled; 'full' means the written proof was checked by hand.

## Best ideas to build (keys in claims_02.jsonl)
1. Quotient concealment lemma (C02-082, C02-084): the gap q(⋂A) vs ⋂q(A) is exactly an obstruction inside a fiber; saturation licenses lossy compression.
2. Irredundant certificates (C02-057, C02-076): every irredundant subfamily has |J|≤|Y|−|W|, with a Θ(|I||Y|) pruner. Arity tower C02-019/C02-020 is the sharp end.
3. Partial knowledge of targets (C02-035, C02-054, C02-074): sandwich W(U)⊆W(Φ)⊆W(L), exact family version and coincidence criterion.
4. Operational closure (C02-032, C02-073): coarsest right-closed refinement of the demand kernel.
5. Transport without maps or shared answers (C02-080, C02-086): separate hypotheses for carrying solvability and obstruction.
6. Exact distance to joint representability 1/10 (C02-079).
Much of the fiber criterion is already Lean (ActionSufficiency.policy_iff_fibers; ProposalAdmissionBridge.factorization_iff_fiber_constancy). The 3-set obstruction is helly_pairwise_share there. Residual closure, T3c, T5b, T13 found no match (bounded name grep only).

## Errors found by this reading (not flagged in the range)
- 7273-7277 T12.3: false at X=X'=∅, Y=∅, Y'={0}. Add X≠∅.
- 7283-7288 T13.3 'every family': the empty family also needs q surjective. State for nonempty families. T13.2 has the same convention issue at I=∅.
- 3382 preservation row 7b: A'=q^-1(A) preserves positive certificates too; the cited failure uses a non-saturated split, a different operation.
- 5248 CM_min6 (withdrawn at 6193 and 7220): the concrete coincidence is min-cardinality = min-verification at {A1,A2}, cost 3.
- 7330 CM_act: the parenthetical about swapped action names is wrong; no letter translation τ repairs d=[h=01] against [h=00].
- 7336-7354 preservation matrix: declared PROVED, but several cells (witnesses, resources, row 11 obstruction) have no theorem. Row 9 'NO' hides that forward positive transfer holds for A∃.
- 3400: unprovability needs a countermodel plus soundness; a completeness theorem is not an alternative route.
- 7303 T15.3: the one-sided morphism classes are larger than the exact one, so they are not its subcategories.

## Errors flagged and repaired inside the range
- 1390 Ω(2^n) encoding bound (refuted, 3802-3845).
- 1466-1470 retention hierarchy / persistent id (3328 CM_inv).
- 1429-1436 static quotient read as sequential (1693-1763).
- 3304 T8 four-state irreducibility and O(1) (3849-3899).
- 5102 'unique minimum cardinality iff finite' (5434-5466).
- 5213 (p,n,Γ) determines suspension (5686-5718, T8R2).
- 5247 CM_corr as refutation of exactness (5516-5532).

## Scope cautions
- Cross-domain sections (recipe, lab, proof, quantum) are illustrations with stipulated A(φ); no empirical content.
- 'PROVED' ledger tags, antibody and commitment tables are restatements; kept as duplicate rows.
- Prompts (708-1273, 2258-3117, 4080-5089, 6037-7145) restate claims already keyed from reviews.

## Hardest open items
- K20 (C02-095): transfer from tested samples to untested continuations.
- K16 (C02-047): diagnosis of W(L)=∅; non-identifiable from the record (C02-050), so it needs new observations.
- K18 (C02-068): formally handled by relations; what warrants (R_X,R_Y) empirically is open.
- Acquisition: nearly every construction assumes Π, F, r, B(m) supplied.

## Terms note
The source's 'admission/inclusion warrant' is rendered as membership warrant for L. The source's K10/K15 'warrant' is close to what the repo now calls terms; an adjudication pass may want to align that wording.
