# Chunk 14: alephir_discussion.md (lines 1-14843, all read)

## Best to build (all directly useful to AlephIR representation economy; no AlephIR code touched)
1. Residual width k_min = ⌈log2 max_a |d(r⁻¹a)|⌉ (C14-087); joint/conditional form (C14-089). Table and decoder cost are charged separately (C14-091).
2. Generators versus observed states: closure can go 2 → 2^n classes while the generator is O(log n) (C14-082).
3. q(OR_n) = ⌈log2 n⌉−1 exactly (C14-064, extractor's observation, checked n ≤ 64, novelty not checked). q(parity) ≤ ⌈log2⌈n/2⌉⌉ (C14-066).
4. Cost ledger: charge the decoder under one fixed evaluator (C14-007); levels collapse (C14-009); joint ≠ sum of independent costs (C14-020).
5. Synergy: order-<k queries cannot detect order-k interaction, so greedy acquisition misses it (C14-035).
6. Encoding changes keep a comparison when A > α²B+(α+1)β (C14-099).
7. Also: elimination raises degree (C14-054); demand-indexed retention; finite samples need a restricted class.

## Errors found (line)
- 710-739: |X|-step tower bound, incompressible 4-bit string, automorphism necessity: false.
- 1054-1125: R002 example program wrong; lengths are 266 and 17, not 268 and 19.
- ~7335: parity Möbius support is 2^n−1.
- 8300-8315, 9973: reviewers call the census arithmetic wrong; it is correct.
- ~12579: bounded distortion does not preserve sign (A=2n, B=n; A′=n, B′=2n).
- 13781-14018: all five R011 "stable partitions" contradict its own algorithm (4,4,6,4,8 blocks).
- R011 §6.8: conditional greedy costs 2 bits, not 3. §7.1 contradicts §7.2.
- R011 Thm 4(6): m^m tables, not m^{m·m}.

## Lean
No proposed module was compiled by me. By reading: `Type*` in "core only" files, `Σ` as a name, `decide` over Int, a noncomputable `def`.
Much of the predictive quotient and factorization material already exists (ObservationalAdequacy, ProposalAdmissionBridge, FiberObstruction).
Lean search was bounded. I found no residual-width upper bound, Boolean-cube interaction or max-elimination declarations; PricedRefinement.side_bits_lower_bound was not compared.

## Hardest open
- Discovering an extension rather than selecting a supplied one: every round supplies the key primitive or oracle.
- Necessary and sufficient obstruction → extension conditions.
- k+1 jointly beneficial acquisitions in a fixed program evaluator (only the set-function analogue is shown).

## Limits
Dispositions are provisional. Rows marked sketch or claimed were judged by reading, not re-proved. Line ranges are block-level. The R001 response appears twice (385-515 is the truncated copy).
