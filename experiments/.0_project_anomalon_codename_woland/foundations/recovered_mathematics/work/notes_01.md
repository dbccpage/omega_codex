# Chunk 01 notes: foundations_v0.1.md (1-380), foundations_v1.md (1-7150)

## Best ideas worth building
1. Adequacy and obstruction are asymmetric: W(S)=∩A(φ) is antitone, so L⊆Φ⊆U certifies "no common answer" from L alone and an answer from U (plus Φ≠∅). Gives Y = guaranteed ⊔ unresolved ⊔ excluded. C01-079, C01-080, C01-103. Fails under retraction, widening A, new answers.
2. Every inclusion-minimal intersection-preserving subfamily has size ≤ |Y|−|W| (private witness injection). Small, checkable obstruction certificates for finite Y. C01-115.
3. Set-valued fibre criterion: one theorem covers decoding, observation-dependent choice and repair selection without unique diagnosis. C01-086, C01-121, C01-114.
4. Hidden-bridge example: only one demand-relevant bit of the correspondence is needed, with a query procedure that recovers it and checks its own precondition. C01-015, C01-016.
5. Retention capacity as a named set of answerable questions, not a score (80/80 current, 7 vs 1 retained). C01-002.
6. Operational closure: the coarsest statically adequate AND update-closed equivalence (Nerode form). C01-082; Lean analogue thetaFam_largest exists.

## Errors found (v1 line numbers)
- L5250 CM_multi: "fixing either alone removes W(L)=∅" is false; expanding Y leaves {0,2}∩{1}=∅. (Found here; no later correction.)
- L3382 table row 7b: mixes pullback A'=q⁻¹(A) (preserves both certificate kinds) with arbitrary splitting (loses positives). (Found here.)
- L1501 construction E2: obstruction witness is not a pair in general; it can need |Y| members. (Found here.)
- L3351 corrected AB1: indiscernibility does not give identity "up to automorphisms" in infinite structures. (Found here.)
- L3420-3423: finite obstruction witnesses need finite Y; A_n={k≥n} is a counterexample. (v0.1 L127 already says so.)
- L5210 T5b proof: "finite choice on J" presumes J finite, which is being proved; fix by enumerating Y and using classical membership. (Found here.)
- L1516 AB5: "acyclic covers" as a bounded-arity regime is unsupported.
- L5176 (iff finite), L5213 (suspended status from (p,n,Γ)), L5247 (CM_corr), L5248 (six distinct optima): all corrected by the review at L5430-5722.
- L3306 T8 and L1390 Ω(2^n): refuted/withdrawn later. L1445 R3 property A conflates bridge and answer, cites a missing countermodel.

## Corrections to earlier documents
- v0.1 L86 bound and L127-129 triple agree with v1; nothing in v1 overturns v0.1. v0.1 L71 'coarsest' grouping is the static statement; v1 L1693-1763 shows updates need the closure separately (v0.1 L71 does ask for this).
- extracted_mathematics.lean was not read or relied on, per task.

## Sharpness item settled here (flag for adjudicator, not a source claim)
- C01-125: TV ≥ 1/10 is attained. Q = uniform mixture of the 8 ±1 assignments with a0(b0+b1)+a1(b0−b1)=+2 gives tables (3/8,1/8,1/8,3/8) (flipped in context 11), TV=1/10 each. Exact-rational script check. Prompt 005 Correction 7 asked this.

## Hardest open items
- K18: what warrants that a transformed demand preserves rather than replaces the original (v1 L5351-5368). Prompt 005 (L6039-7111) poses it; the final "Response" (L7146) is EMPTY, so Investigations A-K are unanswered.
- Warrant grounding and diagnosis: which of record, admission, answer language or demand to change when W(L)=∅.
- Acquisition: nearly every theorem is existence-only; obtaining L, U, Φ-family, B(m) is unaddressed.
- v0.1: does a failure in one library teach a representation that transfers to another (L275-283).

## Could not settle / limits
- No Lean was built; "lean-unbuilt" means the source reports a check. Listed decls were located by name/grep, not proved equivalent.
- External material (CODA/COGOPS ledgers, v0.1 L285-350; experiment reports) recorded as reported; linked files not opened.
- "Pasted text(…).txt" citations (v1 L658, L1982, L3853, L5780) refer to files not in the range.
- Investigation ids collide (T*, CM*, AB* across rounds); orig is qualified by round (000, 002, 003, 004, review).
