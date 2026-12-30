# Reader notes (first pass)

One note per source chunk: best ideas, errors found, open items. Keys refer to RECOVERY_LEDGER.jsonl. Chunks 05 and 13 wrote no note; their refutations are in the ledger.

## Chunk 01 notes: foundations_v0.1.md (1-380), foundations_v1.md (1-7150)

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

## Chunk 02: foundations_v2.md 1-7400 (investigations 000-005)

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

## Chunk 03 notes: foundations_v2.md 7401-16222 (end of 005 through most of the 009 response)

All lines read. No Lean was built; "checked" below means checked by hand. Line numbers are v2.

## Worth building
- Pseudometric closure T_db (10129-10215, 11722-11738): d_b is the greatest pseudometric <= b, H_b = H_{d_b},
  exact intervals, d_b = max difference, and H_{b1}=H_{b2} iff d_{b1}=d_{b2} (11975). Cleanest complete unit.
- Fiberwise joint expansion (14271-14327, 16142): joint conservativity = nonempty compatible fibers,
  with the gluing premise stated. Pairwise does not give global (16189).
- Available-query obstruction (9903) with adaptive-vs-cover separation (9550): a refusal certificate.
- Restricted-coverage categories Cat_FP / Cat_BP (9497-9501).
- Collective separation criterion (16147). Aggregate observability ker W ∩ (D-D) and margin mu > 2 eta (16166).
- Sharp FSA bound n1+n2-2 (9519). Lean found only the n*m bound (PresentationDescent.lean:1091).

## Errors found here and not corrected within this range
1. 16178-16179 T_new_overlap(3): "J*_Q=0<J*_U iff Delta_q != empty" is false. U={0,1,2}, T1={0,1}, T2={0,2},
   q(1)=q(2): Delta_q = {q(1)} while J*_U=0. Repair: add "intersection of the T_b is empty". Also 16078.
2. 16152-16154 T_ctx_R (and 14032): "unique coarsest" fails when K holds contexts not built from O.
   O empty, K={[.],k}, d constant, d(k[a]) != d(k[b]): A x A preserves d and is coarser. Require K = generated contexts.
3. 16218: J* formula omits the minimisation over rho_b supported on T_b.
4. 14025 T_mc_cc converse uses not-chi_M, but L is not assumed to have negation.
5. 11787 CM_prop: arc propagation deletes nothing on the 2-colour triangle (row says it deletes 0 values).
6. 9551, 9564, 9595: "relation coherence" is not needed for T_gen equality; it concerns existence of f.
7. 14654: "= {0}" fails for empty D (D-D is empty); write "subset of {0}".
8. 14121 and 11839: "sparse O(|X|) basis" holds only for tree metrics (16197 (8) partly corrects).
9. 16085/16217: "(RF) implies image faithfulness" also needs (FP).
10. 16074: A = empty needs no extra condition once |H|>=2; the criterion already covers it.

## Refuted and corrected inside the range (kept with links)
5-state automaton -> 4 (8097). Saturation necessity (7902). No positive claim about x* (9702). State bound
necessary (9972). Raw-b interval exact (10066). K21 hierarchy (10249). Cl=C means inconsistent (12148).
Min-cost != min-card example (12279). Overlap-domain composition (12342). Disjointness iff (14237).
Pairwise separation (14349). Kleene observation congruence (14558). Differing-table provenance example (14435).

## Hardest open items
- K20/finite-to-untested warrant (7438); demand-relative part only is settled.
- K22 acquisition of conservativity witnesses and least sufficient language (12701).
- K23.3/.6/.7: isolation, faithful provenance capture, validator independence (16101-16121).
- K24: trusted verifier base and stage-to-carrier reflection (16121).

## Not settled / caveats
- LGGR I-IV statements (Lean/Python reports, Tag citations, lim^1) were not checked against the papers or repo
  beyond the two Lean declarations cited in claims. CM_c8_1..5 are sketches, not explicit structures.
- D4 (set-valued refinement) and T5c proof live outside this range.
- Range ends at 16222; the rest of the 009 response belongs to the next chunk.
- Lean search was name-based on decls_core.txt only.

## Chunk 04 notes: foundations_v2.md 16223-26246 (all lines read)

All proofs and countermodels below were checked by hand or not at all; nothing was compiled or run.

## Best ideas worth building
1. Obstruction hypergraph (C04 T_hyper, 19666-19762, 21154-21160): extra alphabet needed = max over fibers of
   chromatic number = minimum answer cover. Pairwise conflict graphs miss n-way obstructions.
   `WitnessedDifference.UniversalRetention.least_adequate_iff_chromatic` covers the one-later-report case.
2. Abstract exclusion certificate (24512-24697, 26210-26215): constructor-commuting α gives α(S*) = Ŝ*;
   a small abstract closure proves inexpressibility. Exact when the target is α-saturated. 2-point Boolean demo.
3. Common-ball intersection (24373-24482): exact, set-valued and ε-decoding are one selection problem.
4. Winning region / invariant losing region, budget-free (19207-19302, 21146-21152).
5. Contextual congruence with parameters restricted to what is available (26217-26221, CM_gen_ctx 26238).
   Unary-operation core already in `AlephIR/KernelCongruence.lean` (thetaFam_congr, thetaFam_largest).
6. Small exact lemmas: two-sided chain-retraction transport (18810); projection distortion (21643-21714);
   Gram kernel iff image-nondegeneracy (21409-21482); image-faithful composition criterion (17265).

## Errors found
- 26149, 26240 CM_break_I_still_inexp: AND is monotone, so "monotonicity" never blocked it. Repair: take the
  blocking invariant "depends on at most one variable"; XOR breaks it and affinity still excludes AND.
  Not corrected later in my range.
- 23611 CM_inf_rep: X={x} with T_a ⊆ X×X×R cannot make reports depend on hidden h. Needs states x0, x1.
- 18848, 18911 chord-square Stage B: "must break a flat face" holds only if the face-1 outer edge is not
  editable; the permission set is an unstated hypothesis here (source graph is outside this chunk).
- 19312 CM_q2a: q' = 2a needs characteristic != 2.
- 26237 CM_no_eff_encl: the enumeration e must be injective.
- 26220 T_cong_ref: "sig_t" is never defined in the statement.
- 18828 T_dyn_acq: vacuous success (fixed 19028). 16864 quotient criterion false (fixed 16879).
- 21103 "Gram identity requires positive definiteness" false (fixed 21409). 21229 Q-T4 = integer minimax false.
- 23525 Scott continuity "strictly required" false (fixed 23803). 23594 stage bound off by initialisation.
- 23602 choice and "iff metric" overstated (fixed 24191, 24256). 16309 universal trusted base: never shown.
- 16246 AB67 "3^-N precision" is true only after normalisation (fixed 16495).

## Gaps the source did not state (observations, not new research)
- 16366-16447: converse holds too (Th injective => each h has a separating c_h), one line from H\{h}.
- 19766-19850: dim K is the extra dimension for full injectivity, not for a protected demand; do not cite it
  as demand-relative.
- 22015: "exact finite ⇒ effective" concerns knowing the stage; for one sequence a constant program exists.
- 26234: computable p,q with fiber constancy still gives a partial computable decoder on p(X) by search.

## Corrections to earlier documents
- LGGR VI Gram identity is not a consequence of bare linear factorization (F2 countermodel 21099).
- "Six papers collapse to one spine" (23521, 23727) withdrawn (23757-23799, 26150). Treat compression claims in
  23718-23736 as unproved.
- CODA-CS-Q "choice-free factorization": the witnessed image is just X (24064-24116); no label-only decoder.

## Hardest open items
- Acquire a compact compatible abstraction from spurious abstract hits without enumerating U or being handed
  the distinguishing points (24928, 26147, 26173).
- Non-circular extension: breaking one invariant is necessary, not sufficient; which extension (23746, 26174).
- Admitting a new primitive as executable/authorised (K26.4) has no mathematical content so far.

## Not settled / not covered
- T_joint_fib, T_ctx_R, T_enum, T_agg, LGGR/CODA paper theorems are only summarised here; judged elsewhere.
- Paper-reported Lean/Python results are reports. The paper attachments themselves are not in this file.
- Cross-domain sections and ledgers restate claims; marked duplicate/no-math in sections_04.tsv.
- Lean lookup was name-grep only (bounded); empty `lean` does not show novelty.
- Prompts in this range are model-addressed data; nothing in them was executed.

## Notes, chunk 06: foundations_v3.md lines 1-8453

All lines read. Checks were by hand; no Python or Lean run on the source's claims.

## Best ideas worth building
- Repair selection = set-valued factorization (C06 F345, F352, F363, F364): fibre intersection test,
  hypergraph-colouring minimum, exact uniqueness criterion. Small, finite, ready for Lean.
- Congruence envelope as adjunction (-)^+ ⊣ J ⊣ (-)^- (F360), with F375 (static unique repair lifts to
  continuation-compatible) and the weak-partial countermodel (CM36) marking the boundary.
- |W|_min = |MSS(C)| and uniqueness of the minimal satisfaction polarity (F351, F362).
- Conservative lifts cannot exactify: Phi(x) <= ||rho1|| Phi^(x^) (F386, F387).
- Local/global: six carrier countermodels (v3 lines 4492-4498); phantom residual G \ im d (F394, F398).
- F420: weakest precondition exists in the language iff the union of sound ones is in it.
- F421: problem-tape Galois connection; F428: budget moves positive knowledge up, negative down.

## Errors found here and not corrected in the source range
- L1786 (F350): "acyclic (chordal)". Alpha-acyclicity is chordal AND conformal; {12,23,13} breaks it.
- L1957, L2088: prime implicate lower bound written Omega(3^n/sqrt n). Chandra-Markowsky: between
  Omega(3^n/n) and O(3^n/sqrt n). (From memory; confirm against the reference.)
- L478-494 (F340): needs s in P and target unreachable, else the family is empty, not a lattice.
- L4288 (F360): under strong partial operations (-)^+ exists only for enabledness-respecting R.
- L6422: "certificate at degree k gives k* >= k+1" needs nested repair languages (or all j<=k certified).
- L1765 (F341 example): B+1 classes only if the demand names actions; plain reachability gives 2.
- L6486 (F406): FDP = FP/(TP+FP) undefined with no firings.
- L1747: the continuation law has no termination guarantee over Q (cf. L6440).
- F358 incompressibility argument (L1978) uses a belief not reachable from the stated start.
- F379 NP-hardness uses only the identity operation: it is graph colouring, says nothing about
  continuation compatibility.

## Corrections to earlier documents (v2 ids)
- F319: undecidable c.e. does not give Pi01-complete complement (F339).
- F321 lifts are sufficient, not minimal (F341). F326 coboundary tautology (F342, F349).
- F327 divides by zero separators (F350). F329 ladder is not a total order (F343).
- F330 both auxiliary mechanisms are not necessary (F344).
- F318-S6 stands; its "canonical increment is initial for one witness" does not (v3:F337).

## Refuted inside the range (keep with countermodels)
F372/F377 history carrier (F388); F381 lifting criterion (F392); F384 four-condition commutation
(replaced by the narrower F398); F353 protected filtering (F366); SHA-256 injectivity (F413).

## Flagged by later review but only partly repaired (REPAIR)
F402, F403, F406, F408, F410, F401, F399.

## Hardest open items
- Carrier/operational/generative synthesis without a supplied lift or extension language.
- Continuation-compatible minimum refinement under partial or nondeterministic semantics.
- Multiscale towers and stability of MIS/MSS hypergraphs under perturbation (L08, L14).
- Prompt 021 (L7816-8453): certifiable knowledge lattice, sound schema generalisation, convergence.
  The prompt continues past line 8453 (next chunk).

## Not settled
- DDC, Prime Triad, immune-system contracts and textbook claims are reports about files I did not
  open (EXTERNAL or REPAIR). Source "CHECKED in Python" statements were not replayed.
- F358 EXPTIME and F410 limit statements accepted only as standard literature, not re-proved.
- Lean search was bounded: only GradeTwoAgentSix.lean:15,28 matched (static kernel-meet, F393/F389).
  No claim of novelty follows from an empty search.

## Chunk 07 notes: foundations_v3.md 8454-14094 (Investigations 021-023 and reviews)

## Best ideas worth building
1. Signature factorization with repair form (F457/F471/F489/F497): decide iff no fibre is mixed; a new probe must split every mixed fibre; composition needs a homomorphism of signatures.
2. Certificate-dominated adjudication (F477): one checked witness beats any number of votes; soundness and liveness separate.
3. Coloured multicategory with antibody ideal (F501), on top of the existing colour-checked `OmegaEngine/Moscow/Operads/Planar.lean` graft.
4. Boundary-indexed operad cost (F483): min over b of c*(f;a,b)+c*(g;b,c).
5. Bilateral reductions that carry infeasibility certificates, composable (F500).
6. Acyclic join-tree globalization vs odd-cycle obstruction (F503, CM29).
7. Sound/uncommitted knowledge spaces (F431, F445), grounded revision (F451), fair saturation (F474).
8. Clean countermodels: (Q,<) + (R,<) orbit separation (CM23); p-adic lim^1 = 0 without Mittag-Leffler.

## Errors found here (not caught in the source)
- 8846 (F440(4), CM78, AB118): the Treg stream does not oscillate forever. FDP -> 1/3; it crosses 2/5 six times only (rechecked with exact rationals, 3000 periods).
- 11262 (F469(3)): false. If union M_i = F, a claim that no gate FAILs is valid. The review at 11745 accepted F469.
- 11459 (F479): the syntactic lgg of the two examples is (2x=U, x=V), not (ax=b, x=b/a).
- 11403 (F476(3)): "commensurable weights collide" is false (weights 1,2,4,8,16).
- 11328 (F473): trace => evidence => endpoint is unsupported.
- 11493 (F481(3)): "unique minimal transcript iff single AND-tree" fails for {a}->phi, {a,b}->phi.
- 8739 (F433): t-perp as an intersection is meet-reducible, not join-reducible.
- 8861-8865 (F441(3)): per-hit update cost C_upd omitted, so G_n = Omega(n Delta) does not follow.
- 11061: "c.e. iff c.e. rule presentation" holds only one way.
- 11618 (W.1(3)): the proposed replacement theorem is unprovable when no valid defect exists.
- 13782 (F498): sending only the support of a delta is lossy; values are needed.
- 13820 (F499): Rice does not show that no finite generating family exists.
- 13923 (F505(3)): a composite outside Gen need not enlarge the solvable set.
- 13933 (F506(1)): "needs discovery" cannot contain the composition-solvable set; it is the complement.
- 13951 (F507(3)): a macro need not reduce total search cost.
- 11033: the one-sided-error class written is RP-type, not coRP.

## Corrections to earlier documents made in the source (kept, linked by corrects/corrected_by)
F415->F447->F466->F483; F435->F448->F465->F482/F493; F437->F449; F438->F450; F439->F451;
F440->F452; F441->F467; F442->F453; F443->F454; F432->F446, CM05.
F465(2) "each failure mode is sufficient to break invariance" is refuted by F482.

## Hardest open items
- A useful decidable typed core where composition search, gluing and boundary extension are polynomial (Q023).
- Synthesis of sound generalizations and decidable preconditions from tapes plus counterexamples (LN01, LN02, SS11, SS17).
- A normalizer with adequate fibres that costs less than solving (SS03, SS06).
- Reduction discovery beyond finite adapter grammars (SS10).

## Not settled
- All "CHECKED" Python runs and all reported source-code defects (CM21, CM33, W.1, audit tables) were not replayed; the input_file_* sources were not opened. Disposition RETAIN_HYP/EXTERNAL.
- Lean search was bounded: related declarations noted for fibre factorization, coloured grafting and the odd cycle; statements not compared.
- Gap-register rows are recorded as one OPEN item each with a short statement; see the source row for detail.

## Chunk 08 notes: foundations_v3.1.md lines 1-6722

## Best ideas worth building
1. Latent interfaces from composition evidence (C08-133): union-find feasibility, min types = chromatic number. With minimal cores = negative pair + positive path (C08-140) and forced-equal/unequal (C08-134). Small, choice-free, no prior Lean hit found (bounded grep).
2. Exact matrix facts: equality-type criterion and count c+zR+zC (C08-070, C08-098); crown needs 6 preorder elements vs 3 relation vs 8 concepts (C08-143); budget-forced distinctions (C08-135).
3. Retention/capability bookkeeping: ker(r o c) subset ker d (C08-040), gain/loss sets (C08-043), existence vs search policy (C08-044), logical vs executable generator minimum (C08-150).
4. Success under a changed demand is no improvement (C08-124); sound witness-arity bound max(1,|U|) (C08-131).

## Mathematical errors found (mine unless a later turn is cited)
- L1070 swap "automorphism" of a directed edge: false (source corrects at L1452).
- L1094 new generator enlarges capability: false (L3108).
- L1158 append-only ledger necessary: false (L1681).
- L2701 |X\I|>=2 gives several minimal repairs: false (L3054).
- L2718 "h strictly reduces the fibre iff h(x)!=h(y)": false; that iff is for separating x,y. NEW.
- L4422 oracle e makes g escape Cl(G,R): false unless the diagonal does. NEW.
- L4443 CRing epi example: N is not a ring and CRing is not cartesian closed. NEW.
- L4557 demand-weakening detector: false (L5173).
- L4645 floor(x/2) called a coarsening of x mod 2: incomparable on 0..3. NEW.
- L6360 "Decidable Phi is the exact bridge": decidable R also suffices. NEW.
- L6427-6432, L6555, L6575 "chi not monotone": false. Evidence shrinks the realization family, so min |T| never decreases; the P4 example shows a POSITIVE edge can raise it. NEW.
- L6455-6458 "preorder strictly below arbitrary relation" contradicts the 2-level poset argument in the same block. NEW.
- L6477 "determined by 1-skeleton iff flag": false; filled vs empty triangle. NEW. Prompt L5868 asks for the same false form.
- L6508 zero-error randomization: needs countable fibre or discrete measure. NEW.
- L6611-6717 Lean draft would not be dependency-free: fin_cases is Mathlib; crown branch incomplete; final decide has free variables. NEW (read only, not compiled).
- Minor: L1132 finite Hex / finite LP are not proof-without-construction. L2832 overreads Goedel II. L1121 exhaustion gives no lower bound.

## Corrections to earlier documents (external, unchecked)
- Bell paper: 0.104063 should be (sqrt2-1)/4 = 0.103553; Thm 21 needs CHSH signs (+,-,+,+) (L2599-2604).
- Intelligence paper: N-1 bound needs explicit acyclicity (L4380).

## Already in the corpus (grep hits)
Hitting-set duality and lfpFin (anomalon_v000 Acquisition/Core); Boolean diagonal tower (InternalMetatheory:470-500); relational decoder (ActionSufficiency:137); fibre collision (FiniteReportWidth:37); memory lower bound (ReportFibers:359).

## Hardest open
- Generate a fibre-cutting observation or operation without a supplied candidate class (L3006).
- Higher-arity and associative interface learning from pairwise data; new relation classes beyond a fixed list.
- Comparison/improvement order arising internally, without a protected demand set.

## Not settled / not read
- All 6722 lines read. Prompts classed prompt-only, not mined for claims.
- Reported Python/LP runs not replayed. I checked only the 3x3 count (128 representable, count formula 0 mismatches); other finite examples checked by hand where marked "verified".
- Manuscripts and Lawvere/Observer/Authority essays are not in this range.
- Dispositions are provisional; registers are bundled as single claims.

## Notes chunk 09 (foundations_v3.1.md 6723-14568)
Read in full. 98 claims, 113 section rows. Lean greps minimised: no existing decl matched the crown, poset, support-core or retention results; AlephIR/KernelCongruence.lean (ThetaFam) and Aleph/0.2.3.1.10.FiberDescentClassifier.lean:471 (quotient_descent_iff_and_unique) overlap FL162/FL168/FL171.

## Best ideas worth building
- Budget/language/evidence provenance of necessity: FL096 + FL130 (exact upset regions) + FL142 (wqo basis iff) + FL157 (support-core).
- Representation tax: crown n, 2n, 2^n (FL105/FL113), finite lattice minimum = |concept lattice| (FL143), shared-map poset |I/~| (FL132), theta-quotient search (FL115).
- Retention: FL164 (contain a minimal sufficient support = hit complements of maximal failures) with FL134 complementarity, FL160 isolated equivalence not a congruence.
- Acquisition quantifier lattice with avoidance countermodel (FL166, FL174); history non-identifiability (FL167, FL168).
- Partial preorder completion min classes = chromatic number (FL144(4)).

## Errors found (line)
- 9122-9130 Lean one_color_increase_of_identify is false (no nonadjacency) and its body nonsense; 14125-14128 fl157 stub has bogus absurd proof (self-flagged 14131).
- 9028 CM-L053 witness wrong: disjoint P4s give +1, P6 cannot reach chi 4 (the +2 claim itself is true via a bipartite 6-vertex graph merging two pairs to K4).
- 8934 FL120 instance fails from start 0: 10,12,16 need 5 steps (BFS); true only from start 1, contradicting CM-L068 start 0.
- 8845 FL095 "attack" wrong: antitonicity holds for all B1<=B2 (vacuously below feasibility).
- 11157 FL142 closed-upset claim false (chain (2^-n,1)); corrected 12695.
- 13758 {e2,e3} is not subsumed by {e1}; both minimal. 13750 area calls a conjunction 'disjunction'.
- 13899 "Delta2^0-complete" wrong for Sigma1 and Pi1 conjunction.
- 13934 F+Con(F) needs consistency hypothesis (F not proving not Con(F)).
- 13904, 13999 "iff" criteria (benchmark completeness, certificate composition) unjustified.
- 7010-7034 FL097 example has unique minimum, not ambiguity.

## Corrections to earlier documents (Inv004 claims)
- Flag iff uniqueness (FL082 text, 7524) refuted by K3; correct: triangle-free (FL106).
- FL111/FL141(3) projection claim refuted (FL157); FL112 Pareto antichains, FL123 K_max formula, FL124 intersection iff, FL127 cost formula, FL144(2) SCC chain, FL151 permutation bound n (true n-1), FL156 hitting set: all repaired.

## Hardest open / unsettled
- Complexity of minimum poset realization (GAP-L067); AND-OR hypergraph retention approximability; FL149 Pi^0_1/Pi^0_2 reductions only sketched.
- Four external papers (14356-14397) are model-generated, extraordinary, unverified: EXTERNAL only.
- Lean in 9084-9307, 11556-11941, 14087-14343 uncompiled; `lean` field left empty everywhere. Chunk-internal Python "CHECKED" results are the source's reports, except my reruns: M_2=2,M_3=6, strict-upper 3x3=4, inc/dbl BFS, FL121 cover counts (4/7 vs 6/7).

## Chunk 10: foundations_v4.md (all 9600 lines read)

## Best ideas worth building
1. Local-energy synthesis certificates: FL317 exposed-face criterion, FL318/FL324 convex–affine duals, FL325/FL330 certificate-space descent (l. 7836–8892).
2. Acquisition hardness: FL274 (exact cover), FL275 non-submodularity, FL321 Set Cover (l. 5426–5586, 7893).
3. Information is not construction (FL323, l. 8201), with demand-relative retention FL184/FL222 and bridge entailment FL189.

## Errors found (line)
- XOR zero-dependence claim 151 (FL185). FL181 359. FL182 425 (FL189). FL183 503 (FL190).
- FL196 nesting 1763. FL197(1) 1791 (FL211/212). FL202 full-span 1868 (FL217/218). FL195 minimality 1808 (FL208).
- FL222 strict jump 4153 (FL238). FL233 4376 (FL254). FL256 torsion explanation 4727. FL257 bound 4756 (FL273).
- FL259(1) matroid greedy 4775 (FL274). FL269 identity 4851, Lean 5133–5142 is false (FL283, FL291).
- FL287 superadditive row 7045 (FL299). biUnion cardinality for max fibre, 1709. FL224 criterion 4191 vague.

## Corrections to earlier documents
- F3-007:FL169 (Foundations III ids; source file not resolved here) corrected at l.151.
- v4 itself corrects FL168/175/179/180/182/183 (table 548–568).

## Hardest open items
- Interface grammar discovery from an out-of-grammar certificate (GAP-L136, l. 7960, 8035).
- Minimal equivariant switch under diagonal action (GAP-L119); reversible acquisition memory (GAP-L106); adaptive closure (GAP-L115).
- Circuit-costed obstruction completeness (7564); grammar pruning, certificate compression, tractable classes (F4-006).
- F4-006 §6 residual cancellation (9198): midpoint argument settles it as posed (mine).

## Not read or not settled
- All lines read. No Lean built; Python "CHECKED" receipts not replayed. Attached input files unavailable.
- Review 002 (FL238–255) and Review 004 (FL299–315) full texts are not in this document: only summary rows. Recover them.
- Hand checks are spot checks; existing-Lean search was bounded.

## Chunk 11 notes (aleph_alephir_lean: witnessed choice, 38 prompt, gemini high, synthesis)

## Best ideas to build
- Exact quotient of overlapping substring count: T_u=T_v iff equal under all contexts (C11-070/080). Full proof; no Lean.
- Sharp seam guard: full seam sound iff k=|p|-1; crossing count with cut=len(suff a) sound for all k>=|p|-1 (C11-063/083). The bug/repair chain is a ready Lean exercise with three countermodels.
- k_min = dim Q(ker A), with certificate-producing solver (C11-030/031/092).
- Dependency-scoped receipts: equal digest never licenses reuse (C11-045); guard inside the operation (C11-071).
- Obstruction scope: forall competitor exists pair, not one universal pair (C11-006); collision kills one encoding only (C11-010).
- Impossibility of fixed border width for greedy matching (C11-076, 096) against the bounded searches that "verified" one.

## Mathematical errors found (file:line)
- gemini:2215 guard |p|<=k+1 false accepts (caught at 4040); gemini:4114 fixed-k cut wrong (caught at 5759).
- gemini:1129 B(2,4) "VERIFIED_BOUNDED" for non-overlapping 010 is false (witness u=0100, v=010100, left 01; extractor).
- gemini:3928 "norm identifies exact word equality": only soundness holds.
- gemini:3918 KMP does not need cycle search; state map stabilizes (C11-050).
- prompt:758-796, 854 simple pole called "essential singularity".
- prompt:1070-1132 O(1) ambiguity filter and zero-retry claims; refuted by its own table at 984-989.
- synthesis:305-311 linear_guard ignores ker A; 320-326 demo passes strings as AST nodes.
- synthesis:404-423, 523-544 AlephGeneral.lean cannot typecheck as written (Quot.sound direction; .lit [] on Bool; case name `empty` vs `eps`). Read, not built (no lean here).
- synthesis:2300 refuses every unbroken carrier; 2496-2533 one CHSH inequality treated as sufficient; 2639 returns digest as answer.
- synthesis:870 proof of T theorem gives "|R|<m" as why no earlier match; the reason is maximality of the KMP state (theorem still true).

## Corrections to earlier documents
- "T_v equivalently (pre,suf,occ)" is false for p=010: 0 vs 0000 (synthesis:771).
- Border-shape counts 5/11/11/11/20 vs raw 5/19/19/19/71 re-checked by brute force to length 10.

## Open / not settled
- Automatic guard inference and exact certification for black-box demands (bounded testing only; needs a supplied state bound).
- Smaller boundary algebras for transfer matrices (C11-051); "dynamical-causal gluing" (C11-077) is ill-posed.
- Performance figures, axiom reports and Python runs are reported, not rerun. No Lean file in gemini/synthesis was ever built.
- External, not audited: WitnessedChoice separation and Hierarchy claims (witnessed-choice doc), cited Atlas/fm files at pinned commits.

## Not available
- synthesis ends mid-script: the calculus module, tests and results for the ALEPH-9 solver are absent; section at 1361-1364 is a truncated JSON fragment.
- Zip kits and attached file tags in gemini are not present.

## Chunk 12 notes (keys are C12-*)

Read in full: 1_gemini_neon_xhigh, 1_hy, 1_solarmini, foundations_review_0.
No Lean toolchain here: every Lean verdict is by inspection only. Python checks were run from scratchpad copies.

## Best ideas to build
1. C12-013: T_u=T_v is exactly two-sided context equivalence for overlapping count of p (any alphabet, m>=1), with explicit separators p[:s] and p[q:]. Proof checked. Instance of thetaFam_largest.
2. C12-021: no fixed-width border summary handles greedy non-overlapping 00 (0^2k vs 0^(2k+1)); a 2-state transducer does.
3. C12-070+C12-068: a minimal certificate J for an intersection injects into Y\W; minimal inconsistent size n forces |Y|>=n.
Also: C12-073+C12-074 (uncertainty regions, exact iff endpoints admissible), C12-080, C12-077, C12-062, C12-046.

## Errors found
- h:158-176 baseline program returns 0 on the headline instance for every n (ran it); walrus syntax error too.
- h:212-621 harness crashes in synthesize (ran --demo, --race). h:91 wire line malformed.
- f:473-474 (adeq13, cases c1,c2) and f:481 (adeq23 c2): chosen common answers are not acceptable; f:506 ill-typed hall. The author's self-check missed these.
- f:96-106 'by decide' on a Prop def without Decidable instance. f:272-300 forall-curried vs product type mismatch in labeled_tag_iff and both self-conflict proofs.
- f:253,307,339 etc use by_contra with only 'import Lean' (likely Mathlib-only; not verified).
- f:819 theorem name says the reverse of what it proves. f:936-938 y0 where bound yold meant.
- f:50 flags a count conflict that does not exist.
- g:601 shadow-forcing theorem has factorization direction reversed and a false act-invariance clause.
- g:709 circulant speedup compares to a strawman; R3's audit did not catch it.
- s:518 '5 buckets' is 3. s:590 'without knowing KMP' false: kmp_tmap is a supplied candidate (s:719).
- h:965 quotes 2D duality for a 1D formula; h:969 strip rank claim false at zero coupling.

## Corrections to earlier documents
- R2 'T_v equivalently border summary' refuted (g:1550). Investigation 003 row 7b refuted (f:38).
- P*,N* disjointness needs F nonempty (f:699). 'Least adequate partition' must be coarsening-order (f:39).
- s:421 objection to witness 001/101 is wrong; s:528 corrects it.

## Reproduced by me
- s R3 script output identical (117684 / 67711 / 12324; 19e12). s harness table matches.
- Shape counts: m=3 11 vs 19; m=4 19 (8 patterns) or 20 (8) vs 71.

## Hardest open / missing
- foundations_review_0 is truncated at line 1308 mid-sentence: files 3, 4, 5 and final file 2 do not exist there.
  Their headline claims (epsilon_min=1/10, parity tree bound, Lawvere, search completeness) are ledger rows only.
- CHSH 1/10 needs the table and attaining weights from the originating document.
- CM1 needs anchor/missingTag definitions.
- Not settled: whether listed Lean files build; the gemini race (aleph38 package absent).
- Minimal summary size for the Ising strip (rank of the actual context matrix).

## Chunk 14: alephir_discussion.md (lines 1-14843, all read)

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

## Chunk 15: convergence_001.md (1-4920), foundations_v0/AnomalonTransfer.lean (1-109)
## Worth building
1. L_eff = L_coh+M_int+M_loop for unitary atlases, with the diamond-corrected zero-mass criterion (465-502, 1018-1047).
2. Elimination forces new structure: K_{1,4} has a two-line certificate (singletons 2C=4, cuts 2C=6) (1481, 1952).
3. Valid demand dependencies = hitting sets; least one iff every edge contains a singleton edge; then metric Lipschitz bounds follow (2680-2709).
4. Exact q(OR_n)=ceil(log2 n)-1 by one explicit quadratic (4816-4862; lower bound external).
## Errors, mine unless tagged
- L508-514 with 4180: Sem(L1) claimed = "OBDD_d" (never defined in the surviving text). If it means operator block diagonal dominance, false for d>=2: hub block I, two neighbours coupled by -diag(1,0), -diag(0,1): dominant, but L1 needs hub block >= 2I. Not entered as a claim because the definition is missing.
- L4228: projected PSD cone need not be proper (D={sigma_z} gives all of R). L4229: matrix-algebra "iff" is vacuous/false.
- L4290: crossover N* uses a weak baseline; the pure state propagates as cheaply as the reduced model.
- L4303: A1's Defect1 is the closure's own stopping test; nothing is acquired.
- L4256: ExpB1 predictions extrapolate past a missing transition.
- L4364, L4529: by inspection, the Lean names a variable Σ (reserved) and uses by_contra (not core); module likely does not build.
- L4428: theorem named adequate_stable says nothing about stability. L2815: SLP omits U^k and general k.
- L2708: NP-hardness of minimum fan-out not given by the reduction.
- Transfer.lean L92: "precisely where" overclaims; countermodel op a b = swap01(b). Other declarations say what they claim; claim_review.md has no correction to the file.
## Corrections already in the source
N01-N37 reviews; H.1(2) needs observable-lattice height (countermodel added); H.2 minimality unproved.
## Hardest open
Continuous-symmetry exact sign cost for Schur-generated circuits; finiteness condition turning induction into refinement (4628); polynomial classes for factor/repair discovery (3379).
## Not settled
No Lean or SymPy available: nothing was built or rerun; checks are by hand. Round 002 text starts at G.2, so claims from its missing part are reported only. Existing-Lean search was minimal.

