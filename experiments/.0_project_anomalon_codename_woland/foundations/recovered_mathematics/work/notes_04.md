# Chunk 04 notes: foundations_v2.md 16223-26246 (all lines read)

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
