# Chunk 11 notes (aleph_alephir_lean: witnessed choice, 38 prompt, gemini high, synthesis)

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
