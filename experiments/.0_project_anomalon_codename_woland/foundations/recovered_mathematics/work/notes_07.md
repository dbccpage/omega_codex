# Chunk 07 notes: foundations_v3.md 8454-14094 (Investigations 021-023 and reviews)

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
