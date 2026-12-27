# Adversarial review — dispositions (§18)

Each attack from the commission: strongest defensible formulation of
the premise, the smallest counterexample found or the repair, the exact
failed premise, and the resulting obligation. Evidence classes match
`../paper_claim_ledger.md`. "This package" = the files in this
experiment.

1. **Every useful obstruction admits a scalar monotone.**
   *Refuted as a completeness claim.* In the V-poset (3 elements,
   `FiniteObstruction.RV`), separating both incomparable directions
   needs `F 1 > F 2` and `F 2 > F 1`: no single scalar monotone is
   complete (`no_single_scalar_monotone_V`, PROVED). Repaired form: a
   *family* of scalar monotones can be complete (Boolean family, §5);
   a single one cannot, in any preorder containing an incomparable
   pair. Obligation: every future "the obstruction" phrasing must name
   its family.

2. **Every family of monotones is complete.**
   *Refuted on a finite corpus.* In the §13 𝔽₂ experiment, the pair
   `(D, PAR)` is a non-restriction (exhaustive truth table) that none
   of {3 flattening ranks, tensor rank, slice rank} separates
   (CHECKED, finite_checks (F3)). Repaired form: completeness is a
   property to prove per family and per domain, not a default.

3. **Every complete family is computationally useful.**
   *Refuted by construction.* The Boolean upward-set family is
   complete for finite preorders (PROVED) and circular: evaluating
   `F_A(X)` is deciding `A ≼ X` (`boolWitness_circular`, PROVED —
   the equality is definitional). Usefulness requires independent
   evaluability, an extra condition completeness does not give.

4. **Pairwise agreement implies joint reconstruction.**
   *Refuted at two levels.* Finite: §12 — agreement under the
   collapsing assignment on both presentations does not identify them
   (PROVED). Tensor: §8 — all three flattenings (the pairwise/local
   tests) of `S` and `T` agree at rank 5 (CHECKED), while the joint
   question is exactly what remains open. Repaired form: local tests
   obstruct only when one of them *dis*agrees.

5. **Additivity survives shared resources.**
   *Refuted minimally.* Two-atom model: `F(A ⊕ A) = 1 ≠ 2 = F(A)+F(A)`
   when `⊕` shares (PROVED). Repaired form: additivity holds iff
   supports are disjoint (`atomCount_orComp_eq_iff`, PROVED), and the
   surviving general law is subadditivity plus the max lower bound.

6. **A geometric representation is necessarily intrinsic.**
   *Refuted by the source's own example.* The flattening spectral
   point gives `d(B,C) = 0`; the (claimed) Euclidean points give
   positive distances: the "geometry" is a function of the chosen
   evaluation `φ`, not of the tensors alone (review §1–2; the
   flattening values are CHECKED). Repaired form: geometry is
   *derived relative to a declared evaluation*, and the derivation's
   terms must travel with it.

7. **A pseudometric determines participant identity.**
   *Refuted.* `d(B,C) = 0` with `B ≠ C` in the post's flattening
   geometry; generally, distance zero is an equivalence to quotient
   by, not an identity (review §3, G2 discussion). Any identification
   is a further step requiring its own justification (§12 is the
   finite form of the same warning).

8. **Euclidean realizability follows from metricity.**
   *Refuted minimally.* The 4-cycle metric is a metric with
   separation (PROVED, `dC4_*`) whose centered Gram matrix has
   `vᵀBv = -4 < 0` (PROVED in scaled-integer form,
   `gramC4_witness_neg`; CHECKED over ℚ in finite_checks (A)), so by
   Schoenberg's criterion it embeds in no Euclidean space. It also
   admits no isometric CAT(0) embedding (midpoint argument, paper §7:
   the diagonal's midpoint is forced to coincide with two distinct
   points). Repaired form: realizability is an extra, checkable
   condition (Gram PSD), not a corollary of the metric axioms.

9. **Asymptotic solvability implies finite solvability.**
   *Refuted as stated; repaired with the slack made explicit.*
   Asymptotic restriction `S ≾ T` permits a subexponential diagonal
   factor `D(r_m)` at every finite stage; no finite stage need be a
   restriction. §8 analysis: even the slice-rank route to an
   asymptotic obstruction needs tensor-power behaviour of slice rank
   (whose naive proof fails on mixed slice terms) — the inference is
   a theorem to prove, not a definition to unfold. Obligation O-2.

10. **Tensor rank measures description complexity.**
    *Refuted in both directions.* `D₃(n)` has rank `n` (literature)
    and a generating description of size `O(log n)`; a rank-1 tensor
    with generic coefficients has rank 1 and coefficient cost
    unbounded in the tensor's size parameters. Hence §9's rule: no
    identification of rank with `C*` without a proved bridge
    (obligation O-4). The §11 family is the positive control: there,
    description cost is settled by counting, not by any rank.

11. **Reconstruction capability implies minimality.**
    *Refuted by the oldest example in the package.* The naive 8-term
    decomposition reconstructs `M(2)`; Strassen's 7-term one is
    strictly better (both PROVED/CHECKED here). A construction gives
    an upper bound `U`, never optimality; optimality needs `U = L`
    (§9 framework).

12. **Successful compression establishes foundational descent.**
    *Not established; fenced.* §10's WSC controls (SUPPLIED numbers):
    two implementations "compressed" ~6,121× and ~124,762× while both
    already knew the generating rule. Compression of a *known*
    family's presentation measures the presentation, not a descent of
    foundations. The §11 separation (description 19 bits vs discovery
    500,000 probes) is the quantitative form of the same warning.

13. **A finite training sample establishes the correct generator.**
    *Refuted by §12's mechanism.* Two assignments agree on the
    observed emission `AA` and differ on the generator; in general a
    finite sample is consistent with every generator extending it.
    Repaired form: a sample plus a *declared generator class and a
    separation argument* can identify; the sample alone cannot.

14. **Agreement between occurrences establishes persistent identity.**
    *Refuted* — this is §12 verbatim (`false_identification`,
    PROVED): `Slot(0)Slot(0)` and `Slot(0)Slot(1)` emit identically
    under one assignment and differently under another. Identity of
    occurrences is a claim about the generating slots, and needs the
    distinguishing assignment (or a proof none exists on the declared
    demand), cf. projection obstruction / fiber constancy in the
    crosswalk.

15. **A checker can independently authorize itself.**
    *Refuted by the circularity fence (attack 3) and by repo
    discipline.* `boolWitness_circular` is the finite form: a
    certificate whose evaluation is the decision problem authorizes
    nothing. This package's own receipts follow the repo rule:
    `AuthorityEffect: None` everywhere; verification is by an
    independent kernel (Lean) and an independent implementation
    (Python), neither of which is the claimant.

16. **Every pseudometric is (close to) Euclidean / CAT(0).**
    Covered by attack 8: the smallest separating example has four
    points. Three points always embed in a tripod (and the
    equilateral 3-point Gram matrix is PSD, CHECKED (A4)); four is
    where metricity and Euclideanity come apart.
