# Placement map — 003 Projection Obstruction into Aleph.Discovery (piece 1)

AuthorityEffect: None. Base `cf80c893245e0de65906f4d519d406d766444569`.
Relationship and verification status are separate fields throughout
(`CLAIM_LEDGER.tsv`); nothing below promotes a proposed relationship to a
verified one.

## Recommendation (followed, per Jeremy's standing instruction)

Build the finite fiber/report core first: it is the shared substrate of
010's fiber/quotient language (§4.3, §7.2–7.8), 110 set-theoretic fiber
descent, and 130 stop-bit fiber collisions, and every later piece
(gauge selection 020–050, descent 060, cochain dynamics 070) prices its
analytic Terms on top of a report/demand/fiber distinction. Owner
recovery (`OWNER_RECOVERY.md`, 39-file baseline subset of Aleph — fence:
not the whole estate) showed realized-image factorization already owned
five times over, so piece 1 builds only the residue.

## Built in piece 1: `Discovery/FiberDescent.lean`

Imports exactly `Aleph.Discovery.ObservationalAdequacy` (transitively
`TransformationDescent`, `0.0.0.0.3.Obstruction`,
`0.2.4.9.0.InstitutionRecovery`, `1.1.0.0.198.FiniteDistinction`).
No Mathlib, no Std import in the new file. Namespace
`Aleph.Discovery.FiberDescent` — Discovery-local pending review; the
natural canonical homes, if promoted, are `0.0.0.0.3.Obstruction`
(bridge, composition) and a refinement-order owner that does not yet
exist in the recovered baseline (join/greatest common coarsening has no
owner at all — deferred, see queue).

| Piece | Statement | Joins / extends | Relationship | Verification |
|---|---|---|---|---|
| `factors_iff_fiberConstant` | `Factors pi need ↔ FiberConstant pi need` given `Nonempty Q` | bridges `Aleph.Obstruction.Factors` ↔ `InstitutionalReasoning.FiberConstant` | exact bridge (statement-checked) | kernel-checked 4.35.0 |
| `fiberConstant_not_factors_empty_demand` | bridge fails without nonempty demand (empty carrier/unit report/empty demand) | boundary for above; cf. owned `empty_source_no_factors` | counterexample | kernel-checked, axiom-free |
| `no_obstruction_iff_fiberConstant` | no `O` pair anywhere iff fiber constancy | `Aleph.Obstruction.O` | exact | kernel-checked |
| `Refines`, `joint`, `refines_joint_of_refines_both` | joint = least distinguishing (coarsest) common refinement; kernel-intersection `joint_eq_iff` | new refinement preorder; kernel condition previously owned only as recovery iff (`side_recovery_iff`) | exact; direction checked (least, not greatest) | kernel-checked, axiom-free |
| `obstruction_of_refines`, `factors_of_refines` | obstruction persists under coarsening; factorization monotone under refinement | extends `Collision`/`postprocess_obstruction` owners | exact | kernel-checked |
| `refinement_destroys_obstruction` | converse false (const→id on Bool) | fence for above | counterexample | kernel-checked, axiom-free |
| `factors_joint_demand`, composition laws | joint-with-demand repair; demand/report post-composition | `Factors` calculus (previously unnamed) | exact | kernel-checked, axiom-free |
| `obstructionIn` + sound/complete | decidable exhaustive checker over listed carrier; fires on stop-bit, clean on identity | finite checker for 100 verification suite / 130 fixtures | exact for listed pairs | kernel-checked + `decide` cases |
| `exists_collision_of_report_fin_succ`, `stop_bit_obstruction`, `stop_bit_sharp`, `one_bit_side_insufficient` | pigeonhole `Fin (n+1) → Fin n`; injective demand obstructed; sharp at `n → n`; one Bool side bit insufficient on `Fin 3` | 130 stop-bit finite core; uses owned `dedupList`/`classCount` counting | exact finite core; 130 manuscript itself unfetched (fence) | kernel-checked |

What piece 1 does **not** establish: any analytic theorem of 010
(defect bounds Thm 5.1, quotient observability constant `K` Thm 7.9
beyond the MUSE-004 partial, minimax Thm 7.10–7.12), any statement of
110/130 as written in those manuscripts (unfetched), gauge selection
(020–050), presheaf descent (060), or dynamics (070–090). Those stay
priced as Terms / headline rows in the ledger.

## Where the rest fits (proposed, unverified relationships)

- **010 analytic core** (§3, §5, §6): stays manuscript-side; finite
  shadows enter Discovery only as exact-rational fixtures with Terms
  priced (Hamiltonian, trace norm, Taylor remainder). Best unmechanized
  finite candidate: Thm 5.16 cyclic-span onset certificate.
- **010 §7.4/§7.7/§7.8**: joint-kernel witnesses and quotient
  observability join `FiberDescent` + MUSE-004 Campaign B owners
  (`PO_MUSE004/`, do not duplicate); `Φ = |ℓω|` cycle shadow is in
  `controls_fiber.py` as exact construction witness.
- **020–050 gauge**: analytic-Term-priced; rational finite
  specializations (additivity countermodels, cycle fixtures) are
  Discovery candidates after fetch + owner check vs 010 Thm 4.2.
- **060 descent/presheaves**: finite descent core joins `FiberDescent`
  refinement order; cokernel-of-`[2]` integer/rational split is a
  finite-core fixture candidate.
- **070 higher-cell**: finite counterexamples (triangle, `(1,1,-2)`,
  zero-differential, Q vs `R_k`) are Discovery fixtures; dynamics
  analytic.
- **080/090**: claim-split on fetch; 080 finite-sum inequalities only
  inside their scope fence; `K = 24g²` open.
- **100 verification suite**: checker infrastructure joins
  `obstructionIn` pattern; content unknown until fetch.
- **110 fiber descent**: direct extension of piece 1 (target
  statements/countermodels, not a close — per parent README fragment).
- **120 indefinite split**: plane split finite shadow candidate;
  metric content analytic.
- **130 stop-bit**: piece 1 pigeonhole/checker is the substrate;
  witness-construction costs and undecidability transport (open) next.

## Ordered queue for pieces 2..n

0. **Fetch repair** (blocks statement-level ledger for 020–130):
   parent README → 110 → 130 → 060 → 020 → 070 → 050 → 100 → 120 →
   030/040 → 080/090 claim splits, README/ledger-first at pinned base,
   stop on 429. (Piece 1 hit GitHub MCP HTTP 429; see receipt.)
1. Piece 2: 110 + 130 statement-level build on `FiberDescent`
   (fiber-width necessary-and-sufficient, collision counting,
   realized-image type bridges — five unbridged owners found).
2. Piece 3: 060 finite descent + cokernel fixtures; refinement join
   (greatest common coarsening) if 060 needs it.
3. Piece 4: 020 countermodels + 050 cycle fixtures (rational gauge
   shadows); 030/040 classification statements priced.
4. Piece 5: 070 finite counterexamples; 010 Thm 5.16 certificate.
5. Piece 6: 080/090/100/120 after claim split; analytic Terms ledger
   closure for 010 §5/§7 (no proof claim without priced Terms).

## Piece 2 (2026-12-13): fetch-repair partial + `Discovery/FiberWidth.lean`

Fetch-repair hit GitHub 429 listing 080 after top-level listings for
110/130/060/020/070/050/100/120/030/040 at `cf80c893`; no bodies
fetched, statement-level ledger still owed (see NOTES_020_130.md).
Push of this piece was likewise blocked by the same hard stop; the
staged tree is ready to update PR #1274 when the limit clears.

`FiberWidth.lean` (25 theorems, imports exactly
`Aleph.Discovery.FiberDescent`, namespace
`Aleph.Discovery.FiberWidth`, Discovery-local pending review) is a
**reconstruction** of the 110/130 finite residue from owner recovery
§4.2/§4.3/§4.5, not a transcription (manuscripts unfetched):

| Piece | Statement | Joins / extends | Relationship | Verification |
|---|---|---|---|---|
| `realized_bijective_subtype`, `realized_bijective_image` | three realized-image presentations bijective | bridges `Obstruction.RealizedReportFiber`, `InstitutionalReasoning.Image`, subtype image (five presentations, three bridged) | exact bridge | kernel-checked 4.35.0 |
| `recoverable_iff_realized_decode`, `factors_iff_recoverable_of_nonempty_*`, `recoverable_not_factors_empty_demand` | total vs realized decoder coincide iff default demand value exists | `Factors`/`Recoverable` boundary | exact + counterexample | kernel-checked |
| `recoverable_joint_iff`, `factors_joint_iff`, `exists_bool_side_separates_pair` | side repair kernel criterion; local one-bit separation | extends `side_recovery_iff` to joint form | exact | kernel-checked |
| `fiber_list_length_le_of_side_fin`, `exists_side_fin_const_iff` | fiber-width necessity; constant width iff `m ≤ k ∧ (m=0 → k=0)` | stop-bit counting; empty boundary refutes naive `m ≤ k` | exact + boundary | kernel-checked |
| `collisionPairs` + zero/pos/le/stop-bit/identity/nil | ordered obstructed-pair counting tied to checker | 100/130 checker infrastructure | exact for listed pairs | kernel-checked + decide |
| `kernel_eq_of_refines_antisymm`, `factors_iff_refines`, `jointFamily` universal property + empty boundary | refinement order completion | piece-1 `Refines`/`joint` | exact; least-distinguishing direction checked | kernel-checked |

What piece 2 does **not** establish: any 110/130 manuscript statement
as written, witness-construction costs, undecidability transport
(open, BX-01), statement-level claims for 020–130, or the remaining
two realized-image presentations (`Anomalon.Reports.FibreQuot`,
`Observation.ObsQuotient` — not in the compiled dependency chain).

## Updated queue

0. Fetch-repair bodies (110/120 first — 2 files each; then 130, claim
   ledgers 060→020→070→050→030/040, 100 suite, 080/090 listing+ledger),
   stop on 429; push piece 2 to PR #1274.
1. Piece 3: 060 finite descent + cokernel-of-[2] fixtures (after fetch).
2. Piece 4: 020 countermodels + 050 cycle fixtures; 030/040 priced.
3. Piece 5: 070 finite counterexamples; 010 Thm 5.16 certificate.
4. Piece 6: 080/090/100/120 after claim split; analytic Terms closure.
