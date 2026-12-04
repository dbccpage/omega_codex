/-
  WGOC-20260730 Round 4 — W1b AF/GTFDA non-implication bridge.

  ARCHITECTURAL DECISION (required by the round-4 brief).

  This module is a SEPARATE bridge, kept OUT of the `ProofPacketWGOC` roots.
  It does **not** import the GTFDA authority core into the quarantined WGOC
  packet graph. Reasons:

  1. `ProofPacketWGOC` is Mathlib-free and imports only Lean core + vendored
     `004_pcc_*`. Pulling `001_gt001_gtfda_authority_core` into a WGOC root
     would couple the observer-convergence quarantine to the CODA authority
     package and enlarge the import graph of every WGOC consumer.
  2. GTFDA itself is Mathlib-free (`import Std` only), so a true import is
     technically possible — but the quarantine story is load-bearing for the
     packet's evidence ceiling, not a technical accident.
  3. The authority-facing type is therefore restated **field-for-field** as
     `AFHaltGuards` / `AFIsAuth`, matching
     `GTFDA.HaltGuards` / `GTFDA.IsAuth` in
     `research_programs/001_coda/001_gt001_gtfda_authority_core.lean`.
     The non-implication is about the *shape* of the seven-guard conjunction,
     which is what the fence claims; it is not a claim that GTFDA's richer
     `Authority` structure has been discharged.

  Lake target: `ProofPacketWGOC_AF` (this file only).
  AuthorityEffect: None.
-/
import «004_wgoc_factorization»

namespace WGOC.AFSeparation

open WGOC
open WGOC.Amp3

/-- Field-identical restatement of `GTFDA.HaltGuards`
(`001_gt001_gtfda_authority_core.lean`). Not an import; see module header. -/
structure AFHaltGuards where
  accepted : Prop
  deterministic : Prop
  zeroResidualMass : Prop
  exhaustive : Prop
  skeletonPreserving : Prop
  noPendingLift : Prop
  noRefusal : Prop

/-- Field-identical restatement of `GTFDA.IsAuth`. -/
def AFIsAuth (guards : AFHaltGuards) : Prop :=
  guards.accepted ∧
    guards.deterministic ∧
    guards.zeroResidualMass ∧
    guards.exhaustive ∧
    guards.skeletonPreserving ∧
    guards.noPendingLift ∧
    guards.noRefusal

/-- **W1b.** Total `StableClaim` (here: every map out of the Amp3 carrier is
stable, by faithfulness of that observer) does **not** imply the seven-guard
authority predicate. Countermodel: Amp3 (every claim stable) + a guard record
with `accepted := False`.

This is the formal non-implication of the AFe fence: stability is the
structural kernel of authority, not authority. -/
theorem stable_does_not_imply_isAuth :
    ∃ (guards : AFHaltGuards),
      (∀ {Y : Type} (f : Fin 3 → Y), StableClaim M probe f) ∧
        ¬ AFIsAuth guards := by
  refine ⟨
    { accepted := False
      deterministic := True
      zeroResidualMass := True
      exhaustive := True
      skeletonPreserving := True
      noPendingLift := True
      noRefusal := True },
    ?_,
    ?_⟩
  · intro Y f
    exact every_claim_stable f
  · intro h
    exact h.1

/-- The same countermodel at the Fin-2 shape requested by the brief, using the
Amp3 faithful instance embedded via constant padding is unnecessary: the Fin 3
carrier already satisfies the brief's quantifier shape with `Fin 3 → Bool`.
Recorded for explicit cross-reference. -/
theorem stable_does_not_imply_isAuth_bool_claims :
    ∃ (guards : AFHaltGuards),
      (∀ f : Fin 3 → Bool, StableClaim M probe f) ∧ ¬ AFIsAuth guards := by
  refine ⟨
    { accepted := False
      deterministic := True
      zeroResidualMass := True
      exhaustive := True
      skeletonPreserving := True
      noPendingLift := True
      noRefusal := True },
    fun f => every_claim_stable f,
    fun h => h.1⟩

end WGOC.AFSeparation
