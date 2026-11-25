import Init
import ChalmersCore

/-!
# QualiaThreeWayVerdict: Three-Way Fork A/B/C Verdict & `UM-06` Qualia Pillar (`CH-12`, `UM-09`, `UM-06`)

Standalone Lean 4.33.0 module (`import Init`, `import ChalmersCore`, zero `Classical.choice`,
zero custom axioms, zero `sorry`, all public theorems strictly within `{propext, Quot.sound}`).

Consolidates and hardens the five verified M4 swarm certificates directly over
`Chalmers.Core.EnactedCarrierPi`, `PublicOperationalTracePi`, `ConstitutiveBridgeCandidate`,
`IntrinsicBundleLift`, `FirstPersonEncounterTerms`, `QualiaShadowView`, and
`LocalGlobalObstructionSchema`, while keeping `CH-11`, `UM-07`, `SD-08A`, `SD-08C`, and
`SD-08D` strictly `OPEN_BRIDGE` (metaphysical selection among Forks A, B, and C stays open):
1. **Fork A (Constitutive Bridge & 4 Adversarial Gates):** `publicly_grounded_bridge_cannot_separate_dark_twin`,
   `gradual_replacement_fading_qualia_requires_noticing_bridge_term`, and full
   `fork_a_four_gate_characterization` over `ConstitutiveBridgeCandidate` (`|V_0| = 2`,
   `|V \ V_0| = 2`) with individual gate-failure countermodels (`AB-PHEN-04`, `AB-PHEN-08`, `AB-PHEN-16`).
2. **Fork B (Russellian Non-Product Bundle Horn & Rigid Section Restriction):**
   `non_projectable_intrinsic_step_breaks_physical_determinism_or_signals`,
   `projectable_bundle_with_fiber_involution_admits_inverted_twin` (with non-product `twisted`
   6-state bundle `AB-PHEN-17`), `russellian_intrinsic_monism_blocks_product_typing_iff_quiddity_coupled`,
   and genuine non-shadowed `rigid_deterministic_lift_isomorphic_to_quotient_or_has_dead_states`
   (`Image(sec) =~ U` plus rigid `Fin 4 -> Fin 2` transient-stalk witness `AB-PHEN-18`).
3. **Adversarial Equivalence (`AB-PHEN-08`):** `disguised_acquaintance_index_is_equivalent_to_external_terms_row`.
4. **Fork C (Three-Way Exhaustion, Conditional Independence & `UM-06` 4th Pillar):**
   `phenomenal_presence_independent_of_public_operational_theory`,
   `first_person_encounter_terms_uniquely_close_stalk`,
   `qualia_three_way_exhaustion_and_conditional_independence_on_pi`, and
   `um06_four_pillar_qualia_stalk_and_local_global_obstruction`.
-/

set_option autoImplicit false

open Chalmers.Core

namespace Chalmers.QualiaThreeWayVerdict

-- ============================================================================
-- 1. Fork A: Public-Grounding Boundary, N-Step Replacement & 4-Gate Verdict
-- ============================================================================

theorem publicly_grounded_bridge_cannot_separate_dark_twin
    {Pi V X : Type} (c : ConstitutiveBridgeCandidate Pi V X)
    (hnc : NonCircularTerms c) (hflag : c.bridgePremiseSupplied = false) (pi : Pi) :
    (c.antecedent (pi, true) ↔ c.antecedent (pi, false)) ∧
    (CompatibleNullLift c.r c.s c.nullSet (pi, true) ↔
      CompatibleNullLift c.r c.s c.nullSet (pi, false)) := by
  have hpub : PubliclyGrounded c := hnc hflag
  exact ⟨hpub.2 pi, core_publicly_grounded_bridge_preserves_null_lifts c hpub pi⟩

theorem separation_requires_supplied_bridge_premise
    {Pi V X : Type} (c : ConstitutiveBridgeCandidate Pi V X)
    (hnc : NonCircularTerms c) (pi : Pi)
    (hsep : ¬ (CompatibleNullLift c.r c.s c.nullSet (pi, true) ↔
      CompatibleNullLift c.r c.s c.nullSet (pi, false))) :
    c.bridgePremiseSupplied = true ∧ c.r (pi, true) ≠ c.r (pi, false) := by
  have hflag : c.bridgePremiseSupplied = true := by
    cases hb : c.bridgePremiseSupplied with
    | false =>
        exact False.elim
          (hsep (core_publicly_grounded_bridge_preserves_null_lifts c (hnc hb) pi))
    | true => rfl
  refine ⟨hflag, ?_⟩
  intro hr
  apply hsep
  constructor
  · rintro ⟨p, hphys, hnull⟩
    have hcomp' : c.r (pi, false) = c.s p.phen :=
      hr.symm.trans ((congrArg c.r hphys.symm).trans p.compat)
    exact ⟨⟨(pi, false), p.phen, hcomp'⟩, rfl, hnull⟩
  · rintro ⟨p, hphys, hnull⟩
    have hcomp' : c.r (pi, true) = c.s p.phen :=
      hr.trans ((congrArg c.r hphys.symm).trans p.compat)
    exact ⟨⟨(pi, true), p.phen, hcomp'⟩, rfl, hnull⟩

structure EnactedReplacementChain (N : Nat) where
  base : EnactedCarrierPi
  enacted : isEnactedReflectivePi base = true
  phen : Fin (N + 1) → Bool
  startLit : phen ⟨0, Nat.zero_lt_succ N⟩ = true
  endDark : phen ⟨N, Nat.lt_succ_self N⟩ = false

def NoticingSync {N : Nat}
    (notice : EnactedCarrierPi × Bool → Bool) (ch : EnactedReplacementChain N) : Prop :=
  ∀ i j : Fin (N + 1), ch.phen i ≠ ch.phen j →
    notice (ch.base, ch.phen i) ≠ notice (ch.base, ch.phen j)

def CrossFiberNoticingTerm
    (notice : EnactedCarrierPi × Bool → Bool) (p : EnactedCarrierPi) : Prop :=
  notice (p, true) ≠ notice (p, false)

private theorem chain_endpoints_differ {N : Nat} (ch : EnactedReplacementChain N) :
    ch.phen ⟨0, Nat.zero_lt_succ N⟩ ≠ ch.phen ⟨N, Nat.lt_succ_self N⟩ := by
  intro h
  rw [ch.startLit, ch.endDark] at h
  cases h

theorem no_zero_step_replacement_chain : ¬ Nonempty (EnactedReplacementChain 0) := by
  intro ⟨ch⟩
  have h : true = false := ch.startLit.symm.trans ch.endDark
  cases h

private theorem bool_sep_injective
    {Y : Type} (f : Bool → Y) (hsep : f true ≠ f false) :
    ∀ a b : Bool, a ≠ b → f a ≠ f b := by
  intro a b
  cases a <;> cases b
  · intro h; exact False.elim (h rfl)
  · intro _ heq; exact hsep heq.symm
  · intro _; exact hsep
  · intro h; exact False.elim (h rfl)

theorem noticing_sync_iff_cross_fiber_term {N : Nat}
    (notice : EnactedCarrierPi × Bool → Bool) (ch : EnactedReplacementChain N) :
    NoticingSync notice ch ↔ CrossFiberNoticingTerm notice ch.base := by
  constructor
  · intro hsync
    have h := hsync ⟨0, Nat.zero_lt_succ N⟩ ⟨N, Nat.lt_succ_self N⟩ (chain_endpoints_differ ch)
    rw [ch.startLit, ch.endDark] at h
    exact h
  · intro hsep i j hij
    exact bool_sep_injective (fun b => notice (ch.base, b)) hsep (ch.phen i) (ch.phen j) hij

private def fadingPhen (n : Nat) (i : Fin (n + 1 + 1)) : Bool :=
  match i.val with
  | 0 => true
  | _ + 1 => false

private def fadingChain (p : EnactedCarrierPi)
    (hp : isEnactedReflectivePi p = true) (n : Nat) : EnactedReplacementChain (n + 1) where
  base := p
  enacted := hp
  phen := fadingPhen n
  startLit := rfl
  endDark := rfl

theorem gradual_replacement_fading_qualia_requires_noticing_bridge_term
    (notice : EnactedCarrierPi × Bool → Bool)
    (hfac : FactorsThrough Prod.fst notice)
    (p : EnactedCarrierPi) (hp : isEnactedReflectivePi p = true) (n : Nat) :
    ∃ ch : EnactedReplacementChain (n + 1),
      ch.base = p ∧
      ch.phen ⟨0, Nat.zero_lt_succ (n + 1)⟩ = true ∧
      ch.phen ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ n)⟩ = false ∧
      (∀ i : Fin (n + 1 + 1), isEnactedReflectivePi (ch.base, ch.phen i).1 = true) ∧
      (∀ i j : Fin (n + 1 + 1),
        notice (ch.base, ch.phen i) = notice (ch.base, ch.phen j)) ∧
      ¬ NoticingSync notice ch ∧
      ¬ CrossFiberNoticingTerm notice p ∧
      (NoticingSync notice ch ↔ CrossFiberNoticingTerm notice p) := by
  let ch := fadingChain p hp n
  have hpublic : ∀ a b : Bool, notice (p, a) = notice (p, b) :=
    fun a b => hfac (p, a) (p, b) rfl
  have hno : ¬ CrossFiberNoticingTerm notice p := by
    intro hcross
    exact hcross (hpublic true false)
  have hexact : NoticingSync notice ch ↔ CrossFiberNoticingTerm notice p :=
    noticing_sync_iff_cross_fiber_term notice ch
  refine ⟨ch, rfl, rfl, rfl, fun _ => hp, ?_, ?_, hno, hexact⟩
  · intro i j
    exact hpublic (ch.phen i) (ch.phen j)
  · intro hsync
    exact hno (hexact.mp hsync)

-- Four-element qualitative carrier `Qualia4` (`|V_0| = 2`, `|V \ V_0| = 2`)
inductive Qualia4 where
  | bot0
  | bot1
  | red
  | green
  deriving DecidableEq, Repr

def isNullQualia4 : Qualia4 → Prop
  | .bot0 => True
  | .bot1 => True
  | .red => False
  | .green => False

def sQualia4 : Qualia4 → Bool
  | .bot0 => false
  | .bot1 => false
  | .red => true
  | .green => true

def comparatorPiFlat : EnactedCarrierPi :=
  { piStarFlat with occRight := 0, carriedTouch := false, reflState := ⟨.direct, .direct⟩ }

def forkAPassingCandidate : ConstitutiveBridgeCandidate EnactedCarrierPi Qualia4 Bool where
  r ub := isEnactedReflectivePi ub.1 && ub.2
  s := sQualia4
  nullSet := isNullQualia4
  isComparator pi := isEnactedReflectivePi pi = false
  isEnacted pi := isEnactedReflectivePi pi = true
  antecedent ub := isEnactedReflectivePi ub.1 = true ∧ ub.2 = true
  bridgePremiseSupplied := true

-- Countermodel 1 (`AB-PHEN-04`): parity comparator triggers antecedent & exclusion
def comparatorFailingCandidate : ConstitutiveBridgeCandidate EnactedCarrierPi Qualia4 Bool where
  r ub := ub.2
  s := sQualia4
  nullSet := isNullQualia4
  isComparator pi := isEnactedReflectivePi pi = false
  isEnacted pi := isEnactedReflectivePi pi = true
  antecedent ub := ub.2 = true
  bridgePremiseSupplied := true

-- Countermodel 2 (`AB-PHEN-08`): singleton non-null fiber (`|V \ V_0| = 1`) fails `SurvivesNTBijection`
inductive SingletonLitQualia where
  | bot0
  | bot1
  | redOnly
  deriving DecidableEq, Repr

def isNullSingletonLit : SingletonLitQualia → Prop
  | .bot0 => True
  | .bot1 => True
  | .redOnly => False

def ntSingletonLitFailingCandidate :
    ConstitutiveBridgeCandidate EnactedCarrierPi SingletonLitQualia Bool where
  r ub := isEnactedReflectivePi ub.1 && ub.2
  s v := match v with | .bot0 => false | .bot1 => false | .redOnly => true
  nullSet := isNullSingletonLit
  isComparator pi := isEnactedReflectivePi pi = false
  isEnacted pi := isEnactedReflectivePi pi = true
  antecedent ub := isEnactedReflectivePi ub.1 = true ∧ ub.2 = true
  bridgePremiseSupplied := true

-- Countermodel 3 (`AB-PHEN-16`): designated null `.bot0` excluded while `.bot1` stays compatible
def sDesignatedNullOnly : Qualia4 → Bool
  | .bot0 => false
  | .bot1 => true
  | .red => true
  | .green => true

def designatedNullOnlyCandidate : ConstitutiveBridgeCandidate EnactedCarrierPi Qualia4 Bool where
  r ub := isEnactedReflectivePi ub.1 && ub.2
  s := sDesignatedNullOnly
  nullSet := isNullQualia4
  isComparator pi := isEnactedReflectivePi pi = false
  isEnacted pi := isEnactedReflectivePi pi = true
  antecedent ub := isEnactedReflectivePi ub.1 = true ∧ ub.2 = true
  bridgePremiseSupplied := true

theorem fork_a_four_gate_characterization :
    (NonCircularTerms forkAPassingCandidate ∧
      ExcludesTwoStateComparator forkAPassingCandidate ∧
      SurvivesNTBijection forkAPassingCandidate ∧
      AllNullQuantified forkAPassingCandidate ∧
      ¬ CompatibleNullLift forkAPassingCandidate.r forkAPassingCandidate.s
          forkAPassingCandidate.nullSet (piStarFlat, true) ∧
      CompatibleNullLift forkAPassingCandidate.r forkAPassingCandidate.s
          forkAPassingCandidate.nullSet (piStarFlat, false)) ∧
    ¬ ExcludesTwoStateComparator comparatorFailingCandidate ∧
    ¬ SurvivesNTBijection ntSingletonLitFailingCandidate ∧
    (designatedNullOnlyCandidate.r (piStarFlat, true) ≠
        designatedNullOnlyCandidate.s .bot0 ∧
      CompatibleNullLift designatedNullOnlyCandidate.r designatedNullOnlyCandidate.s
        designatedNullOnlyCandidate.nullSet (piStarFlat, true) ∧
      ¬ AllNullQuantified designatedNullOnlyCandidate) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro h; cases h
  · constructor
    · intro comp hcomp b hante
      have hc : isEnactedReflectivePi comp = false := hcomp
      have he : isEnactedReflectivePi comp = true := hante.1
      rw [hc] at he
      cases he
    · intro comp hcomp
      have hfalse : forkAPassingCandidate.r (comp, true) = false := by
        dsimp [forkAPassingCandidate]
        have hc : isEnactedReflectivePi comp = false := hcomp
        rw [hc]
        rfl
      exact ⟨⟨(comp, true), .bot0, hfalse⟩, rfl, trivial⟩
  · refine ⟨⟨.red, .green, (fun h => h), (fun h => h), by decide⟩, ?_, ?_⟩
    · intro σ _σInv _hbij hnull v hnv
      have hnsigma : ¬ forkAPassingCandidate.nullSet (σ v) := fun h => hnv ((hnull v).mp h)
      cases v with
      | bot0 => exact False.elim (hnv trivial)
      | bot1 => exact False.elim (hnv trivial)
      | red =>
          cases hsv : σ .red with
          | bot0 => exact False.elim (hnsigma (by rw [hsv]; trivial))
          | bot1 => exact False.elim (hnsigma (by rw [hsv]; trivial))
          | red => rfl
          | green => rfl
      | green =>
          cases hsv : σ .green with
          | bot0 => exact False.elim (hnsigma (by rw [hsv]; trivial))
          | bot1 => exact False.elim (hnsigma (by rw [hsv]; trivial))
          | red => rfl
          | green => rfl
    · intro τ τInv hbij hen hcomp pi b
      have he_eq : isEnactedReflectivePi (τ pi) = isEnactedReflectivePi pi := by
        cases h1 : isEnactedReflectivePi pi <;> cases h2 : isEnactedReflectivePi (τ pi)
        · rfl
        · have : isEnactedReflectivePi pi = true := (hen pi).mp h2
          rw [h1] at this; cases this
        · have : isEnactedReflectivePi (τ pi) = true := (hen pi).mpr h1
          rw [h2] at this; cases this
        · rfl
      have hr_eq : forkAPassingCandidate.r (τ pi, b) = forkAPassingCandidate.r (pi, b) := by
        dsimp [forkAPassingCandidate]
        rw [he_eq]
      constructor
      · rintro ⟨p, hphys, hnull⟩
        have hc : forkAPassingCandidate.r (τ pi, b) = forkAPassingCandidate.s p.phen :=
          hr_eq.trans ((congrArg forkAPassingCandidate.r hphys.symm).trans p.compat)
        exact ⟨⟨(τ pi, b), p.phen, hc⟩, rfl, hnull⟩
      · rintro ⟨p, hphys, hnull⟩
        have hc : forkAPassingCandidate.r (pi, b) = forkAPassingCandidate.s p.phen :=
          hr_eq.symm.trans ((congrArg forkAPassingCandidate.r hphys.symm).trans p.compat)
        exact ⟨⟨(pi, b), p.phen, hc⟩, rfl, hnull⟩
  · refine ⟨⟨.bot0, .bot1, trivial, trivial, by decide⟩, ?_⟩
    intro pi _ hante v0 hv0
    have hr : forkAPassingCandidate.r (pi, true) = true := by
      dsimp [forkAPassingCandidate]
      rw [hante.1]
      rfl
    have hs : forkAPassingCandidate.s v0 = false := by
      cases v0 with
      | bot0 => rfl
      | bot1 => rfl
      | red => exact False.elim hv0
      | green => exact False.elim hv0
    rw [hr, hs]
    decide
  · rintro ⟨p, hphys, hnull⟩
    have hc : (true : Bool) = forkAPassingCandidate.s p.phen :=
      ((congrArg forkAPassingCandidate.r hphys).symm.trans p.compat)
    cases hv : p.phen with
    | bot0 => rw [hv] at hc; cases hc
    | bot1 => rw [hv] at hc; cases hc
    | red => rw [hv] at hnull; exact hnull
    | green => rw [hv] at hnull; exact hnull
  · exact ⟨⟨(piStarFlat, false), .bot0, rfl⟩, rfl, trivial⟩
  · intro hcomp
    have hnot := hcomp.1 comparatorPiFlat
      (show isEnactedReflectivePi comparatorPiFlat = false by decide) true
    exact hnot rfl
  · intro hnt
    rcases hnt.1 with ⟨v1, v2, hv1, hv2, hne⟩
    cases v1 <;> cases v2
    all_goals first | exact hv1 trivial | exact hv2 trivial | exact hne rfl
  · dsimp [designatedNullOnlyCandidate, sDesignatedNullOnly]
    decide
  · exact ⟨⟨(piStarFlat, true), .bot1, rfl⟩, rfl, trivial⟩
  · intro hall
    have hneq := hall.2 piStarFlat
      (show isEnactedReflectivePi piStarFlat = true by decide)
      ⟨show isEnactedReflectivePi piStarFlat = true by decide, rfl⟩ .bot1 trivial
    exact hneq rfl

-- Negative witness (`F-01`): deceptive asymmetric readout `s .red = true, s .green = false`
-- passes the other three gates while failing `SurvivesNTBijection`.
def sDeceptiveRedGreen : Qualia4 → Bool
  | .bot0 => false
  | .bot1 => false
  | .red => true
  | .green => false

def deceptiveRedGreenCandidate : ConstitutiveBridgeCandidate EnactedCarrierPi Qualia4 Bool where
  r ub := isEnactedReflectivePi ub.1 && ub.2
  s := sDeceptiveRedGreen
  nullSet := isNullQualia4
  isComparator pi := isEnactedReflectivePi pi = false
  isEnacted pi := isEnactedReflectivePi pi = true
  antecedent ub := isEnactedReflectivePi ub.1 = true ∧ ub.2 = true
  bridgePremiseSupplied := true

def swapRedGreen : Qualia4 → Qualia4
  | .bot0 => .bot0
  | .bot1 => .bot1
  | .red => .green
  | .green => .red

theorem deceptive_red_green_candidate_rejected_by_survives_nt :
    NonCircularTerms deceptiveRedGreenCandidate ∧
    ExcludesTwoStateComparator deceptiveRedGreenCandidate ∧
    AllNullQuantified deceptiveRedGreenCandidate ∧
    ¬ SurvivesNTBijection deceptiveRedGreenCandidate := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; cases h
  · constructor
    · intro comp hcomp b hante
      have hc : isEnactedReflectivePi comp = false := hcomp
      have he : isEnactedReflectivePi comp = true := hante.1
      rw [hc] at he
      cases he
    · intro comp hcomp
      have hfalse : deceptiveRedGreenCandidate.r (comp, true) = false := by
        dsimp [deceptiveRedGreenCandidate]
        have hc : isEnactedReflectivePi comp = false := hcomp
        rw [hc]
        rfl
      exact ⟨⟨(comp, true), .bot0, hfalse⟩, rfl, trivial⟩
  · refine ⟨⟨.bot0, .bot1, trivial, trivial, by decide⟩, ?_⟩
    intro pi _ hante v0 hv0
    have hr : deceptiveRedGreenCandidate.r (pi, true) = true := by
      dsimp [deceptiveRedGreenCandidate]
      rw [hante.1]
      rfl
    have hs : deceptiveRedGreenCandidate.s v0 = false := by
      cases v0 with
      | bot0 => rfl
      | bot1 => rfl
      | red => exact False.elim hv0
      | green => exact False.elim hv0
    rw [hr, hs]
    decide
  · intro hnt
    have hbij : IsBijection swapRedGreen swapRedGreen := by
      constructor <;> intro x <;> cases x <;> rfl
    have hnull : ∀ v : Qualia4,
        deceptiveRedGreenCandidate.nullSet (swapRedGreen v) ↔
          deceptiveRedGreenCandidate.nullSet v := by
      intro v; cases v <;> exact Iff.rfl
    have hsym := hnt.2.1 swapRedGreen swapRedGreen hbij hnull .red (fun h => h)
    cases hsym

-- ============================================================================
-- 2. Fork B: Russellian Non-Product Bundle Horn & Rigid Section Restriction
-- ============================================================================

def BundleEdge {E U I O : Type} (b : IntrinsicBundleLift E U I O) (u : U) (i : I) (v : U) : Prop :=
  ∃ e, b.proj e = u ∧ b.proj (b.stepE e i) = v

def BundleAgrees {E U I O : Type} (b : IntrinsicBundleLift E U I O) (d : U → I → U) : Prop :=
  ∀ e i, b.proj (b.stepE e i) = d (b.proj e) i

private theorem step_respects {E U I O : Type} (b : IntrinsicBundleLift E U I O)
    (h : b.StepProjectable) (x y : E) (i : I) (p : b.proj x = b.proj y) :
    b.proj (b.stepE x i) = b.proj (b.stepE y i) :=
  (h x i).trans ((congrArg (fun z => b.stepU z i) p).trans (h y i).symm)

private theorem out_respects {E U I O : Type} (b : IntrinsicBundleLift E U I O)
    (h : b.OutProjectable) (x y : E) (p : b.proj x = b.proj y) :
    b.outE x = b.outE y :=
  (h x).trans ((congrArg b.outU p).trans (h y).symm)

theorem non_projectable_intrinsic_step_breaks_physical_determinism_or_signals
    {E U I O : Type} (b : IntrinsicBundleLift E U I O) (x y : E) (i : I)
    (p : b.proj x = b.proj y) (q : b.proj (b.stepE x i) ≠ b.proj (b.stepE y i)) :
    BundleEdge b (b.proj x) i (b.proj (b.stepE x i)) ∧
    BundleEdge b (b.proj x) i (b.proj (b.stepE y i)) ∧
    b.proj (b.stepE x i) ≠ b.proj (b.stepE y i) ∧
    (¬ b.StepProjectable) ∧ ¬ ∃ d, BundleAgrees b d := by
  refine ⟨⟨x, rfl, rfl⟩, ⟨y, p.symm, rfl⟩, q, fun h => q (step_respects b h x y i p), ?_⟩
  rintro ⟨d, h⟩
  exact q ((h x i).trans ((congrArg (fun z => d z i) p).trans (h y i).symm))

def bundleTrace {E U I O : Type} (b : IntrinsicBundleLift E U I O) (x : E) :
    List I → List (U × O)
  | [] => [(b.proj x, b.outE x)]
  | i :: w => (b.proj x, b.outE x) :: bundleTrace b (b.stepE x i) w

theorem bundle_trace_descends {E U I O : Type} (b : IntrinsicBundleLift E U I O)
    (hs : b.StepProjectable) (ho : b.OutProjectable) (x y : E)
    (p : b.proj x = b.proj y) (w : List I) :
    bundleTrace b x w = bundleTrace b y w := by
  induction w generalizing x y with
  | nil => simp only [bundleTrace, p, out_respects b ho x y p]
  | cons i w ih =>
      have next := ih (x := b.stepE x i) (y := b.stepE y i) (step_respects b hs x y i p)
      simp only [bundleTrace, p, out_respects b ho x y p, next]

def TwinLaw {E U I O : Type} (b : IntrinsicBundleLift E U I O) (t : E → E) : Prop :=
  ∀ x, t x ≠ x ∧ ∀ w, bundleTrace b (t x) w = bundleTrace b x w

/-- Minimal hypothesis form (`LA-06`): once `StepProjectable` and `OutProjectable` hold,
any fiber-preserving fixed-point-free endomap `t : E → E` yields `TwinLaw b t` without needing
an inverse `s` or `VerticalAuto` equivariance. -/
theorem fiber_preserving_fixed_point_free_admits_inverted_twin
    {E U I O : Type} (b : IntrinsicBundleLift E U I O) (t : E → E)
    (hs : b.StepProjectable) (ho : b.OutProjectable)
    (hproj : ∀ e : E, b.proj (t e) = b.proj e)
    (hm : ∀ x, t x ≠ x) : TwinLaw b t :=
  fun x => ⟨hm x, bundle_trace_descends b hs ho (t x) x (hproj x)⟩

theorem projectable_bundle_with_fiber_involution_admits_inverted_twin
    {E U I O : Type} (b : IntrinsicBundleLift E U I O) (t s : E → E)
    (hs : b.StepProjectable) (ho : b.OutProjectable) (hv : b.VerticalAuto t s)
    (hm : ∀ x, t x ≠ x) : TwinLaw b t :=
  fiber_preserving_fixed_point_free_admits_inverted_twin b t hs ho hv.2.1 hm

inductive TwistedSite where
  | a | b | c | d | e | f
  deriving DecidableEq, Repr

def siteBase : TwistedSite → Bool
  | .a => false
  | .b => false
  | _ => true

def siteStep : TwistedSite → Unit → TwistedSite
  | .a, _ => .c
  | .b, _ => .d
  | .c, _ => .b
  | .d, _ => .a
  | .e, _ => .b
  | .f, _ => .a

def siteSpin : TwistedSite → TwistedSite
  | .a => .b
  | .b => .a
  | .c => .d
  | .d => .c
  | .e => .f
  | .f => .e

def twistedBundle : IntrinsicBundleLift TwistedSite Bool Unit Bool where
  proj := siteBase
  stepE := siteStep
  stepU := fun u _ => !u
  outE := siteBase
  outU := id
  surj u := match u with | false => ⟨.a, rfl⟩ | true => ⟨.c, rfl⟩

private theorem site_small_collision (x y z : TwistedSite)
    (hx : siteBase x = false) (hy : siteBase y = false) (hz : siteBase z = false) :
    x = y ∨ x = z ∨ y = z := by
  have dich (v : TwistedSite) (h : siteBase v = false) : v = .a ∨ v = .b := by
    cases v <;> simp_all [siteBase]
  rcases dich x hx with h1 | h1 <;> rcases dich y hy with h2 | h2 <;>
    rcases dich z hz with h3 | h3 <;> simp [h1, h2, h3]

theorem twisted_non_product_bundle_admits_deck_inversion :
    twistedBundle.StepProjectable ∧
    twistedBundle.OutProjectable ∧
    twistedBundle.VerticalAuto siteSpin siteSpin ∧
    TwinLaw twistedBundle siteSpin ∧
    (∀ (F : Type) (enc : TwistedSite → Bool × F) (dec : Bool × F → TwistedSite),
      (∀ x, dec (enc x) = x) → (∀ p, enc (dec p) = p) →
      (∀ x, (enc x).1 = twistedBundle.proj x) → False) := by
  have hs : twistedBundle.StepProjectable := by intro x i; cases x <;> rfl
  have ho : twistedBundle.OutProjectable := fun _ => rfl
  have hv : twistedBundle.VerticalAuto siteSpin siteSpin := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · intro x; cases x <;> rfl
    · intro x; cases x <;> rfl
    · intro x; cases x <;> rfl
    · intro x i; cases x <;> rfl
    · intro x; cases x <;> rfl
  have hmove : ∀ x, siteSpin x ≠ x := by intro x; cases x <;> decide
  refine ⟨hs, ho, hv,
    projectable_bundle_with_fiber_involution_admits_inverted_twin
      twistedBundle siteSpin siteSpin hs ho hv hmove, ?_⟩
  intro F enc dec left right over
  let lower := fun x : TwistedSite => dec (false, (enc x).2)
  have low (x : TwistedSite) : siteBase (lower x) = false := by
    have hf := congrArg (fun z : Bool × F => z.1) (right (false, (enc x).2))
    exact (over (lower x)).symm.trans hf
  have inj (x y : TwistedSite) (hbase : siteBase x = siteBase y) (h : lower x = lower y) :
      x = y := by
    have hp := ((right (false, (enc x).2)).symm.trans (congrArg enc h)).trans
      (right (false, (enc y).2))
    have hsnd := congrArg (fun z : Bool × F => z.2) hp
    have he : enc x = enc y := Prod.ext ((over x).trans (hbase.trans (over y).symm)) hsnd
    exact (left x).symm.trans ((congrArg dec he).trans (left y))
  rcases site_small_collision _ _ _ (low .c) (low .d) (low .e) with h | h | h
  · exact TwistedSite.noConfusion (inj .c .d rfl h)
  · exact TwistedSite.noConfusion (inj .c .e rfl h)
  · exact TwistedSite.noConfusion (inj .d .e rfl h)

def CarrierFactors {A : Type} (view : A → EnactedCarrierPi) (allow : A → Prop) : Prop :=
  ∃ p : EnactedCarrierPi → Prop, ∀ x, allow x ↔ p (view x)

def CarrierStable {A : Type} (view : A → EnactedCarrierPi) (allow : A → Prop) : Prop :=
  ∀ x y, view x = view y → (allow x ↔ allow y)

theorem carrier_factors_iff_stable {A : Type}
    (view : A → EnactedCarrierPi) (allow : A → Prop) :
    CarrierFactors view allow ↔ CarrierStable view allow := by
  constructor
  · rintro ⟨p, hp⟩ x y h
    have m : p (view x) ↔ p (view y) := by rw [h]
    exact (hp x).trans (m.trans (hp y).symm)
  · intro s
    refine ⟨fun c => ∃ x, view x = c ∧ allow x, ?_⟩
    intro x
    constructor
    · intro hx; exact ⟨x, rfl, hx⟩
    · rintro ⟨y, hy, ay⟩; exact (s y x hy).mp ay

def TrivialVertical {E U I O : Type} (b : IntrinsicBundleLift E U I O) : Prop :=
  ∀ t s, b.VerticalAuto t s → ∀ x, t x = x

def QuiddityCoupled {E Q : Type} (label : E → Q) (view : Q → EnactedCarrierPi)
    (allow : Q → Prop) : Prop :=
  ¬ CarrierFactors (fun x => view (label x)) (fun x => allow (label x))

def StrongBlock {E U I O Q : Type} (b : IntrinsicBundleLift E U I O) (label : E → Q)
    (view : Q → EnactedCarrierPi) (allow : Q → Prop) : Prop :=
  TrivialVertical b ∧ ¬ CarrierStable (fun x => view (label x)) (fun x => allow (label x))

theorem russellian_intrinsic_monism_blocks_product_typing_iff_quiddity_coupled
    {E U I O Q : Type} (b : IntrinsicBundleLift E U I O) (label : E → Q)
    (view : Q → EnactedCarrierPi) (allow : Q → Prop) :
    StrongBlock b label view allow ↔ TrivialVertical b ∧ QuiddityCoupled label view allow := by
  have eqv := carrier_factors_iff_stable (fun x => view (label x)) (fun x => allow (label x))
  constructor
  · rintro ⟨rig, bad⟩
    exact ⟨rig, fun h => bad (eqv.mp h)⟩
  · rintro ⟨rig, bad⟩
    exact ⟨rig, fun h => bad (eqv.mpr h)⟩

inductive QuiddityMark where
  | point | tick | tock
  deriving DecidableEq, Repr

def benchBundle : IntrinsicBundleLift QuiddityMark QuiddityMark Unit Unit where
  proj := id
  stepE m _ := match m with | .point => .point | .tick => .tock | .tock => .tick
  stepU m _ := match m with | .point => .point | .tick => .tock | .tock => .tick
  outE _ := ()
  outU _ := ()
  surj u := ⟨u, rfl⟩

def benchView (_ : QuiddityMark) : EnactedCarrierPi := piStarFlat

def benchEligible (m : QuiddityMark) : Prop := m = .point

theorem rigid_intrinsic_bundle_criterion_and_comparator_separation :
    StrongBlock benchBundle id benchView benchEligible ∧
    (∀ (d : EnactedCarrierPi → Unit → EnactedCarrierPi) (r : EnactedCarrierPi → Bool),
      let doubled : IntrinsicBundleLift (EnactedCarrierPi × Bool) EnactedCarrierPi Unit Bool :=
        { proj := Prod.fst
          stepE := fun x i => (d x.1 i, x.2)
          stepU := d
          outE := fun x => r x.1
          outU := r
          surj := fun u => ⟨(u, false), rfl⟩ }
      doubled.StepProjectable ∧ doubled.OutProjectable ∧
      doubled.VerticalAuto (fun x => (x.1, !x.2)) (fun x => (x.1, !x.2)) ∧
      TwinLaw doubled (fun x => (x.1, !x.2))) := by
  refine ⟨⟨fun _ _ hv x => hv.2.1 x, ?_⟩, ?_⟩
  · intro hstab
    have hcomp := (hstab .point .tick rfl).mp rfl
    cases hcomp
  · intro d r
    let doubled : IntrinsicBundleLift (EnactedCarrierPi × Bool) EnactedCarrierPi Unit Bool :=
      { proj := Prod.fst
        stepE := fun x i => (d x.1 i, x.2)
        stepU := d
        outE := fun x => r x.1
        outU := r
        surj := fun u => ⟨(u, false), rfl⟩ }
    have hs : doubled.StepProjectable := fun _ _ => rfl
    have ho : doubled.OutProjectable := fun _ => rfl
    have hv : doubled.VerticalAuto (fun x => (x.1, !x.2)) (fun x => (x.1, !x.2)) := by
      refine ⟨⟨?_, ?_⟩, (fun _ => rfl), (fun _ _ => rfl), (fun _ => rfl)⟩
      · intro x; cases x with | mk u b => cases b <;> rfl
      · intro x; cases x with | mk u b => cases b <;> rfl
    have hm : ∀ x : EnactedCarrierPi × Bool, (x.1, !x.2) ≠ x := by
      intro x; cases x with | mk u b => cases b <;> intro h <;> cases h
    exact ⟨hs, ho, hv, projectable_bundle_with_fiber_involution_admits_inverted_twin
      doubled (fun x => (x.1, !x.2)) (fun x => (x.1, !x.2)) hs ho hv hm⟩

-- Packet 03 (`AB-PHEN-18`): Single-section `Image(s) =~ U` dark copy & rigid `Fin 4 -> Fin 2`
structure Iso (A B : Type) where
  toFun : A → B
  invFun : B → A
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

def sectionSubtype {E U : Type} (sec : U → E) : Type :=
  { e : E // ∃ u : U, sec u = e }

def sectionToU {E U I O : Type} (L : IntrinsicBundleLift E U I O)
    (sec : U → E) (e : sectionSubtype sec) : U := L.proj e.val

def sectionFromU {E U : Type} (sec : U → E) (u : U) : sectionSubtype sec :=
  ⟨sec u, ⟨u, rfl⟩⟩

def sectionStepE {E U I O : Type} (L : IntrinsicBundleLift E U I O)
    (sec : U → E) (hstep : ∀ u i, L.stepE (sec u) i = sec (L.stepU u i))
    (e : sectionSubtype sec) (i : I) : sectionSubtype sec :=
  ⟨L.stepE e.val i, by
    rcases e.property with ⟨u, hu⟩
    refine ⟨L.stepU u i, ?_⟩
    rw [← hu, hstep u i]⟩

private theorem fin2_cases (u : Fin 2) : u = 0 ∨ u = 1 := by
  rcases u with ⟨v, hv⟩
  cases v with
  | zero => exact Or.inl (Fin.ext rfl)
  | succ v =>
      cases v with
      | zero => exact Or.inr (Fin.ext rfl)
      | succ v => omega

private theorem fin4_cases (e : Fin 4) : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by
  rcases e with ⟨v, hv⟩
  cases v with
  | zero => exact Or.inl (Fin.ext rfl)
  | succ v =>
      cases v with
      | zero => exact Or.inr (Or.inl (Fin.ext rfl))
      | succ v =>
          cases v with
          | zero => exact Or.inr (Or.inr (Or.inl (Fin.ext rfl)))
          | succ v =>
              cases v with
              | zero => exact Or.inr (Or.inr (Or.inr (Fin.ext rfl)))
              | succ v => omega

def p4 : Fin 4 → Fin 2 := fun e => ⟨e.val % 2, Nat.mod_lt e.val (by decide : 0 < 2)⟩

def stepE4 : Fin 4 → Fin 2 → Fin 4
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩, ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩, ⟨0, _⟩ => ⟨3, by decide⟩
  | ⟨3, _⟩, ⟨0, _⟩ => ⟨2, by decide⟩
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩, ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨3, _⟩, ⟨1, _⟩ => ⟨1, by decide⟩

def stepU4 : Fin 2 → Fin 2 → Fin 2
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩, ⟨0, _⟩ => ⟨0, by decide⟩
  | u, _ => u

def finiteSec4 : Fin 2 → Fin 4
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩

def finiteRigidLift : IntrinsicBundleLift (Fin 4) (Fin 2) (Fin 2) Unit where
  proj := p4
  stepE := stepE4
  stepU := stepU4
  outE := fun _ => ()
  outU := fun _ => ()
  surj u := by
    rcases fin2_cases u with rfl | rfl
    · exact ⟨0, Fin.ext rfl⟩
    · exact ⟨1, Fin.ext rfl⟩

private theorem finiteRigidLift_vertical_trivial : TrivialVertical finiteRigidLift := by
  intro t s hv
  have h01 : t 0 = 0 := by
    have hcomm := hv.2.2.1 0 1
    have hp : p4 (t 0) = p4 0 := hv.2.1 0
    have hs0 : finiteRigidLift.stepE 0 1 = 0 := rfl
    rw [hs0] at hcomm
    rcases fin4_cases (t 0) with h | h | h | h
    · exact h
    · rw [h] at hp; exact absurd hp (by decide)
    · have hst : finiteRigidLift.stepE (t 0) 1 = 0 := by rw [h]; rfl
      rw [hst] at hcomm
      exact hcomm.symm
    · rw [h] at hp; exact absurd hp (by decide)
  have h11 : t 1 = 1 := by
    have hcomm := hv.2.2.1 1 1
    have hp : p4 (t 1) = p4 1 := hv.2.1 1
    have hs1 : finiteRigidLift.stepE 1 1 = 1 := rfl
    rw [hs1] at hcomm
    rcases fin4_cases (t 1) with h | h | h | h
    · rw [h] at hp; exact absurd hp (by decide)
    · exact h
    · rw [h] at hp; exact absurd hp (by decide)
    · have hst : finiteRigidLift.stepE (t 1) 1 = 1 := by rw [h]; rfl
      rw [hst] at hcomm
      exact hcomm.symm
  have h22 : t 2 = 2 := by
    have hp : p4 (t 2) = p4 2 := hv.2.1 2
    rcases fin4_cases (t 2) with h | h | h | h
    · have hinj : (2 : Fin 4) = 0 := by
        calc
          (2 : Fin 4) = s (t 2) := (hv.1.1 2).symm
          _ = s (t 0) := by rw [h, h01]
          _ = 0 := hv.1.1 0
      exact absurd hinj (by decide)
    · rw [h] at hp; exact absurd hp (by decide)
    · exact h
    · rw [h] at hp; exact absurd hp (by decide)
  have h33 : t 3 = 3 := by
    have hp : p4 (t 3) = p4 3 := hv.2.1 3
    rcases fin4_cases (t 3) with h | h | h | h
    · rw [h] at hp; exact absurd hp (by decide)
    · have hinj : (3 : Fin 4) = 1 := by
        calc
          (3 : Fin 4) = s (t 3) := (hv.1.1 3).symm
          _ = s (t 1) := by rw [h, h11]
          _ = 1 := hv.1.1 1
      exact absurd hinj (by decide)
    · rw [h] at hp; exact absurd hp (by decide)
    · exact h
  intro x
  rcases fin4_cases x with rfl | rfl | rfl | rfl
  · exact h01
  · exact h11
  · exact h22
  · exact h33

/-- Scope note (`LA-05`): on `sectionSubtype sec`, `hsec` and `hstep` alone force step
compatibility with `L.stepU`, without requiring `L.StepProjectable` on off-section states. -/
theorem rigid_deterministic_lift_isomorphic_to_quotient_or_has_dead_states :
    (∀ {E U I O : Type} (L : IntrinsicBundleLift E U I O) (sec : U → E),
      L.HasSection sec → (hstep : ∀ u i, L.stepE (sec u) i = sec (L.stepU u i)) →
      L.OutProjectable →
      Nonempty (Iso (sectionSubtype sec) U) ∧
      (∀ (e : sectionSubtype sec) (i : I),
        sectionToU L sec (sectionStepE L sec hstep e i) = L.stepU (sectionToU L sec e) i) ∧
      (∀ e : sectionSubtype sec, L.outE e.val = L.outU (sectionToU L sec e))) ∧
    (finiteRigidLift.StepProjectable ∧
      finiteRigidLift.OutProjectable ∧
      TrivialVertical finiteRigidLift ∧
      finiteRigidLift.HasSection finiteSec4 ∧
      (∀ u i, finiteRigidLift.stepE (finiteSec4 u) i = finiteSec4 (finiteRigidLift.stepU u i)) ∧
      (∀ u : Fin 2, ∃ e1 e2 : Fin 4, e1 ≠ e2 ∧ finiteRigidLift.proj e1 = u ∧ finiteRigidLift.proj e2 = u) ∧
      (finiteRigidLift.stepE 2 1 = finiteSec4 0 ∧ finiteRigidLift.stepE 3 1 = finiteSec4 1 ∧
        (¬ ∃ u : Fin 2, finiteSec4 u = 2) ∧ (¬ ∃ u : Fin 2, finiteSec4 u = 3))) := by
  constructor
  · intro E U I O L sec hsec hstep hOut
    refine ⟨⟨⟨sectionToU L sec, sectionFromU sec, ?_, ?_⟩⟩, ?_, ?_⟩
    · intro e
      rcases e with ⟨e, ⟨u, hu⟩⟩
      apply Subtype.ext
      dsimp [sectionFromU, sectionToU]
      have hp : L.proj e = u := by rw [← hu, hsec u]
      rw [hp, hu]
    · intro u; exact hsec u
    · intro e i
      rcases e with ⟨e, ⟨u, hu⟩⟩
      dsimp [sectionToU, sectionStepE]
      rw [← hu, hstep u i, hsec (L.stepU u i), hsec u]
    · intro e; exact hOut e.val
  · refine ⟨?_, fun _ => rfl, finiteRigidLift_vertical_trivial, ?_, ?_, ?_,
      rfl, rfl, ?_, ?_⟩
    · intro e i
      rcases fin4_cases e with rfl | rfl | rfl | rfl <;>
        rcases fin2_cases i with rfl | rfl <;> decide
    · intro u; rcases fin2_cases u with rfl | rfl <;> decide
    · intro u i; rcases fin2_cases u with rfl | rfl <;>
        rcases fin2_cases i with rfl | rfl <;> decide
    · intro u
      rcases fin2_cases u with rfl | rfl
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨1, 3, by decide, by decide, by decide⟩
    · rintro ⟨u, hu⟩; rcases fin2_cases u with rfl | rfl <;> exact absurd hu (by decide)
    · rintro ⟨u, hu⟩; rcases fin2_cases u with rfl | rfl <;> exact absurd hu (by decide)

-- ============================================================================
-- 3. Adversarial Equivalence: Disguised Acquaintance Index vs. External Terms
-- ============================================================================

def SeparatingPredicate {U : Type} (P : U × Bool → Prop) : Prop :=
  ∀ u : U, P (u, true) ∧ ¬ P (u, false)

def RelabelInvariantPredicate {U : Type} (P : U × Bool → Prop) : Prop :=
  ∀ (σ σInv : U → U), IsBijection σ σInv →
    ∀ u : U, ∀ b : Bool, P (σ u, b) ↔ P (u, b)

private def encFromBool (b : Bool) : FirstPersonEncounterTerms where
  sealedAccountConfirmed := b
  excludesTwoStateComparator := b
  allNullExcluded := b

/-- Scope note (`LA-07`, `LA-10`): `SeparatingPredicate P` already forces `P (u, b) ↔ b = true`
(so it entails `RelabelInvariantPredicate P`), and `FirstPersonEncounterTerms` is an
external 3-bit witness carrier where `T u` tracks `sealedAccountConfirmed`. -/
theorem separating_predicate_implies_relabel_invariant {U : Type} (P : U × Bool → Prop)
    (hsep : SeparatingPredicate P) : RelabelInvariantPredicate P := by
  intro σ _σInv _hbij u b
  cases b with
  | false => exact ⟨fun h => False.elim ((hsep (σ u)).2 h), fun h => False.elim ((hsep u).2 h)⟩
  | true => exact ⟨fun _ => (hsep u).1, fun _ => (hsep (σ u)).1⟩

theorem disguised_acquaintance_index_is_equivalent_to_external_terms_row
    {U : Type} (P : U × Bool → Prop) :
    (SeparatingPredicate P ∧ RelabelInvariantPredicate P) ↔
    (∃ T : U → FirstPersonEncounterTerms,
      (∀ u : U, (T u).sealedAccountConfirmed = true) ∧
      (∀ u : U, ∀ b : Bool, P (u, b) ↔ (T u).sealedAccountConfirmed = b)) := by
  constructor
  · intro ⟨hsep, _⟩
    refine ⟨fun _ => encFromBool true, fun _ => rfl, ?_⟩
    intro u b
    cases b with
    | false =>
        constructor
        · intro hp; exact False.elim ((hsep u).2 hp)
        · intro h; cases h
    | true =>
        constructor
        · intro _; rfl
        · intro _; exact (hsep u).1
  · intro ⟨T, hT_true, hT_iff⟩
    constructor
    · intro u
      constructor
      · rw [hT_iff u true, hT_true u]
      · rw [hT_iff u false, hT_true u]; intro h; cases h
    · intro σ _σInv _hbij u b
      rw [hT_iff (σ u) b, hT_iff u b, hT_true (σ u), hT_true u]

-- ============================================================================
-- 4. Fork C: Three-Way Exhaustion, Independence & `UM-06` 4th-Pillar Closure
-- ============================================================================

def fullPublicTrace (pi : EnactedCarrierPi) : PublicOperationalTracePi :=
  publicOperationalTracePi fullShadowTerms pi

def PublicTraceFit (pi : EnactedCarrierPi) (t : PublicOperationalTracePi) : Prop :=
  t.qm = (fullPublicTrace pi).qm ∧
  t.sr = (fullPublicTrace pi).sr ∧
  t.gr = (fullPublicTrace pi).gr ∧
  t.mind = (fullPublicTrace pi).mind

def PublicOperationalTheoryPi (pi : EnactedCarrierPi) : Prop :=
  isEnactedReflectivePi pi = true ∧ ∃ t : PublicOperationalTracePi, PublicTraceFit pi t

def piQualiaModel (pi : EnactedCarrierPi) (bit : Bool) : QualiaShadowView where
  publicTrace := fullPublicTrace pi
  enactedStalkPresent := bit

private theorem qualia_view_eq {x y : QualiaShadowView}
    (ht : x.publicTrace = y.publicTrace)
    (hb : x.enactedStalkPresent = y.enactedStalkPresent) : x = y := by
  cases x; cases y; cases ht; cases hb; rfl

/-- Scope note (`LA-04`): the trace-splitting witnesses `piQualiaModel pi true` /
`piQualiaModel pi false` do not depend on `PublicOperationalTheoryPi pi` (shown directly
by `phenomenal_presence_independent_unrestricted`), while `PublicOperationalTheoryPi pi`
restricts the enacted theorem statement away from `comparatorPiFlat`. -/
theorem phenomenal_presence_independent_unrestricted (pi : EnactedCarrierPi) :
    ∃ M_pos M_zero : QualiaShadowView,
      M_pos.publicTrace = fullPublicTrace pi ∧
      M_zero.publicTrace = fullPublicTrace pi ∧
      M_pos.publicTrace = M_zero.publicTrace ∧
      M_pos.enactedStalkPresent = true ∧
      M_zero.enactedStalkPresent = false ∧
      (¬ ∃ readout : PublicOperationalTracePi → Bool,
        readout M_pos.publicTrace = M_pos.enactedStalkPresent ∧
        readout M_zero.publicTrace = M_zero.enactedStalkPresent) := by
  refine ⟨piQualiaModel pi true, piQualiaModel pi false, rfl, rfl, rfl, rfl, rfl, ?_⟩
  rintro ⟨readout, hPos, hZero⟩
  have bad : true = false := hPos.symm.trans hZero
  cases bad

theorem phenomenal_presence_independent_of_public_operational_theory
    (pi : EnactedCarrierPi) (h : PublicOperationalTheoryPi pi) :
    isEnactedReflectivePi pi = true ∧
    (∃ t : PublicOperationalTracePi, PublicTraceFit pi t) ∧
    ∃ M_pos M_zero : QualiaShadowView,
      M_pos.publicTrace = fullPublicTrace pi ∧
      M_zero.publicTrace = fullPublicTrace pi ∧
      M_pos.publicTrace = M_zero.publicTrace ∧
      M_pos.enactedStalkPresent = true ∧
      M_zero.enactedStalkPresent = false ∧
      (¬ ∃ readout : PublicOperationalTracePi → Bool,
        readout M_pos.publicTrace = M_pos.enactedStalkPresent ∧
        readout M_zero.publicTrace = M_zero.enactedStalkPresent) :=
  ⟨h.1, h.2, phenomenal_presence_independent_unrestricted pi⟩

def ClosedSelectionFlat (m : QualiaShadowView) : Prop :=
  m.publicTrace = fullPublicTrace piStarFlat ∧
  m.enactedStalkPresent = (projectQualia fullShadowTerms closedEncounterTerms piStarFlat).enactedStalkPresent

theorem first_person_encounter_terms_uniquely_close_stalk :
    PublicOperationalTheoryPi piStarFlat ∧
    (projectQualia fullShadowTerms closedEncounterTerms piStarFlat = piQualiaModel piStarFlat true) ∧
    (projectQualia fullShadowTerms publicOnlyEncounterTerms piStarFlat = piQualiaModel piStarFlat false) ∧
    (projectQualia fullShadowTerms closedEncounterTerms comparatorPiFlat).enactedStalkPresent = false ∧
    closedEncounterTerms.closesStalk piStarFlat = true ∧
    closedEncounterTerms.closesStalk comparatorPiFlat = false ∧
    (∀ m : QualiaShadowView, ClosedSelectionFlat m ↔ m = piQualiaModel piStarFlat true) := by
  have hPub : PublicOperationalTheoryPi piStarFlat :=
    ⟨by decide, fullPublicTrace piStarFlat, rfl, rfl, rfl, rfl⟩
  have hClosed : projectQualia fullShadowTerms closedEncounterTerms piStarFlat =
      piQualiaModel piStarFlat true := by
    apply qualia_view_eq rfl (by decide)
  have hPubOnly : projectQualia fullShadowTerms publicOnlyEncounterTerms piStarFlat =
      piQualiaModel piStarFlat false := by
    apply qualia_view_eq rfl (by decide)
  refine ⟨hPub, hClosed, hPubOnly, by decide, by decide, by decide, ?_⟩
  intro m
  have hb : (projectQualia fullShadowTerms closedEncounterTerms piStarFlat).enactedStalkPresent = true :=
    congrArg QualiaShadowView.enactedStalkPresent hClosed
  constructor
  · intro hm
    exact qualia_view_eq hm.1 (hm.2.trans hb)
  · intro hm
    cases hm
    exact ⟨rfl, hb.symm⟩

structure ExtensionPi where
  State : Type
  carrier : State → EnactedCarrierPi
  present : State → Bool

def HasForkAOnPi (E : ExtensionPi) : Prop :=
  (∃ s : E.State, isEnactedReflectivePi (E.carrier s) = true) ∧
  ∃ (V X : Type) (c : ConstitutiveBridgeCandidate EnactedCarrierPi V X),
    NonCircularTerms c ∧
    ExcludesTwoStateComparator c ∧
    SurvivesNTBijection c ∧
    AllNullQuantified c ∧
    c.bridgePremiseSupplied = true ∧
    (∀ pi : EnactedCarrierPi, c.isEnacted pi ↔ isEnactedReflectivePi pi = true) ∧
    (∀ pi : EnactedCarrierPi, c.isComparator pi ↔ isEnactedReflectivePi pi = false) ∧
    (∀ s : E.State, isEnactedReflectivePi (E.carrier s) = true →
      c.antecedent (E.carrier s, true) ∧
      ¬ CompatibleNullLift c.r c.s c.nullSet (E.carrier s, true) ∧
      E.present s = true) ∧
    (∀ s : E.State, isEnactedReflectivePi (E.carrier s) = false →
      E.present s = false)

def unrestrictedProductExtension : ExtensionPi where
  State := EnactedCarrierPi × Bool
  carrier := Prod.fst
  present := Prod.snd

def forkALitExtension : ExtensionPi where
  State := EnactedCarrierPi
  carrier := id
  present := isEnactedReflectivePi

def darkOnlyExtension : ExtensionPi where
  State := EnactedCarrierPi × { b : Bool // b = false }
  carrier s := s.1
  present s := s.2.val

structure ReflectiveProductSection (E : ExtensionPi) where
  realize : (pi : EnactedCarrierPi) → PublicOperationalTheoryPi pi → Bool → E.State
  carrier_realize : ∀ pi h b, E.carrier (realize pi h b) = pi
  present_realize : ∀ pi h b, E.present (realize pi h b) = b

def ReflectiveBivalence (E : ExtensionPi) : Prop :=
  ∀ pi : EnactedCarrierPi, PublicOperationalTheoryPi pi →
    ∃ pos zero : E.State,
      E.carrier pos = pi ∧ E.carrier zero = pi ∧
      E.present pos = true ∧ E.present zero = false ∧
      fullPublicTrace (E.carrier pos) = fullPublicTrace (E.carrier zero)

def HasForkBOnPi (E : ExtensionPi) : Prop :=
  ∃ (I O Q : Type) (b : IntrinsicBundleLift E.State EnactedCarrierPi I O)
    (label : E.State → Q) (view : Q → EnactedCarrierPi) (allow : Q → Prop),
    (∀ s : E.State, b.proj s = E.carrier s) ∧
    (∀ s : E.State, view (label s) = E.carrier s) ∧
    (∀ s : E.State, allow (label s) ↔ E.present s = true) ∧
    b.StepProjectable ∧ b.OutProjectable ∧
    StrongBlock b label view allow ∧
    ¬ ReflectiveBivalence E

def ClosedFiberView (E : ExtensionPi) : Prop :=
  (∃ s : E.State, E.carrier s = piStarFlat ∧
    E.present s = (projectQualia fullShadowTerms closedEncounterTerms piStarFlat).enactedStalkPresent) ∧
  (∀ s : E.State, E.carrier s = piStarFlat →
    E.present s = (projectQualia fullShadowTerms closedEncounterTerms piStarFlat).enactedStalkPresent →
    piQualiaModel (E.carrier s) (E.present s) = piQualiaModel piStarFlat true)

inductive QualiaVerdictCertificate (E : ExtensionPi) : Type where
  | forkA : HasForkAOnPi E → QualiaVerdictCertificate E
  | forkB : HasForkBOnPi E → QualiaVerdictCertificate E
  | forkC : ReflectiveProductSection E → QualiaVerdictCertificate E

private theorem reflective_product_section_implies_bivalence
    {E : ExtensionPi} (w : ReflectiveProductSection E) :
    ReflectiveBivalence E := by
  intro pi h
  have hp := w.carrier_realize pi h true
  have hz := w.carrier_realize pi h false
  exact ⟨w.realize pi h true, w.realize pi h false, hp, hz,
    w.present_realize pi h true, w.present_realize pi h false,
    (congrArg fullPublicTrace hp).trans (congrArg fullPublicTrace hz).symm⟩

private theorem hasForkA_excludes_hasForkB (E : ExtensionPi) :
    ¬ (HasForkAOnPi E ∧ HasForkBOnPi E) := by
  rintro ⟨⟨_s0, _V, _X, _c, _nc, _ec, _nt, _an, _bp, _ie, _ic, hs_en, hs_comp⟩,
    ⟨_I, _O, _Q, _b, label, view, allow, _hproj, hview, hallow, _hsp, _hop, hsb, _hnb⟩⟩
  apply hsb.2
  intro x y hxy
  have hcar : E.carrier x = E.carrier y := (hview x).symm.trans (hxy.trans (hview y))
  have pres_eq : E.present x = true ↔ E.present y = true := by
    have step (s : E.State) :
        E.present s = true ↔ isEnactedReflectivePi (E.carrier s) = true := by
      cases hs : isEnactedReflectivePi (E.carrier s)
      · constructor
        · intro hp
          have hfalse : E.present s = false := hs_comp s hs
          rw [hfalse] at hp
          cases hp
        · intro ht; cases ht
      · exact ⟨fun _ => rfl, fun _ => (hs_en s hs).2.2⟩
    rw [step x, step y, hcar]
  exact (hallow x).trans (pres_eq.trans (hallow y).symm)

private theorem hasForkA_excludes_bivalence (E : ExtensionPi) :
    ¬ (HasForkAOnPi E ∧ ReflectiveBivalence E) := by
  rintro ⟨⟨⟨s0, hs0⟩, _V, _X, _c, _nc, _ec, _nt, _an, _bp, _ie, _ic, hs_en, _hs_comp⟩, hbiv⟩
  have hpi0 : PublicOperationalTheoryPi (E.carrier s0) :=
    ⟨hs0, fullPublicTrace (E.carrier s0), rfl, rfl, rfl, rfl⟩
  rcases hbiv (E.carrier s0) hpi0 with ⟨_pos, zero, _hp, hz, _hpp, hzp, _htr⟩
  have hzerorefl : isEnactedReflectivePi (E.carrier zero) = true := by
    rw [hz]
    exact hs0
  have htrue : E.present zero = true := (hs_en zero hzerorefl).2.2
  rw [hzp] at htrue
  cases htrue

/-- Scope note (`LA-08`): pairwise exclusivity rests on `E.present` parity (`Fork A`) vs.
non-constant fibers (`Fork B`) vs. `¬ ReflectiveBivalence E` carried directly in `HasForkBOnPi E`,
and three-way exhaustion ranges over supplied `QualiaVerdictCertificate E` witnesses. -/
theorem qualia_three_way_pairwise_exclusive (E : ExtensionPi) :
    ¬ (HasForkAOnPi E ∧ HasForkBOnPi E) ∧
    ¬ (HasForkAOnPi E ∧ ReflectiveBivalence E) ∧
    ¬ (HasForkBOnPi E ∧ ReflectiveBivalence E) :=
  ⟨hasForkA_excludes_hasForkB E,
    hasForkA_excludes_bivalence E,
    fun ⟨hB, hbiv⟩ => by
      rcases hB with ⟨_I, _O, _Q, _b, _label, _view, _allow,
        _hp, _hv, _ha, _hsp, _hop, _hsb, hnb⟩
      exact hnb hbiv⟩

theorem qualia_three_way_exhaustion_and_conditional_independence_on_pi
    (E : ExtensionPi) (cert : QualiaVerdictCertificate E) :
    (HasForkAOnPi E ∨ HasForkBOnPi E ∨ (ReflectiveBivalence E ∧ ClosedFiberView E)) ∧
    ¬ (HasForkAOnPi E ∧ HasForkBOnPi E) ∧
    ¬ (HasForkAOnPi E ∧ ReflectiveBivalence E) ∧
    ¬ (HasForkBOnPi E ∧ ReflectiveBivalence E) := by
  refine ⟨?_, qualia_three_way_pairwise_exclusive E⟩
  cases cert with
  | forkA hA => exact Or.inl hA
  | forkB hB => exact Or.inr (Or.inl hB)
  | forkC w =>
      refine Or.inr (Or.inr ⟨reflective_product_section_implies_bivalence w, ?_⟩)
      have hFlat : PublicOperationalTheoryPi piStarFlat :=
        first_person_encounter_terms_uniquely_close_stalk.1
      have hb : (projectQualia fullShadowTerms closedEncounterTerms piStarFlat).enactedStalkPresent = true := by
        decide
      constructor
      · exact ⟨w.realize piStarFlat hFlat true,
          w.carrier_realize piStarFlat hFlat true,
          (w.present_realize piStarFlat hFlat true).trans hb.symm⟩
      · intro s hc hs
        have hTrue : E.present s = true := hs.trans hb
        rw [hc, hTrue]

theorem arbitrary_extension_bivalence_fails : ¬ ReflectiveBivalence darkOnlyExtension := by
  intro h
  rcases h piStarFlat first_person_encounter_terms_uniquely_close_stalk.1 with ⟨pos, _zero, hB⟩
  have hf : darkOnlyExtension.present pos = false := pos.2.property
  have bad : false = true := hf.symm.trans hB.2.2.1
  cases bad

-- Finding 1 regression: `HasForkAOnPi` without `E.present s` self-reference
theorem fork_a_lit_extension_and_regressions :
    HasForkAOnPi forkALitExtension ∧
    ¬ HasForkAOnPi unrestrictedProductExtension ∧
    ¬ HasForkAOnPi darkOnlyExtension ∧
    Nonempty (ReflectiveProductSection unrestrictedProductExtension) := by
  have hunr_sec : ReflectiveProductSection unrestrictedProductExtension :=
    { realize := fun pi _ b => (pi, b)
      carrier_realize := fun _ _ _ => rfl
      present_realize := fun _ _ _ => rfl }
  refine ⟨⟨⟨piStarFlat, by decide⟩, Qualia4, Bool, forkAPassingCandidate, ?_⟩, ?_, ?_, ⟨hunr_sec⟩⟩
  · have h4 := fork_a_four_gate_characterization.1
    refine ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, ?_, fun _ h => h⟩
    intro s hs
    have hs' : isEnactedReflectivePi s = true := hs
    refine ⟨⟨hs', rfl⟩, ?_, hs'⟩
    rintro ⟨p, hphys, hnull⟩
    have hr : forkAPassingCandidate.r (s, true) = true := by
      dsimp [forkAPassingCandidate]
      rw [hs']
      rfl
    have hphys' : p.phys = (s, true) := hphys
    have hc : (true : Bool) = forkAPassingCandidate.s p.phen :=
      hr.symm.trans ((congrArg forkAPassingCandidate.r hphys'.symm).trans p.compat)
    cases hv : p.phen with
    | bot0 => rw [hv] at hc; cases hc
    | bot1 => rw [hv] at hc; cases hc
    | red => rw [hv] at hnull; exact hnull
    | green => rw [hv] at hnull; exact hnull
  · intro hA
    rcases hA with ⟨_s0, _V, _X, _c, _nc, _ec, _nt, _an, _bp, _ie, _ic, hs_en, _⟩
    have htrue := (hs_en (piStarFlat, false) (by decide)).2.2
    cases htrue
  · intro hA
    rcases hA with ⟨_s0, _V, _X, _c, _nc, _ec, _nt, _an, _bp, _ie, _ic, hs_en, _⟩
    have htrue := (hs_en (piStarFlat, ⟨false, rfl⟩) (by decide)).2.2
    cases htrue

-- Finding 2 regression: positive `HasForkBOnPi` witness & constant-carrier dark rejection
def forkBQuiddityExtension : ExtensionPi where
  State := Option EnactedCarrierPi
  carrier s := match s with | some pi => pi | none => piStarFlat
  present s := match s with | some _ => false | none => true

def constantCarrierDarkExtension : ExtensionPi where
  State := EnactedCarrierPi
  carrier _ := piStarFlat
  present _ := false

theorem fork_b_quiddity_witness_and_constant_carrier_rejection :
    HasForkBOnPi forkBQuiddityExtension ∧
    ¬ HasForkBOnPi constantCarrierDarkExtension ∧
    ¬ HasForkAOnPi constantCarrierDarkExtension ∧
    ¬ ReflectiveBivalence constantCarrierDarkExtension := by
  let bQ : IntrinsicBundleLift forkBQuiddityExtension.State EnactedCarrierPi Unit Unit :=
    { proj := forkBQuiddityExtension.carrier
      stepE := fun s _ => some (forkBQuiddityExtension.carrier s)
      stepU := fun pi _ => pi
      outE := fun _ => ()
      outU := fun _ => ()
      surj := fun pi => ⟨some pi, rfl⟩ }
  have hbQ_pos : HasForkBOnPi forkBQuiddityExtension := by
    refine ⟨Unit, Unit, forkBQuiddityExtension.State, bQ, id, forkBQuiddityExtension.carrier,
      (fun s => forkBQuiddityExtension.present s = true),
      fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl, ?_, fun _ => rfl, ⟨?_, ?_⟩, ?_⟩
    · intro s _
      show forkBQuiddityExtension.carrier (some (forkBQuiddityExtension.carrier s)) =
        forkBQuiddityExtension.carrier s
      rfl
    · intro tau tauInv hv
      have hsome : ∀ pi : EnactedCarrierPi, tau (some pi) = some pi := by
        intro pi
        have hstep := hv.2.2.1 (some pi : Option EnactedCarrierPi) ()
        have hproj : forkBQuiddityExtension.carrier (tau (some pi)) = pi :=
          hv.2.1 (some pi : Option EnactedCarrierPi)
        change some (forkBQuiddityExtension.carrier (tau (some pi))) = tau (some pi) at hstep
        rw [hproj] at hstep
        exact hstep.symm
      intro x
      change Option EnactedCarrierPi at x
      cases x with
      | some pi => exact hsome pi
      | none =>
          cases htn : tau (none : Option EnactedCarrierPi) with
          | none => rfl
          | some q =>
              have hq : q = piStarFlat := by
                have hp := hv.2.1 (none : Option EnactedCarrierPi)
                change forkBQuiddityExtension.carrier (tau none) = piStarFlat at hp
                rw [htn] at hp
                exact hp
              subst hq
              have hcol : tau (none : Option EnactedCarrierPi) = tau (some piStarFlat) :=
                htn.trans (hsome piStarFlat).symm
              have hinv : (none : Option EnactedCarrierPi) = some piStarFlat :=
                (hv.1.1 (none : Option EnactedCarrierPi)).symm.trans
                  ((congrArg tauInv hcol).trans (hv.1.1 (some piStarFlat)))
              cases hinv
    · intro hstab
      have hbad := (hstab (none : Option EnactedCarrierPi) (some piStarFlat) rfl).mp rfl
      cases hbad
    · intro hbiv
      let pi2 : EnactedCarrierPi := { piStarFlat with occLeft := 10, occRight := 11, carriedTouch := true }
      have hpi2 : PublicOperationalTheoryPi pi2 :=
        ⟨by decide, fullPublicTrace pi2, rfl, rfl, rfl, rfl⟩
      rcases hbiv pi2 hpi2 with ⟨pos, _zero, hcar, _, hpres, _⟩
      let posOpt : Option EnactedCarrierPi := pos
      cases hpopt : posOpt with
      | some p =>
          have hpres' : forkBQuiddityExtension.present (some p) = true := by
            change forkBQuiddityExtension.present posOpt = true at hpres
            rw [hpopt] at hpres
            exact hpres
          cases hpres'
      | none =>
          have hcar' : forkBQuiddityExtension.carrier none = pi2 := by
            change forkBQuiddityExtension.carrier posOpt = pi2 at hcar
            rw [hpopt] at hcar
            exact hcar
          have hoc : piStarFlat.occLeft = pi2.occLeft := congrArg EnactedCarrierPi.occLeft hcar'
          cases hoc
  refine ⟨hbQ_pos, ?_, ?_, ?_⟩
  · rintro ⟨_I, _O, _Q, _b, label, view, allow, _hproj, _hview, hallow, _hsp, _hop, hsb, _hnb⟩
    apply hsb.2
    intro x y _
    exact (hallow x).trans (hallow y).symm
  · rintro ⟨_s0, _V, _X, _c, _nc, _ec, _nt, _an, _bp, _ie, _ic, hs_en, _⟩
    have htrue := (hs_en piStarFlat (by decide)).2.2
    cases htrue
  · intro hbiv
    rcases hbiv piStarFlat first_person_encounter_terms_uniquely_close_stalk.1 with ⟨_pos, _zero, _, _, hpres, _⟩
    cases hpres

-- Finding 3 regression: `FiniteCarrierBase` & exact per-fiber `FiniteFiberBivalence`
inductive FiniteCarrierBase where
  | flat
  | tidal
  | comparator
  deriving DecidableEq, Repr

def embedFiniteBase : FiniteCarrierBase → EnactedCarrierPi
  | .flat => piStarFlat
  | .tidal => piStarTidal
  | .comparator => comparatorPiFlat

def isEnactedFiniteBase : FiniteCarrierBase → Bool
  | .flat => true
  | .tidal => true
  | .comparator => false

structure FiniteExtensionBase (n : Nat) where
  base : Fin n → FiniteCarrierBase
  present : Fin n → Bool

def FiniteFiberBivalence {n : Nat} (E : FiniteExtensionBase n) : Prop :=
  ∀ u : FiniteCarrierBase, isEnactedFiniteBase u = true →
    (∃ s : Fin n, E.base s = u ∧ E.present s = true) ∧
    (∃ s : Fin n, E.base s = u ∧ E.present s = false)

def flatTrueTidalFalseExtension : FiniteExtensionBase 3 where
  base i := match i.val with | 0 => .flat | 1 => .comparator | _ => .tidal
  present i := match i.val with | 0 => true | _ => false

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨n, hn⟩
  match n with
  | 0 => exact Or.inl (Fin.ext rfl)
  | 1 => exact Or.inr (Or.inl (Fin.ext rfl))
  | 2 => exact Or.inr (Or.inr (Fin.ext rfl))
  | k + 3 => exact absurd hn (Nat.not_lt_of_ge (Nat.le_add_left 3 k))

theorem flat_true_tidal_false_not_fiber_bivalent :
    fullPublicTrace (embedFiniteBase .flat) ≠ fullPublicTrace (embedFiniteBase .tidal) ∧
    (∃ s, isEnactedFiniteBase (flatTrueTidalFalseExtension.base s) = true ∧
      flatTrueTidalFalseExtension.present s = true) ∧
    (∃ s, isEnactedFiniteBase (flatTrueTidalFalseExtension.base s) = true ∧
      flatTrueTidalFalseExtension.present s = false) ∧
    ¬ FiniteFiberBivalence flatTrueTidalFalseExtension := by
  refine ⟨?_, ⟨0, by decide, by decide⟩, ⟨2, by decide, by decide⟩, ?_⟩
  · intro h
    have hg : (fullPublicTrace (embedFiniteBase .flat)).gr.assignedHolonomy =
        (fullPublicTrace (embedFiniteBase .tidal)).gr.assignedHolonomy :=
      congrArg (fun t => t.gr.assignedHolonomy) h
    revert hg
    decide
  · intro hfib
    rcases (hfib .flat rfl).2 with ⟨s, hb, hp⟩
    rcases fin3_cases s with rfl | rfl | rfl
    · revert hp; decide
    · revert hb; decide
    · revert hb; decide

-- Finding 4 regression: `StrongBlock` with a product section shows `¬ ReflectiveBivalence` is independent
def rigidResetBundle : IntrinsicBundleLift (EnactedCarrierPi × Bool) EnactedCarrierPi Unit Unit where
  proj := Prod.fst
  stepE s _ := (s.1, false)
  stepU u _ := u
  outE _ := ()
  outU _ := ()
  surj u := ⟨(u, false), rfl⟩

theorem rigid_reset_bundle_satisfies_strong_block_with_product_section :
    (∀ s, rigidResetBundle.proj s = unrestrictedProductExtension.carrier s) ∧
    (∀ s, Prod.fst (id s) = unrestrictedProductExtension.carrier s) ∧
    (∀ s, (s.2 = true) ↔ unrestrictedProductExtension.present s = true) ∧
    rigidResetBundle.StepProjectable ∧
    rigidResetBundle.OutProjectable ∧
    StrongBlock rigidResetBundle id Prod.fst (fun s => s.2 = true) ∧
    Nonempty (ReflectiveProductSection unrestrictedProductExtension) ∧
    ¬ HasForkBOnPi unrestrictedProductExtension := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl, fun _ _ => rfl, fun _ => rfl, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro tau tauInv hv x
    rcases x with ⟨u, b⟩
    have hfalse : tau (u, false) = (u, false) := by
      have hstep := hv.2.2.1 (u, false) ()
      have hproj : (tau (u, false)).1 = u := hv.2.1 (u, false)
      dsimp [rigidResetBundle] at hstep
      rw [hproj] at hstep
      exact hstep.symm
    cases b with
    | false => exact hfalse
    | true =>
        have hfst : (tau (u, true)).1 = u := hv.2.1 (u, true)
        cases hsnd : (tau (u, true)).2 with
        | false =>
            have heq : tau (u, true) = (u, false) := Prod.ext hfst hsnd
            have hcol : tau (u, true) = tau (u, false) := heq.trans hfalse.symm
            have hinv : (u, true) = (u, false) :=
              (hv.1.1 (u, true)).symm.trans ((congrArg tauInv hcol).trans (hv.1.1 (u, false)))
            have hf : true = false := congrArg Prod.snd hinv
            cases hf
        | true => exact Prod.ext hfst hsnd
  · intro hstab
    have hbad := (hstab (piStarFlat, true) (piStarFlat, false) rfl).mp rfl
    cases hbad
  · exact fork_a_lit_extension_and_regressions.2.2.2
  · intro hB
    rcases hB with ⟨_I, _O, _Q, _b, _label, _view, _allow,
      _hp, _hv, _ha, _hsp, _hop, _hsb, hnb⟩
    exact hnb (reflective_product_section_implies_bivalence
      { realize := fun pi _ b => (pi, b)
        carrier_realize := fun _ _ _ => rfl
        present_realize := fun _ _ _ => rfl })

-- Finding 5 regression: mismatched supplied `stepU` breaks `StepProjectable` without nondeterminism
def wrongStepUBundle : IntrinsicBundleLift Bool Bool Unit Unit where
  proj := id
  stepE u _ := u
  stepU u _ := !u
  outE _ := ()
  outU _ := ()
  surj u := ⟨u, rfl⟩

theorem wrong_supplied_stepU_breaks_stepProjectable_without_nondeterminism :
    ¬ wrongStepUBundle.StepProjectable ∧
    (∃ d, BundleAgrees wrongStepUBundle d) ∧
    (∀ x y i, wrongStepUBundle.proj x = wrongStepUBundle.proj y →
      wrongStepUBundle.proj (wrongStepUBundle.stepE x i) =
      wrongStepUBundle.proj (wrongStepUBundle.stepE y i)) := by
  refine ⟨?_, ⟨fun u _ => u, fun _ _ => rfl⟩, fun _ _ _ h => h⟩
  intro hsp
  have hbad := hsp false ()
  cases hbad

-- Explicit 4th-pillar `UM-06` closure uniting QM, SR, GR, Mind, and Qualia stalk/acquaintance
theorem um06_four_pillar_qualia_stalk_and_local_global_obstruction :
    (let qv := projectQualia fullShadowTerms closedEncounterTerms piStarFlat
     QSqrt2.ltBool ⟨6, 0⟩ qv.publicTrace.qm.activeWinNum8 = true ∧
     qv.publicTrace.sr.properTimeDiff = some (-16) ∧
     qv.publicTrace.gr.assignedHolonomy = some S3.e ∧
     qv.publicTrace.mind.activeTag = ReflMode.faultZ ∧
     qv.enactedStalkPresent = true) ∧
    (projectQualia fullShadowTerms publicOnlyEncounterTerms piStarFlat).publicTrace =
      (projectQualia fullShadowTerms closedEncounterTerms piStarFlat).publicTrace ∧
    (projectQualia fullShadowTerms publicOnlyEncounterTerms piStarFlat).enactedStalkPresent = false ∧
    (projectQualia fullShadowTerms closedEncounterTerms comparatorPiFlat).enactedStalkPresent = false ∧
    ¬ FactorsThrough piPublicTraceObstruction.localProj piPublicTraceObstruction.globalTarget ∧
    ¬ FactorsThrough piEncounterTermsObstruction.localProj piEncounterTermsObstruction.globalTarget := by
  refine ⟨⟨by decide, rfl, rfl, rfl, by decide⟩, rfl, by decide, by decide, ?_⟩
  exact ⟨core_qualia_stalk_schema_and_encounter_terms.1,
    core_qualia_stalk_schema_and_encounter_terms.2.1⟩

/-- Row 5 (`FirstPersonEncounterTerms`) and all 5 rows of the `N2` anti-collapse matrix
(`qmPhaseTerms`, `srCausalTerms`, `grHolonomyTerms`, `mindLocusTerms`, `FirstPersonEncounterTerms`)
certified directly over `Chalmers.Core` in `QualiaThreeWayVerdict` (`F-18`). -/
theorem qualia_n2_five_row_anti_collapse_matrix :
    (¬ ∃ f : QMShadowView → QSqrt2,
        f (projectQM { fullShadowTerms with qmPhaseTerms := false } piStarFlat) =
          piStarFlat.qmGhzQuantumNum8 ∧
        f (projectQM { fullShadowTerms with qmPhaseTerms := false }
            { piStarFlat with qmGhzQuantumNum8 := ⟨6, 0⟩ }) = ⟨6, 0⟩) ∧
    (¬ ∃ f : SRShadowView → Int,
        f (projectSR { fullShadowTerms with srCausalTerms := false } piStarFlat) =
          piStarFlat.properTimeDiff ∧
        f (projectSR { fullShadowTerms with srCausalTerms := false }
            { piStarFlat with holdLeg := ⟨65, -25, 52⟩ }) =
          ({ piStarFlat with holdLeg := ⟨65, -25, 52⟩ } : EnactedCarrierPi).properTimeDiff) ∧
    (¬ ∃ f : GRShadowView → S3,
        f (projectGR { fullShadowTerms with grHolonomyTerms := false } piStarFlat) =
          piStarFlat.conn.holonomy ∧
        f (projectGR { fullShadowTerms with grHolonomyTerms := false } piStarTidal) =
          piStarTidal.conn.holonomy) ∧
    (¬ ∃ f : MindShadowView → ReflMode,
        f (projectMind { fullShadowTerms with mindLocusTerms := false } piStarFlat) =
          piStarFlat.reflState.rho ∧
        f (projectMind { fullShadowTerms with mindLocusTerms := false }
            { piStarFlat with reflState := ⟨.inverted, .direct⟩ }) = ReflMode.inverted) ∧
    (¬ ∃ f : PublicOperationalTracePi → Bool,
        f (projectQualia fullShadowTerms closedEncounterTerms piStarFlat).publicTrace =
          (projectQualia fullShadowTerms closedEncounterTerms piStarFlat).enactedStalkPresent ∧
        f (projectQualia fullShadowTerms publicOnlyEncounterTerms piStarFlat).publicTrace =
          (projectQualia fullShadowTerms publicOnlyEncounterTerms piStarFlat).enactedStalkPresent) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨f, h1, h2⟩
    have hs : projectQM { fullShadowTerms with qmPhaseTerms := false } piStarFlat =
        projectQM { fullShadowTerms with qmPhaseTerms := false }
          { piStarFlat with qmGhzQuantumNum8 := ⟨6, 0⟩ } := rfl
    have hq := h1.symm.trans ((congrArg f hs).trans h2)
    exact absurd (congrArg QSqrt2.b hq) (by decide)
  · rintro ⟨f, h1, h2⟩
    have hs : projectSR { fullShadowTerms with srCausalTerms := false } piStarFlat =
        projectSR { fullShadowTerms with srCausalTerms := false }
          { piStarFlat with holdLeg := ⟨65, -25, 52⟩ } := rfl
    have hp := h1.symm.trans ((congrArg f hs).trans h2)
    exact absurd hp (by decide)
  · rintro ⟨f, h1, h2⟩
    have hs : projectGR { fullShadowTerms with grHolonomyTerms := false } piStarFlat =
        projectGR { fullShadowTerms with grHolonomyTerms := false } piStarTidal := rfl
    have hh := h1.symm.trans ((congrArg f hs).trans h2)
    exact absurd hh (by decide)
  · rintro ⟨f, h1, h2⟩
    have hs : projectMind { fullShadowTerms with mindLocusTerms := false } piStarFlat =
        projectMind { fullShadowTerms with mindLocusTerms := false }
          { piStarFlat with reflState := ⟨.inverted, .direct⟩ } := rfl
    have hr := h1.symm.trans ((congrArg f hs).trans h2)
    exact absurd hr (by decide)
  · rintro ⟨f, h1, h2⟩
    have hs : (projectQualia fullShadowTerms closedEncounterTerms piStarFlat).publicTrace =
        (projectQualia fullShadowTerms publicOnlyEncounterTerms piStarFlat).publicTrace := rfl
    have hb : (true : Bool) = false := h1.symm.trans ((congrArg f hs).trans h2)
    cases hb

end Chalmers.QualiaThreeWayVerdict

#print axioms Chalmers.QualiaThreeWayVerdict.publicly_grounded_bridge_cannot_separate_dark_twin
#print axioms Chalmers.QualiaThreeWayVerdict.separation_requires_supplied_bridge_premise
#print axioms Chalmers.QualiaThreeWayVerdict.no_zero_step_replacement_chain
#print axioms Chalmers.QualiaThreeWayVerdict.noticing_sync_iff_cross_fiber_term
#print axioms Chalmers.QualiaThreeWayVerdict.gradual_replacement_fading_qualia_requires_noticing_bridge_term
#print axioms Chalmers.QualiaThreeWayVerdict.fork_a_four_gate_characterization
#print axioms Chalmers.QualiaThreeWayVerdict.deceptive_red_green_candidate_rejected_by_survives_nt
#print axioms Chalmers.QualiaThreeWayVerdict.non_projectable_intrinsic_step_breaks_physical_determinism_or_signals
#print axioms Chalmers.QualiaThreeWayVerdict.bundle_trace_descends
#print axioms Chalmers.QualiaThreeWayVerdict.fiber_preserving_fixed_point_free_admits_inverted_twin
#print axioms Chalmers.QualiaThreeWayVerdict.projectable_bundle_with_fiber_involution_admits_inverted_twin
#print axioms Chalmers.QualiaThreeWayVerdict.twisted_non_product_bundle_admits_deck_inversion
#print axioms Chalmers.QualiaThreeWayVerdict.carrier_factors_iff_stable
#print axioms Chalmers.QualiaThreeWayVerdict.russellian_intrinsic_monism_blocks_product_typing_iff_quiddity_coupled
#print axioms Chalmers.QualiaThreeWayVerdict.rigid_intrinsic_bundle_criterion_and_comparator_separation
#print axioms Chalmers.QualiaThreeWayVerdict.rigid_deterministic_lift_isomorphic_to_quotient_or_has_dead_states
#print axioms Chalmers.QualiaThreeWayVerdict.separating_predicate_implies_relabel_invariant
#print axioms Chalmers.QualiaThreeWayVerdict.disguised_acquaintance_index_is_equivalent_to_external_terms_row
#print axioms Chalmers.QualiaThreeWayVerdict.phenomenal_presence_independent_unrestricted
#print axioms Chalmers.QualiaThreeWayVerdict.phenomenal_presence_independent_of_public_operational_theory
#print axioms Chalmers.QualiaThreeWayVerdict.first_person_encounter_terms_uniquely_close_stalk
#print axioms Chalmers.QualiaThreeWayVerdict.qualia_three_way_pairwise_exclusive
#print axioms Chalmers.QualiaThreeWayVerdict.qualia_three_way_exhaustion_and_conditional_independence_on_pi
#print axioms Chalmers.QualiaThreeWayVerdict.arbitrary_extension_bivalence_fails
#print axioms Chalmers.QualiaThreeWayVerdict.fork_a_lit_extension_and_regressions
#print axioms Chalmers.QualiaThreeWayVerdict.fork_b_quiddity_witness_and_constant_carrier_rejection
#print axioms Chalmers.QualiaThreeWayVerdict.flat_true_tidal_false_not_fiber_bivalent
#print axioms Chalmers.QualiaThreeWayVerdict.rigid_reset_bundle_satisfies_strong_block_with_product_section
#print axioms Chalmers.QualiaThreeWayVerdict.wrong_supplied_stepU_breaks_stepProjectable_without_nondeterminism
#print axioms Chalmers.QualiaThreeWayVerdict.um06_four_pillar_qualia_stalk_and_local_global_obstruction
#print axioms Chalmers.QualiaThreeWayVerdict.qualia_n2_five_row_anti_collapse_matrix
