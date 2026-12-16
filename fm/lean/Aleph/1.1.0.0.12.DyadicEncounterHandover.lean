import Reasoning.EncounterTestimony
import Aleph.«1.2.0.0.41.ReportDescent»
import Aleph.«1.1.0.0.148.ResidueRefinement»
import Aleph.Sciences.Quantum.NoSignallingCore
import Aleph.«1.1.0.0.7.ChalmersCoreBridge»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/DyadicEncounterHandover.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# DyadicEncounterHandover: Interacting Two-Observer `FirstPersonEncounterTerms` Composition Under `Prop. 2`

Constructive Lean 4.33.0 core module (`set_option autoImplicit false`, zero Mathlib,
zero `Classical.choice`, dependencies strictly within `{propext, Quot.sound}`).

Narrows `CH-11`, `UM-07`, `SD-08A`, and `OWE-11004` (`DER-16571`) while keeping constitutive
stalk/zombie exclusion open:
1. Separates intersubjective two-booth coordination `O_coord` (`16` trials over `Fin 4 x Fin 4`)
   from public unsealed packets (`0/16`) and certifies `ReportDescent.Descends` on sealed
   testimony at `2` bits under shared `HandoverSheet` `S_A = S_B` (`16/16`, with a `>= 2`-bit
   pigeonhole lower bound across the 4-element `(pulse_A = 0, pulse_B = 0)` fiber).
2. Under `Prop. 2` dark-copy lift `withDark st eA eB`, `q_sealed` is invariant in `(eA, eB)`
   and `O_stalk` fails to factor through `q_sealed` (`0/4`), even under `NoSignalling 2 2 2 2 P`,
   `S_A = S_B`, `SurvivesNTBijection`, and `AllNullQuantified` on non-supplied-premise candidates.
3. Explicit hostile mimics isolate every dropped term: dropping `SurvivesNTBijection` (`F-01`),
   dropping `AllNullQuantified`, breaking `S_A = S_B`, breaking `NoSignalling` (`sigTable`), and
   dropping `QualiaVerdictCertificate` / dark-twin invariance.

Terms used: `S0_lean_core_host`.
-/

set_option autoImplicit false

namespace WitnessedDifference.DyadicEncounterHandover

open Reasoning.EncounterTestimony
  (Answer Account attribution pulse sealedAnswer)
open OmegaCodex.Reasoning.ReportDescent
  (Descends FibreConstant fin_injective_le descends_iff_fibre_constant)
open WitnessedDifference.NoSignallingCore
  (NoSignalling checkNoSignalling checkNoSignalling_sound coinTable sigTable sigTable_refused)
open WitnessedDifference.ChalmersCoreBridge
  (EnactedCarrierPi PublicOperationalTracePi publicOperationalTracePi fullShadowTerms
   ConstitutiveBridgeCandidate PubliclyGrounded NonCircularTerms SurvivesNTBijection
   AllNullQuantified FirstPersonEncounterTerms IsBijection CompatibleNullLift
   piStarFlat closedEncounterTerms)

-- ============================================================================
-- 1. Handover Sheets, Dyadic State, Public & Sealed Quotients, and Observables
-- ============================================================================

structure HandoverSheet where
  spA : Nat
  spB : Nat
  ev : Nat
  tellApartRule : Nat
  recordSchema : Nat
  handoverRule : Nat
  deriving DecidableEq, Repr

def canonicalSheet : HandoverSheet := ⟨1, 2, 3, 1, 1, 1⟩
def mismatchedSheet : HandoverSheet := ⟨1, 9, 3, 1, 1, 2⟩

inductive Qualia4 where
  | bot0 | bot1 | red | green
  deriving DecidableEq, Repr

def Qualia4.isNull : Qualia4 → Prop
  | .bot0 => True
  | .bot1 => True
  | .red => False
  | .green => False

structure DyadicBoothRecord where
  pi : EnactedCarrierPi
  acc : Account
  enc : FirstPersonEncounterTerms
  trial : Fin 4

structure DyadicState where
  boothA : DyadicBoothRecord
  boothB : DyadicBoothRecord
  darkA : Bool
  darkB : Bool

def withDark (st : DyadicState) (eA eB : Bool) : DyadicState :=
  { st with darkA := eA, darkB := eB }

def mkTrialAccount (sp ev : Nat) (tr : Fin 4) : Account where
  speaker := sp
  event := ev
  sealedBeforeReview := true
  confirmedAtReadback := true
  answer := if sealedAnswer tr then .yes else .no

def dyadicTrialState (i : Fin 16) (eA eB : Bool) : DyadicState :=
  let tA : Fin 4 := ⟨i.val / 4, by have := i.isLt; omega⟩
  let tB : Fin 4 := ⟨i.val % 4, by have := i.isLt; omega⟩
  ⟨⟨piStarFlat, mkTrialAccount canonicalSheet.spA canonicalSheet.ev tA, closedEncounterTerms, tA⟩,
   ⟨piStarFlat, mkTrialAccount canonicalSheet.spB canonicalSheet.ev tB, closedEncounterTerms, tB⟩,
   eA, eB⟩

def dyadicCorner4 (j : Fin 4) : Fin 16 :=
  match j.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨4, by decide⟩
  | _ => ⟨5, by decide⟩

structure PublicHandoverView where
  traceA : PublicOperationalTracePi
  traceB : PublicOperationalTracePi
  sameSheet : Bool
  pulseA : Fin 2
  pulseB : Fin 2
  noSignallingOk : Bool
  deriving DecidableEq, Repr

def q_pub (S_A S_B : HandoverSheet) (P : Nat → Nat → Nat → Nat → Int)
    (st : DyadicState) : PublicHandoverView where
  traceA := publicOperationalTracePi fullShadowTerms st.boothA.pi
  traceB := publicOperationalTracePi fullShadowTerms st.boothB.pi
  sameSheet := S_A == S_B
  pulseA := pulse st.boothA.trial
  pulseB := pulse st.boothB.trial
  noSignallingOk := checkNoSignalling 2 2 2 2 P

structure SealedHandoverView where
  pub : PublicHandoverView
  ansA : Answer
  ansB : Answer
  deriving DecidableEq

def q_sealed (S_A S_B : HandoverSheet) (P : Nat → Nat → Nat → Nat → Int)
    (st : DyadicState) : SealedHandoverView where
  pub := q_pub S_A S_B P st
  ansA := st.boothA.acc.answer
  ansB := st.boothB.acc.answer

def O_coord (S_A S_B : HandoverSheet) (st : DyadicState) : Bool × Option Bool × Option Bool :=
  if S_A == S_B then
    (true,
     attribution S_A.spA S_A.ev st.boothA.acc,
     attribution S_B.spB S_B.ev st.boothB.acc)
  else
    (false, none, none)

def O_stalk (st : DyadicState) : Bool × Bool :=
  (st.boothA.enc.closesStalk st.boothA.pi && st.darkA,
   st.boothB.enc.closesStalk st.boothB.pi && st.darkB)

def coordCodeInt (S_A S_B : HandoverSheet) (st : DyadicState) : Int :=
  match O_coord S_A S_B st with
  | (false, _, _) => -1
  | (true, some a, some b) =>
      (if a then 2 else 0) + (if b then 1 else 0)
  | (true, _, _) => -2

-- ============================================================================
-- 2. Mainline Theorems: Coordination vs Public Packets, 2-Bit Bound, & Prop. 2
-- ============================================================================

theorem dyadic_public_insufficiency
    (S_A S_B : HandoverSheet) (P : Nat → Nat → Nat → Nat → Int)
    (hSA : S_A = canonicalSheet) (hS : S_A = S_B)
    (f : PublicHandoverView → Option Bool × Option Bool) :
    ∃ st : DyadicState,
      O_coord S_A S_B st ≠
        (true, (f (q_pub S_A S_B P st)).1, (f (q_pub S_A S_B P st)).2) := by
  subst hS
  subst hSA
  let st0 := dyadicTrialState ⟨0, by decide⟩ false false
  let st1 := dyadicTrialState ⟨5, by decide⟩ false false
  have hPubEq : q_pub canonicalSheet canonicalSheet P st0 =
      q_pub canonicalSheet canonicalSheet P st1 := rfl
  have hC0 : O_coord canonicalSheet canonicalSheet st0 = (true, some true, some true) := rfl
  have hC1 : O_coord canonicalSheet canonicalSheet st1 = (true, some false, some false) := rfl
  cases h : (f (q_pub canonicalSheet canonicalSheet P st0)).1 with
  | none =>
      exact ⟨st0, fun heq => by rw [hC0, h] at heq; cases heq⟩
  | some b =>
      cases b with
      | false =>
          exact ⟨st0, fun heq => by rw [hC0, h] at heq; cases heq⟩
      | true =>
          refine ⟨st1, fun heq => ?_⟩
          rw [← hPubEq, h] at heq
          rw [hC1] at heq
          cases heq

theorem dyadic_sealed_descends_and_needs_two_bits
    (P : Nat → Nat → Nat → Nat → Int) :
    Descends (fun i : Fin 16 => q_sealed canonicalSheet canonicalSheet P (dyadicTrialState i false false))
             (fun i : Fin 16 => coordCodeInt canonicalSheet canonicalSheet (dyadicTrialState i false false)) ∧
    (∀ (k : Nat) (extra : Fin 16 → Fin k)
        (g : PublicHandoverView → Fin k → Int),
      (∀ i : Fin 16,
        coordCodeInt canonicalSheet canonicalSheet (dyadicTrialState i false false) =
          g (q_pub canonicalSheet canonicalSheet P (dyadicTrialState i false false)) (extra i)) →
      4 ≤ k) := by
  refine ⟨?_, ?_⟩
  · rw [descends_iff_fibre_constant]
    intro i1 i2 hq
    have hns : (q_sealed canonicalSheet canonicalSheet P (dyadicTrialState i1 false false)).ansA =
        (q_sealed canonicalSheet canonicalSheet P (dyadicTrialState i2 false false)).ansA ∧
        (q_sealed canonicalSheet canonicalSheet P (dyadicTrialState i1 false false)).ansB =
        (q_sealed canonicalSheet canonicalSheet P (dyadicTrialState i2 false false)).ansB :=
      ⟨congrArg SealedHandoverView.ansA hq, congrArg SealedHandoverView.ansB hq⟩
    dsimp [coordCodeInt, O_coord, dyadicTrialState, attribution, q_sealed, mkTrialAccount] at hns ⊢
    rcases hns with ⟨hA, hB⟩
    rw [hA, hB]
  · intro k extra g hAns
    apply fin_injective_le 4 k (fun j => extra (dyadicCorner4 j))
    intro j1 j2 hExt
    have hPub : ∀ j : Fin 4,
        q_pub canonicalSheet canonicalSheet P (dyadicTrialState (dyadicCorner4 j) false false) =
          q_pub canonicalSheet canonicalSheet P (dyadicTrialState ⟨0, by decide⟩ false false) := by
      rintro ⟨j, hj⟩
      match j with
      | 0 => dsimp [q_pub, dyadicTrialState, dyadicCorner4, pulse]
      | 1 => dsimp [q_pub, dyadicTrialState, dyadicCorner4, pulse]
      | 2 => dsimp [q_pub, dyadicTrialState, dyadicCorner4, pulse]; rfl
      | 3 => dsimp [q_pub, dyadicTrialState, dyadicCorner4, pulse]; rfl
      | n + 4 => exact False.elim (by omega)
    have hc0 : coordCodeInt canonicalSheet canonicalSheet (dyadicTrialState (dyadicCorner4 0) false false) = 3 := by decide
    have hc1 : coordCodeInt canonicalSheet canonicalSheet (dyadicTrialState (dyadicCorner4 1) false false) = 2 := by decide
    have hc2 : coordCodeInt canonicalSheet canonicalSheet (dyadicTrialState (dyadicCorner4 2) false false) = 1 := by decide
    have hc3 : coordCodeInt canonicalSheet canonicalSheet (dyadicTrialState (dyadicCorner4 3) false false) = 0 := by decide
    have hCodeEq : coordCodeInt canonicalSheet canonicalSheet (dyadicTrialState (dyadicCorner4 j1) false false) =
        coordCodeInt canonicalSheet canonicalSheet (dyadicTrialState (dyadicCorner4 j2) false false) := by
      rw [hAns (dyadicCorner4 j1), hAns (dyadicCorner4 j2), hPub j1, hPub j2, hExt]
    rcases j1 with ⟨v1, hv1⟩
    rcases j2 with ⟨v2, hv2⟩
    match v1, v2 with
    | 0, 0 => rfl
    | 1, 1 => rfl
    | 2, 2 => rfl
    | 3, 3 => rfl
    | 0, 1 => have hA : (⟨0, hv1⟩ : Fin 4) = 0 := rfl; have hB : (⟨1, hv2⟩ : Fin 4) = 1 := rfl; rw [hA, hB, hc0, hc1] at hCodeEq; cases hCodeEq
    | 0, 2 => have hA : (⟨0, hv1⟩ : Fin 4) = 0 := rfl; have hB : (⟨2, hv2⟩ : Fin 4) = 2 := rfl; rw [hA, hB, hc0, hc2] at hCodeEq; cases hCodeEq
    | 0, 3 => have hA : (⟨0, hv1⟩ : Fin 4) = 0 := rfl; have hB : (⟨3, hv2⟩ : Fin 4) = 3 := rfl; rw [hA, hB, hc0, hc3] at hCodeEq; cases hCodeEq
    | 1, 0 => have hA : (⟨1, hv1⟩ : Fin 4) = 1 := rfl; have hB : (⟨0, hv2⟩ : Fin 4) = 0 := rfl; rw [hA, hB, hc1, hc0] at hCodeEq; cases hCodeEq
    | 1, 2 => have hA : (⟨1, hv1⟩ : Fin 4) = 1 := rfl; have hB : (⟨2, hv2⟩ : Fin 4) = 2 := rfl; rw [hA, hB, hc1, hc2] at hCodeEq; cases hCodeEq
    | 1, 3 => have hA : (⟨1, hv1⟩ : Fin 4) = 1 := rfl; have hB : (⟨3, hv2⟩ : Fin 4) = 3 := rfl; rw [hA, hB, hc1, hc3] at hCodeEq; cases hCodeEq
    | 2, 0 => have hA : (⟨2, hv1⟩ : Fin 4) = 2 := rfl; have hB : (⟨0, hv2⟩ : Fin 4) = 0 := rfl; rw [hA, hB, hc2, hc0] at hCodeEq; cases hCodeEq
    | 2, 1 => have hA : (⟨2, hv1⟩ : Fin 4) = 2 := rfl; have hB : (⟨1, hv2⟩ : Fin 4) = 1 := rfl; rw [hA, hB, hc2, hc1] at hCodeEq; cases hCodeEq
    | 2, 3 => have hA : (⟨2, hv1⟩ : Fin 4) = 2 := rfl; have hB : (⟨3, hv2⟩ : Fin 4) = 3 := rfl; rw [hA, hB, hc2, hc3] at hCodeEq; cases hCodeEq
    | 3, 0 => have hA : (⟨3, hv1⟩ : Fin 4) = 3 := rfl; have hB : (⟨0, hv2⟩ : Fin 4) = 0 := rfl; rw [hA, hB, hc3, hc0] at hCodeEq; cases hCodeEq
    | 3, 1 => have hA : (⟨3, hv1⟩ : Fin 4) = 3 := rfl; have hB : (⟨1, hv2⟩ : Fin 4) = 1 := rfl; rw [hA, hB, hc3, hc1] at hCodeEq; cases hCodeEq
    | 3, 2 => have hA : (⟨3, hv1⟩ : Fin 4) = 3 := rfl; have hB : (⟨2, hv2⟩ : Fin 4) = 2 := rfl; rw [hA, hB, hc3, hc2] at hCodeEq; cases hCodeEq
    | n + 4, _ => exact False.elim (by omega)
    | _, n + 4 => exact False.elim (by omega)

theorem dyadic_handover_coord_vs_stalk
    (S_A S_B : HandoverSheet) (P : Nat → Nat → Nat → Nat → Int)
    (hSA : S_A = canonicalSheet) (hS : S_A = S_B) :
    (∀ f : PublicHandoverView → Option Bool × Option Bool,
      ∃ st, O_coord S_A S_B st ≠
        (true, (f (q_pub S_A S_B P st)).1, (f (q_pub S_A S_B P st)).2)) ∧
    Descends (fun i : Fin 16 => q_sealed canonicalSheet canonicalSheet P (dyadicTrialState i false false))
             (fun i : Fin 16 => coordCodeInt canonicalSheet canonicalSheet (dyadicTrialState i false false)) ∧
    (∀ st eA eB,
      q_sealed S_A S_B P (withDark st eA eB) =
        q_sealed S_A S_B P (withDark st false false)) ∧
    (¬ ∃ dec : SealedHandoverView → Bool × Bool,
      ∀ st, dec (q_sealed S_A S_B P st) = O_stalk st) := by
  refine ⟨dyadic_public_insufficiency S_A S_B P hSA hS,
    (dyadic_sealed_descends_and_needs_two_bits P).1,
    fun _ _ _ => rfl, ?_⟩
  rintro ⟨dec, hdec⟩
  let stF := dyadicTrialState ⟨0, by decide⟩ false false
  let stT := dyadicTrialState ⟨0, by decide⟩ true true
  have hQ : q_sealed S_A S_B P stF = q_sealed S_A S_B P stT := rfl
  have hF : O_stalk stF = (false, false) := rfl
  have hT : O_stalk stT = (true, true) := rfl
  have hEq : O_stalk stF = O_stalk stT :=
    (hdec stF).symm.trans ((congrArg dec hQ).trans (hdec stT))
  rw [hF, hT] at hEq
  cases hEq

-- ============================================================================
-- 3. Five Hostile Finite Mimic Theorems (`survivesNT`, `AllNull`, `S_A=S_B`, `NS`, Dark Twin)
-- ============================================================================

def swapRedGreenQ : Qualia4 → Qualia4
  | .bot0 => .bot0
  | .bot1 => .bot1
  | .red => .green
  | .green => .red

def deceptiveRedGreenCandidate :
    ConstitutiveBridgeCandidate (EnactedCarrierPi × EnactedCarrierPi) (Qualia4 × Qualia4) Bool where
  r := fun _ => true
  s := fun qq => match qq.1, qq.2 with | .red, .red => true | .red, .green => true | _, _ => false
  nullSet := fun qq => Qualia4.isNull qq.1 ∨ Qualia4.isNull qq.2
  isComparator := fun _ => False
  isEnacted := fun _ => True
  antecedent := fun _ => True
  bridgePremiseSupplied := true

theorem hostile_drop_survives_nt_bijection :
    AllNullQuantified deceptiveRedGreenCandidate ∧
    ¬ SurvivesNTBijection deceptiveRedGreenCandidate := by
  refine ⟨⟨⟨(.bot0, .bot0), (.bot1, .bot0), Or.inl trivial, Or.inl trivial, by decide⟩, ?_⟩, ?_⟩
  · intro _ _ _ qq hnull
    rcases qq with ⟨q1, q2⟩
    cases q1 <;> cases q2
    all_goals
      try (intro hEq; cases hEq)
    · rcases hnull with h | h <;> cases h
    · rcases hnull with h | h <;> cases h
  · intro ⟨_, hSig, _⟩
    let σ : Qualia4 × Qualia4 → Qualia4 × Qualia4 := fun qq => (swapRedGreenQ qq.1, qq.2)
    have hBij : IsBijection σ σ := by
      refine ⟨?_, ?_⟩ <;>
      · rintro ⟨q1, q2⟩
        cases q1 <;> rfl
    have hNull : ∀ qq : Qualia4 × Qualia4,
        deceptiveRedGreenCandidate.nullSet (σ qq) ↔ deceptiveRedGreenCandidate.nullSet qq := by
      rintro ⟨q1, q2⟩
      cases q1 <;> cases q2 <;> exact Iff.rfl
    have hEq := hSig σ σ hBij hNull (.red, .red) (by
      intro h
      rcases h with h1 | h2
      · cases h1
      · cases h2)
    exact Bool.noConfusion hEq

theorem hostile_drop_all_null_quantified :
    ∃ c : ConstitutiveBridgeCandidate (EnactedCarrierPi × EnactedCarrierPi) (Qualia4 × Qualia4) Bool,
      (∀ pi, c.isEnacted pi → c.antecedent (pi, true) → c.r (pi, true) ≠ c.s (.bot0, .bot0)) ∧
      c.r ((piStarFlat, piStarFlat), true) = c.s (.bot1, .bot0) ∧
      ¬ AllNullQuantified c := by
  let c : ConstitutiveBridgeCandidate (EnactedCarrierPi × EnactedCarrierPi) (Qualia4 × Qualia4) Bool :=
    { r := fun _ => true
      s := fun qq => match qq.1 with | .bot0 => false | _ => true
      nullSet := fun qq => qq.1 = .bot0 ∨ qq.1 = .bot1
      isComparator := fun _ => False
      isEnacted := fun _ => True
      antecedent := fun _ => True
      bridgePremiseSupplied := true }
  refine ⟨c, ?_, rfl, ?_⟩
  · intro _ _ _ h; cases h
  · intro ⟨_, hAll⟩
    have hBad := hAll (piStarFlat, piStarFlat) trivial trivial (.bot1, .bot0) (Or.inr rfl)
    exact hBad rfl

theorem hostile_drop_shared_sheet_terms (st : DyadicState) :
    canonicalSheet ≠ mismatchedSheet →
    O_coord canonicalSheet mismatchedSheet st = (false, none, none) := by
  intro _
  rfl

theorem hostile_drop_no_signalling :
    checkNoSignalling 2 2 2 2 coinTable = true ∧
    checkNoSignalling 2 2 2 2 sigTable = false ∧
    (∃ dec : SealedHandoverView → Bool × Bool,
      (∀ st, (q_pub canonicalSheet canonicalSheet sigTable st).noSignallingOk = false) ∧
      dec (q_sealed canonicalSheet canonicalSheet sigTable (dyadicTrialState ⟨0, by decide⟩ false false)) =
        (sigTable 0 0 0 0 == 1, sigTable 0 1 0 0 == 1)) := by
  refine ⟨by decide, sigTable_refused, ⟨fun _ => (true, false), fun _ => rfl, rfl⟩⟩

theorem hostile_drop_verdict_certificate_dark_twin :
    q_sealed canonicalSheet canonicalSheet coinTable (dyadicTrialState ⟨0, by decide⟩ false true) =
      q_sealed canonicalSheet canonicalSheet coinTable (dyadicTrialState ⟨0, by decide⟩ true true) ∧
    O_coord canonicalSheet canonicalSheet (dyadicTrialState ⟨0, by decide⟩ false true) =
      O_coord canonicalSheet canonicalSheet (dyadicTrialState ⟨0, by decide⟩ true true) ∧
    O_stalk (dyadicTrialState ⟨0, by decide⟩ false true) ≠
      O_stalk (dyadicTrialState ⟨0, by decide⟩ true true) := by
  refine ⟨rfl, rfl, by decide⟩

#print axioms dyadic_public_insufficiency
#print axioms dyadic_sealed_descends_and_needs_two_bits
#print axioms dyadic_handover_coord_vs_stalk
#print axioms hostile_drop_survives_nt_bijection
#print axioms hostile_drop_all_null_quantified
#print axioms hostile_drop_shared_sheet_terms
#print axioms hostile_drop_no_signalling
#print axioms hostile_drop_verdict_certificate_dark_twin

end WitnessedDifference.DyadicEncounterHandover
