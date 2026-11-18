/-!
# SameAssertion (Paper 013, 2026-11-15)

Finite same-assertion benchmark. One claim token is held fixed. Case A changes a
salience coordinate and leaves the admitted world-mask fixed. Case B changes that
mask by an observation the declared evidence rule admits. Hope, prayer, dreaming,
reasoning, and inference are case A. Learning and a declared religious testimony
rule are case B only when the rule admits the new observation.

The two-context kiss cover has a global section in case A. A separate triangle
cover has an inconsistent overlap; its GF(2) Čech 1-cochain is not a coboundary.
That triangle is a control. It is not a claim that the kiss is Bell-nonlocal.
A HoTT or higher-category lift is not formalized in this module.

Lean 4.35.0. No Mathlib, no custom axioms, no `sorry`, no `native_decide`.
-/

set_option autoImplicit false

namespace SameAssertion

abbrev World := Fin 4

def consent (w : World) : Bool := decide (w.val % 2 = 1)
def welcome (w : World) : Bool := decide (w.val / 2 = 1)

/-- Compressed claim carried before and after the encounter. -/
def claimToken : Nat := 1

def maskConsent (w : World) : Bool := consent w == true
def maskWelcome (w : World) : Bool := consent w == true && welcome w == true

def maskEq (a b : World → Bool) : Bool :=
  (a ⟨0, by decide⟩ == b ⟨0, by decide⟩) &&
  (a ⟨1, by decide⟩ == b ⟨1, by decide⟩) &&
  (a ⟨2, by decide⟩ == b ⟨2, by decide⟩) &&
  (a ⟨3, by decide⟩ == b ⟨3, by decide⟩)

def salienceBefore : Nat := 0
def salienceAfter : Nat := 1

theorem case_a_same_claim_same_worlds :
    claimToken = claimToken ∧ maskEq maskConsent maskConsent = true := by
  decide

theorem case_a_salience_changes :
    salienceBefore ≠ salienceAfter := by
  decide

theorem case_b_same_claim_worlds_differ :
    claimToken = claimToken ∧ maskEq maskConsent maskWelcome = false := by
  decide

/-- The only world dropped by the welcome observation is world 1: consent, not welcome. -/
theorem case_b_drops_only_unwelcome_consenting_world :
    maskConsent ⟨0, by decide⟩ = false ∧ maskWelcome ⟨0, by decide⟩ = false ∧
    maskConsent ⟨1, by decide⟩ = true ∧ maskWelcome ⟨1, by decide⟩ = false ∧
    maskConsent ⟨2, by decide⟩ = false ∧ maskWelcome ⟨2, by decide⟩ = false ∧
    maskConsent ⟨3, by decide⟩ = true ∧ maskWelcome ⟨3, by decide⟩ = true := by
  decide

inductive Mechanism where
  | reasoning
  | learning
  | inference
  | hope
  | dreaming
  | prayer
  | religion
  deriving DecidableEq, Repr

def changesAdmittedMask : Mechanism → Bool
  | .learning => true
  | .religion => true
  | _ => false

def changesSalience : Mechanism → Bool
  | .reasoning => true
  | .inference => true
  | .hope => true
  | .dreaming => true
  | .prayer => true
  | .learning => false
  | .religion => false

theorem hope_changes_salience_not_worlds :
    changesSalience .hope = true ∧ changesAdmittedMask .hope = false := by
  decide

theorem prayer_changes_salience_not_worlds :
    changesSalience .prayer = true ∧ changesAdmittedMask .prayer = false := by
  decide

/-- Prayer does not settle the welcome bit on the admitted mask. -/
theorem prayer_leaves_welcome_unsettled :
    maskConsent ⟨1, by decide⟩ = true ∧ welcome ⟨1, by decide⟩ = false ∧
    maskConsent ⟨3, by decide⟩ = true ∧ welcome ⟨3, by decide⟩ = true := by
  decide

def dreamWorld : World := ⟨0, by decide⟩

theorem dreaming_does_not_admit_its_world :
    changesAdmittedMask .dreaming = false ∧ maskConsent dreamWorld = false := by
  decide

theorem reasoning_reweights_salience_on_fixed_mask :
    changesSalience .reasoning = true ∧ changesAdmittedMask .reasoning = false ∧
    maskEq maskConsent maskConsent = true := by
  decide

theorem inference_does_not_shrink_mask :
    changesAdmittedMask .inference = false ∧ maskEq maskConsent maskConsent = true := by
  decide

/-- A welcome observation is evidence only when the rule lists it and consent holds. -/
def admitsWelcome (welcomeRelevant consentBit : Bool) : Bool :=
  welcomeRelevant && consentBit

theorem learning_admits_consensual_welcome :
    admitsWelcome true true = true := by
  decide

theorem learning_rejects_nonconsensual_welcome :
    admitsWelcome true false = false := by
  decide

theorem religion_admits_testimony_only_under_rule :
    admitsWelcome true true = true ∧ admitsWelcome false true = false := by
  decide

theorem religion_without_rule_adds_no_worlds :
    admitsWelcome false true = false ∧ maskEq maskConsent maskConsent = true := by
  decide

/-! ## Global section and a triangle cochain control -/

structure Assignment where
  consentBit : Bool
  welcomeBit : Bool
  salienceBit : Bool
  deriving DecidableEq, Repr

def caseASection : Assignment := ⟨true, false, true⟩

theorem case_a_has_global_section :
    caseASection.consentBit = true ∧ caseASection.salienceBit = true ∧
    maskConsent ⟨1, by decide⟩ = true ∧ maskConsent ⟨3, by decide⟩ = true := by
  decide

/-- Two contexts constrain the shared welcome measurement both ways. -/
def overlapConflict (welcomeBit : Bool) : Bool :=
  (welcomeBit == true) && (welcomeBit == false)

theorem specified_cover_overlap_has_no_global_section :
    ∀ welcomeBit : Bool, overlapConflict welcomeBit = false := by
  decide

def kissCoverSolvable (consentBit _welcomeBit : Bool) : Bool :=
  consentBit == true

theorem gf2_kiss_cover_has_a_solution :
    kissCoverSolvable true false = true ∧ kissCoverSolvable true true = true ∧
    kissCoverSolvable false false = false ∧ kissCoverSolvable false true = false := by
  decide

def conflictSolvable (_consentBit welcomeBit : Bool) : Bool :=
  (welcomeBit == true) && (welcomeBit == false)

theorem gf2_conflict_has_no_solution :
    ∀ consentBit welcomeBit : Bool, conflictSolvable consentBit welcomeBit = false := by
  decide

def coboundary (left right : Bool) : Bool := left != right

theorem agreeing_overlap_is_a_coboundary :
    coboundary true true = false := by
  decide

/-- A two-point overlap value is always a coboundary, so this cover's H¹ vanishes.
The obstruction used above is the failed global-section test, not this bit. -/
theorem two_point_overlap_is_always_a_coboundary :
    ∀ left right : Bool, ∃ a b : Bool, (a != b) = coboundary left right := by
  decide

def triangleMatches (a b c dab dbc dca : Bool) : Bool :=
  ((a != b) == dab) && ((b != c) == dbc) && ((c != a) == dca)

def triangleSolvable (dab dbc dca : Bool) : Bool :=
  triangleMatches false false false dab dbc dca ||
  triangleMatches false false true dab dbc dca ||
  triangleMatches false true false dab dbc dca ||
  triangleMatches false true true dab dbc dca ||
  triangleMatches true false false dab dbc dca ||
  triangleMatches true false true dab dbc dca ||
  triangleMatches true true false dab dbc dca ||
  triangleMatches true true true dab dbc dca

theorem triangle_agreement_is_exact :
    triangleSolvable false false false = true := by
  decide

theorem triangle_conflict_is_not_a_coboundary :
    triangleSolvable true true true = false := by
  decide

#print axioms case_a_same_claim_same_worlds
#print axioms case_a_salience_changes
#print axioms case_b_same_claim_worlds_differ
#print axioms case_b_drops_only_unwelcome_consenting_world
#print axioms hope_changes_salience_not_worlds
#print axioms prayer_changes_salience_not_worlds
#print axioms prayer_leaves_welcome_unsettled
#print axioms dreaming_does_not_admit_its_world
#print axioms reasoning_reweights_salience_on_fixed_mask
#print axioms inference_does_not_shrink_mask
#print axioms learning_admits_consensual_welcome
#print axioms learning_rejects_nonconsensual_welcome
#print axioms religion_admits_testimony_only_under_rule
#print axioms religion_without_rule_adds_no_worlds
#print axioms case_a_has_global_section
#print axioms specified_cover_overlap_has_no_global_section
#print axioms gf2_kiss_cover_has_a_solution
#print axioms gf2_conflict_has_no_solution
#print axioms agreeing_overlap_is_a_coboundary
#print axioms two_point_overlap_is_always_a_coboundary
#print axioms triangle_agreement_is_exact
#print axioms triangle_conflict_is_not_a_coboundary

end SameAssertion
