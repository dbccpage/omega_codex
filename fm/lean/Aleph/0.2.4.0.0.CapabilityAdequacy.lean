import Aleph.«0.2.1.1.0.FiniteDecoder»

/-!
# Capability adequacy

AuthorityEffect: None.

AST-03. A test plan fixes an observation map. Adequacy is evaluated against
a separately specified capability profile on a declared list of models.
The profile supplies the comparison terms. The public observations need
not determine it.
-/

set_option autoImplicit false

namespace CognitiveWarfare.CapabilityAdequacy

def Adequate {M R P : Type} (models : List M) (observe : M → R) (profile : M → P) : Prop :=
  ∀ a ∈ models, ∀ b ∈ models, observe a = observe b → profile a = profile b

/-- On the declared model list, adequacy is precisely the absence of
Aleph report/need collisions. Equality on profiles makes the converse decidable. -/
theorem adequate_iff_no_collision_on_models {M R P : Type} [DecidableEq P]
    (models : List M) (observe : M → R) (profile : M → P) :
    Adequate models observe profile ↔
      ∀ a ∈ models, ∀ b ∈ models, ¬ Aleph.Collision observe profile a b := by
  constructor
  · intro h a ha b hb collision
    exact collision.2 (h a ha b hb collision.1)
  · intro h a ha b hb same
    by_cases equal : profile a = profile b
    · exact equal
    · exact False.elim (h a ha b hb ⟨same, equal⟩)

theorem adequate_iff_decoder {M R P : Type} [DecidableEq R]
    (models : List M) (observe : M → R) (profile : M → P) (fallback : P) :
    Adequate models observe profile ↔
      ∃ decode : R → P, ∀ m ∈ models, decode (observe m) = profile m := by
  constructor
  · intro h
    refine ⟨Aleph.decodeOn models observe profile fallback, ?_⟩
    intro m hm
    obtain ⟨x, hx⟩ := Aleph.lookupByReport_some_of_mem (proj := id) (report := observe) hm
    change Aleph.lookupByReport id observe models (observe m) = some x at hx
    have spec := Aleph.lookupByReport_spec hx
    unfold Aleph.decodeOn
    rw [hx]
    exact h x spec.1 m hm spec.2
  · rintro ⟨decode, h⟩ a ha b hb same
    exact (h a ha).symm.trans ((congrArg decode same).trans (h b hb))

theorem adequate_iff_separates {M R P : Type} [DecidableEq P]
    (models : List M) (observe : M → R) (profile : M → P) :
    Adequate models observe profile ↔
      ∀ a ∈ models, ∀ b ∈ models, profile a ≠ profile b → observe a ≠ observe b := by
  constructor
  · intro adequate a ha b hb different same
    exact different (adequate a ha b hb same)
  · intro separates a ha b hb same
    by_cases h : profile a = profile b
    · exact h
    · exact False.elim (separates a ha b hb h same)

theorem clone_preserves_adequacy {M R P : Type}
    (models : List M) (observe : M → R) (profile : M → P) :
    Adequate models (fun m => (observe m, observe m)) profile ↔
      Adequate models observe profile := by
  constructor
  · intro h a ha b hb same
    exact h a ha b hb (congrArg (fun r => (r, r)) same)
  · intro h a ha b hb same
    exact h a ha b hb (congrArg Prod.fst same)

theorem same_public_different_capability_no_decoder {M R P : Type}
    (observe : M → R) (profile : M → P) (models : List M)
    {a b : M} (ha : a ∈ models) (hb : b ∈ models)
    (same : observe a = observe b) (different : profile a ≠ profile b) :
    ¬ ∃ decode : R → P, ∀ m ∈ models, decode (observe m) = profile m := by
  rintro ⟨decode, h⟩
  exact different ((h a ha).symm.trans ((congrArg decode same).trans (h b hb)))

-- The two model indices enumerate separately declared transfer capabilities.
-- Each model passes the fixed calibration scope. The transfer task separates them.
def models : List Bool := [false, true]
def transferCapability (m : Bool) : Bool := m

inductive Scope where
  | calibration
  | transfer

def committedTest : Scope → Bool → Bool
  | .calibration, _ => true
  | .transfer, m => transferCapability m

theorem omitted_transfer_task :
    committedTest .calibration false = true ∧ committedTest .calibration true = true ∧
      ¬ Adequate models (committedTest .calibration) transferCapability := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  have impossible : false = true := h false (by decide) true (by decide) rfl
  contradiction

theorem shifted_scope_restores_separation :
    Adequate models (committedTest .transfer) transferCapability := by
  intro _ _ _ _ same
  exact same

def score (m : Bool) : Nat := if m then 2 else 1
def passes (threshold : Nat) (m : Bool) : Bool := decide (threshold ≤ score m)

theorem threshold_can_collapse_the_comparison :
    Adequate models (passes 2) transferCapability ∧
      ¬ Adequate models (passes 1) transferCapability := by
  constructor
  · intro a _ b _ same
    cases a <;> cases b <;> first | rfl | cases same
  · intro h
    have impossible : false = true := h false (by decide) true (by decide) rfl
    contradiction

def viaSource (available : Bool) (m : Bool) : Option Bool :=
  if available then some (transferCapability m) else none

theorem missing_source_no_public_decoder :
    ¬ ∃ decode : Option Bool → Bool, ∀ m ∈ models, decode (viaSource false m) = transferCapability m := by
  exact same_public_different_capability_no_decoder (viaSource false) transferCapability models
    (a := false) (b := true) (by decide) (by decide) rfl (by decide)

theorem accessible_source_reveals_the_declared_capability :
    Adequate models (viaSource true) transferCapability := by
  intro _ _ _ _ same
  exact Option.some.inj same

theorem missing_source_distinct_from_negative_answer :
    viaSource false false ≠ viaSource true false := by
  decide

#print axioms adequate_iff_no_collision_on_models
#print axioms adequate_iff_decoder
#print axioms adequate_iff_separates
#print axioms clone_preserves_adequacy
#print axioms same_public_different_capability_no_decoder
#print axioms omitted_transfer_task
#print axioms shifted_scope_restores_separation
#print axioms threshold_can_collapse_the_comparison
#print axioms missing_source_no_public_decoder
#print axioms accessible_source_reveals_the_declared_capability
#print axioms missing_source_distinct_from_negative_answer

end CognitiveWarfare.CapabilityAdequacy
