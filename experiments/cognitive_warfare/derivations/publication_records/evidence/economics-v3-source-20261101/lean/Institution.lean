import Std.Tactic

namespace Institution
def Domain (a b : Int) : Prop := 0 ≤ a ∧ a ≤ 120 ∧ b = 100 - a
def Target (a b : Int) : Bool := decide (0 ≤ a ∧ 0 ≤ b)

theorem witness_states : Domain 80 20 ∧ Domain 120 (-20) := by unfold Domain; decide
theorem ambiguity : (80 : Int) + 20 = 120 + (-20) ∧ Target 80 20 ≠ Target 120 (-20) := by decide
theorem total_threshold (a b : Int) (h : Domain a b) : 100 ≤ a+b := by
  simp only [Domain] at h
  omega
theorem no_total_readout : ¬ ∃ d : Int → Bool, ∀ a b, Domain a b → d (a+b) = Target a b := by
  rintro ⟨d, h⟩
  have h1 := h 80 20 witness_states.1
  have h2 := h 120 (-20) witness_states.2
  change d 100 = true at h1
  change d 100 = false at h2
  rw [h1] at h2
  cases h2
theorem bit_suffices (a b : Int) (h : Domain a b) : Target a b = decide (0 ≤ b) := by
  simp [Target, h.1]

-- Protocol property, not a theorem of universal institutional completeness.
structure Admission where
  evaluated : Bool
  mandate : Bool
def authorized (s : Admission) : Bool := s.evaluated && s.mandate
def transmit (_s : Admission) : Admission := ⟨false, false⟩
def revise (s : Admission) : Admission := ⟨false, s.mandate⟩
theorem transmission_no_promotion (s : Admission) : authorized (transmit s) = false := by rfl
theorem revision_no_promotion (s : Admission) : authorized (revise s) = false := by rfl
theorem authorization_requires_both (s : Admission) : authorized s = true → s.evaluated = true ∧ s.mandate = true := by
  simp [authorized]

-- Compile these exact types as well as audit each named declaration's axioms.
example : Domain 80 20 ∧ Domain 120 (-20) := witness_states
example : ¬ ∃ d : Int → Bool, ∀ a b, Domain a b → d (a+b) = Target a b := no_total_readout
#print axioms witness_states
#print axioms ambiguity
#print axioms total_threshold
#print axioms no_total_readout
#print axioms bit_suffices
#print axioms transmission_no_promotion
#print axioms revision_no_promotion
#print axioms authorization_requires_both
end Institution
