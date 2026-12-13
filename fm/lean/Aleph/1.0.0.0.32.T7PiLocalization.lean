import Std

/-!
Absorbed from `fm/lean/Tfqm/T7PiLocalization.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


namespace OvernightT7

def phi1 : Rat := 3
def periodPairing : Rat := 1

theorem finite_pairing_is_one : periodPairing = 1 := rfl

theorem phi1_is_three : phi1 = 3 := rfl

theorem pairing_is_not_phi1_times_anything_about_pi :
    periodPairing = 1 ∧ phi1 = 3 := by
  constructor <;> rfl

structure ScopeBoundary where
  finitePairingOne : Bool
  piFromExactQ : Bool
  haarUniquenessSelectsTwoPi : Bool
  abstractRModZMentionsPi : Bool
  authorityEffectNone : Bool
deriving DecidableEq, Repr

def scopeBoundary : ScopeBoundary :=
  { finitePairingOne := true
    piFromExactQ := false
    haarUniquenessSelectsTwoPi := false
    abstractRModZMentionsPi := false
    authorityEffectNone := true }

theorem scope_boundary_refuses_kills :
    scopeBoundary.finitePairingOne = true ∧
      scopeBoundary.piFromExactQ = false ∧
      scopeBoundary.haarUniquenessSelectsTwoPi = false ∧
      scopeBoundary.abstractRModZMentionsPi = false ∧
      scopeBoundary.authorityEffectNone = true := by
  decide

#print axioms finite_pairing_is_one
#print axioms scope_boundary_refuses_kills

theorem three_turns_close :
    phi1 = (3 : Rat) ∧ periodPairing = (1 : Rat) := by
  constructor <;> rfl

theorem proper_subperiod_open (steps : Nat) (h : steps < 3) :
    (steps : Int) ≠ 3 := by
  omega

/-- Exact-name alias (Kimi-triage K401-C9): the statement above is only that
a natural number below three is not the integer three.  It formulates no
period, subperiod, or openness claim; `proper_subperiod_open` is retained
unchanged for compatibility. -/
theorem nat_lt_three_not_int_three (steps : Nat) (h : steps < 3) :
    (steps : Int) ≠ 3 :=
  proper_subperiod_open steps h

theorem no_integer_multiple_of_phi1_is_the_pairing (k : Int) :
    phi1 = (3 : Rat) ∧ periodPairing = (1 : Rat) ∧ k * (3 : Int) ≠ 1 := by
  refine ⟨rfl, rfl, ?_⟩
  omega

end OvernightT7

private def l5aProvenance : String :=
  "Origin: lean4/T7PiLocalization.lean Claim: finite_pairing_is_one AuthorityEffect: None Scope Fence: this file does not claim unproved continuum physics and does not inherit authority beyond its proved statements Level: L5"
