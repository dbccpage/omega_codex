import WitnessedDifference.ExchangeSignCharacter

/-! OWE-110. Operational specification of two labelled output ports with real
in-phase, nonnegative integer arm amplitudes. The two port intensities are the
squares of the sum and difference; reversal of the relative polarity interchanges
the ports. Counts and calibration are the entire input record. -/
namespace WitnessedDifference.ExchangePortObservation

open WitnessedDifference.ExchangeSignCharacter

structure Observation where
  left : Nat
  right : Nat
  ports : Nat × Nat
deriving DecidableEq

def prediction (a b : Nat) (c : ExchangeCharacter) : Nat × Nat :=
  let hi := (a+b)^2
  let lo := ((a-b)+(b-a))^2
  match c.map .r with
  | .positive => (hi,lo)
  | .negative => (lo,hi)

def Fits (o : Observation) (c : ExchangeCharacter) : Prop :=
  prediction o.left o.right c = o.ports

instance (o : Observation) (c : ExchangeCharacter) : Decidable (Fits o c) :=
  inferInstanceAs (Decidable (_ = o.ports))

/-- Return a character precisely when it is the only fit. Both ambiguity and an
inconsistent record withhold a character. -/
def inferCharacter (o : Observation) : Option ExchangeCharacter :=
  match decide (Fits o trivialCharacter), decide (Fits o signCharacter) with
  | true, false => some trivialCharacter
  | false, true => some signCharacter
  | _, _ => none

theorem inferred_iff_unique (o : Observation) (c : ExchangeCharacter) :
    inferCharacter o = some c ↔ Fits o c ∧ ∀ d, Fits o d → d = c := by
  constructor
  · intro pick
    rcases Decidable.em (Fits o trivialCharacter) with ht | ht <;>
      rcases Decidable.em (Fits o signCharacter) with hs | hs <;>
      simp [inferCharacter,ht,hs] at pick
    · subst c
      refine ⟨ht,fun d hd => ?_⟩
      rcases character_eq_trivial_or_sign d with rfl | rfl
      · rfl
      · exact False.elim (hs hd)
    · subst c
      refine ⟨hs,fun d hd => ?_⟩
      rcases character_eq_trivial_or_sign d with rfl | rfl
      · exact False.elim (ht hd)
      · rfl
  · rintro ⟨fit,unique⟩
    rcases character_eq_trivial_or_sign c with rfl | rfl
    · have other : ¬ Fits o signCharacter := fun hs => trivial_ne_sign (unique _ hs).symm
      simp [inferCharacter,fit,other]
    · have other : ¬ Fits o trivialCharacter := fun ht => trivial_ne_sign (unique _ ht)
      simp [inferCharacter,fit,other]

/-- A balanced, nonzero pair of arms with zero counts at the sum port. -/
def darkSum (n : Nat) : Observation := ⟨n+1,n+1,(0,((n+1)+(n+1))^2)⟩

theorem dark_sum_selects (n : Nat) : inferCharacter (darkSum n) = some signCharacter := by
  have high : 0 < ((n+1)+(n+1))^2 := Nat.pow_pos (by omega)
  have low : ((n+1-(n+1))+(n+1-(n+1)))^2 = 0 := by simp
  have hs : Fits (darkSum n) signCharacter := by
    change (_, _) = (_, _)
    exact Prod.ext low rfl
  have ht : ¬ Fits (darkSum n) trivialCharacter := fun eq =>
    (Nat.ne_of_gt high) (congrArg Prod.fst eq)
  simp only [inferCharacter, decide_eq_false ht, decide_eq_true hs]

theorem dark_sum_nontrivial (n : Nat) :
    ∃ c, inferCharacter (darkSum n) = some c ∧ OperationalNontrivial c :=
  ⟨signCharacter, dark_sum_selects n, by intro e; cases e⟩

theorem other_port_selects_trivial :
    inferCharacter ⟨1,1,(4,0)⟩ = some trivialCharacter := rfl

theorem zero_arm_ambiguous (n : Nat) :
    Fits ⟨n,0,(n^2,n^2)⟩ trivialCharacter ∧ Fits ⟨n,0,(n^2,n^2)⟩ signCharacter ∧
    inferCharacter ⟨n,0,(n^2,n^2)⟩ = none := by
  simp [inferCharacter,Fits,prediction,trivialCharacter,signCharacter]

theorem inconsistent_withheld : inferCharacter ⟨1,1,(3,3)⟩ = none := rfl

end WitnessedDifference.ExchangePortObservation
