import RationalQubitCarrier
import Aleph.«1.2.0.0.3.AcceptanceLawCollision»

/-! Two additional rational preparations agree on a diagonal effect while
a different effect separates them perfectly. -/

namespace OmegaCodex.Cosmos.CoherentPreparations

open RationalQubitCarrier

def plus : Hermitian := ⟨1/2, 1/2, 1/2, 0⟩
def minus : Hermitian := ⟨1/2, 1/2, -(1/2), 0⟩

theorem plus_positive : Positive plus := by
  intro u v w z
  have hu := square_nonnegative (u+w)
  have hv := square_nonnegative (v+z)
  dsimp [quadratic, plus]
  grind

theorem minus_positive : Positive minus := by
  intro u v w z
  have hu := square_nonnegative (u-w)
  have hv := square_nonnegative (v-z)
  dsimp [quadratic, minus]
  grind

def plusState : Density := ⟨plus, plus_positive, by decide +kernel⟩
def minusState : Density := ⟨minus, minus_positive, by decide +kernel⟩

theorem complement_plus : complement plus = minus := by decide +kernel

def plusEffect : Effect := ⟨plus, plus_positive, complement_plus.symm ▸ minus_positive⟩
def zEffect : Effect := diagEffect 0 1 (by decide) (by decide) (by decide) (by decide)

/-- The two supplied states have identical computational-basis statistics. -/
theorem agree_on_z : read plusState zEffect = 1/2 ∧ read minusState zEffect = 1/2 := by
  constructor <;> rw [read_formula] <;> decide +kernel

/-- Even knowing the law for every diagonal effect leaves these preparations
indistinguishable within that family of measurements. -/
theorem agree_on_diagonal (r s : _root_.Rat) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let e := diagEffect r s hr0 hr1 hs0 hs1
    read plusState e = (r+s)/2 ∧ read minusState e = (r+s)/2 := by
  dsimp only
  constructor <;> rw [read_formula] <;> dsimp [plusState, minusState, plus, minus, diagEffect, diag] <;> grind

/-- The positive effect for the plus state perfectly separates the pair. -/
theorem separated_by_plus : read plusState plusEffect = 1 ∧ read minusState plusEffect = 0 := by
  constructor <;> rw [read_formula] <;> decide +kernel

theorem states_distinct : plusState ≠ minusState := by
  intro h
  have e := congrArg (fun d => read d plusEffect) h
  rw [separated_by_plus.1, separated_by_plus.2] at e
  exact (by decide : (1 : _root_.Rat) ≠ 0) e

/-- Supplying the two coherent states on the colliding preparations requires more
than a common encoder with only the reported acceptance law as input. -/
theorem no_law_only_encoder (side : Bool) (f : (Bool → _root_.Rat) → Density) :
    ¬ (f (AcceptanceLawCollision.acceptanceLaw side .refuted) = plusState ∧
       f (AcceptanceLawCollision.acceptanceLaw side .unresolved) = minusState) := by
  rintro ⟨hp, hm⟩
  exact states_distinct (hp.symm.trans ((AcceptanceLawCollision.downstream_collision side f).trans hm))

end OmegaCodex.Cosmos.CoherentPreparations
