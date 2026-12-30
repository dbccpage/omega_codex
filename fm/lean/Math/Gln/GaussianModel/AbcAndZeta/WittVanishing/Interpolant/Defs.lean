import Gln.ForMathlib.Polynomial.Multivariate.TaylorMatrix
import Gln.GaussianModel.AbcAndZeta.WittVanishing.DigitHeight.SmallIntegers
import Gln.GaussianModel.AbcAndZeta.WittVanishing.DigitHeight.LargeDenominatorHeight
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open NumberField Discrete DigitHeight WittVanishing Finset Function Matrix ParabolicBundle

noncomputable section

namespace FractionHeight

variable {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] {d n : ℕ}

variable (ι d) in
abbrev BoxExponent : Type := ι → Fin (d + 1)

def degree (e : BoxExponent ι d) : ℕ := ∑ i, (e i : ℕ)

variable (n) in
def Interpolates (τ : ι → R) (c : BoxExponent ι d → ℤ) (y : R) : Prop :=
  ∀ e, degree e < n → (taylorMatrix τ *ᵥ (c ·)) e = if e = 0 then y else 0

theorem taylorMatrix_update_mulVec (g : ι → R) (i : ι) (s : R) (c : BoxExponent ι d → R) (e) :
    (taylorMatrix (update g i s) *ᵥ c) e = ∑ m : Fin (d + 1),
      (m : ℕ).choose (e i) * s ^ (m - e i : ℕ) *
        (taylorMatrix (update g i 0) *ᵥ c) (update e i m) := by
  have entry (e') : taylorMatrix (update g i s) e e' = ∑ m : Fin (d + 1),
      (m : ℕ).choose (e i) * s ^ (m - e i : ℕ) * taylorMatrix (update g i 0) (update e i m) e' := by
    simp only [taylorMatrix, ← mul_prod_erase _ _ (mem_univ i), update_self]
    rw [sum_eq_single (e' i) (fun m _ ne => ?_) (by simp)]
    · simp +contextual [prod_congr rfl, update_of_ne, mem_erase]
    obtain lt | lt := ne.lt_or_gt
    · simp [Nat.sub_ne_zero_of_lt lt]
    · simp [Nat.choose_eq_zero_of_lt lt]
  simp only [mulVec, dotProduct, entry, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

theorem taylorMatrix_mul_mulVec (q s : ι → R) (c : BoxExponent ι d → R) (e) :
    (taylorMatrix (q * s) *ᵥ fun e' => (∏ i, q i ^ ((e' i).rev : ℕ)) * c e') e =
      (∏ i, q i ^ ((e i).rev : ℕ)) * (taylorMatrix s *ᵥ c) e := by
  simp only [mulVec, dotProduct, mul_sum, ← mul_assoc, taylorMatrix, ← prod_mul_distrib]
  refine sum_congr rfl fun e' _ => congrArg (· * _) (prod_congr rfl fun i _ => ?_)
  obtain lt | le := lt_or_ge (e' i : ℕ) (e i)
  · simp [Nat.choose_eq_zero_of_lt lt]
  · simp [show ((e i).rev : ℕ) = (e' i - e i) + (e' i).rev by grind, -Fin.val_rev]
    ring

end FractionHeight

namespace DigitHeight.HeightScales

variable {F ι : Type} [Field F] [NumberField F] {n : ℕ} (S : HeightScales F n) [Fintype ι]
  [LinearOrder ι]

structure IsFarChain (t : ι → 𝓞 F) (q : ι → ℕ) : Prop where
  far i : HasDominantDenominator (t i) (q i)
  isCoprime i j : i < j → ∀ v : Fin (S.U ^ 38 + 1), IsCoprime (q j : 𝓞 F) (t i + (v + 1 : ℕ) * q i)
  sum_log_le : ∑ i, Real.log (q i) ≤ S.W ^ 2 * S.J

end DigitHeight.HeightScales
