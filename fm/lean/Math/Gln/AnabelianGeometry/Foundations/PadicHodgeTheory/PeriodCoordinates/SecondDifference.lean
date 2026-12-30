import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.SecondDifferenceVanishing
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section Ser
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}

theorem ringInverse_natCast_succ (S : Sv P r) (n : ℕ) :
    Ring.inverse ((n + 1 : ℕ) : S.K) = S.C.c (((n + 1 : ℕ) : ℂ_[l]))⁻¹ := by
  have hne : ((n + 1 : ℕ) : ℂ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
  have h1 : ((n + 1 : ℕ) : S.K) * S.C.c (((n + 1 : ℕ) : ℂ_[l]))⁻¹ = 1 := by
    rw [← map_natCast S.C.c, ← map_mul, mul_inv_cancel₀ hne, map_one]
  let v : S.Kˣ := ⟨_, _, h1, by rw [mul_comm]; exact h1⟩
  exact Ring.inverse_unit v

def PolarSecondDifference (S : Sv P r) (ζ : S.K ≃+* S.K) {m : ℕ} (p : Fin m → PolarIndex r) (c : Fin m → k.1) (σ : Au l) (hσ : IsIsometryFixingField k σ) :
    S.K →+ ℂ_[l] :=
  PolarCombinationHom S ζ p c + PolarCombinationHom S ζ p c - (PolarCombinationHom S ζ p c).comp (CoefficientTwistRingHom S σ hσ).toAddMonoidHom -
    (PolarCombinationHom S ζ p c).comp (CoefficientTwistRingHom S σ.symm (galois_fixing_symm σ hσ)).toAddMonoidHom

theorem polarSecondDifference_apply (S : Sv P r) (ζ : S.K ≃+* S.K) {m : ℕ} (p : Fin m → PolarIndex r) (c : Fin m → k.1) (σ : Au l)
    (hσ : IsIsometryFixingField k σ) (x : S.K) : PolarSecondDifference S ζ p c σ hσ x = PolarCombination S ζ p c x + PolarCombination S ζ p c x -
      PolarCombination S ζ p c (CoeffTwist S.C.toLr σ x) - PolarCombination S ζ p c (CoeffTwist S.C.toLr σ.symm x) := rfl

theorem continuous_polarSecondDifference (S : Sv P r) (ζ : S.K ≃+* S.K) (hζn : ∀ x, ‖ζ x‖ ≤ ‖x‖) {m : ℕ} (p : Fin m → PolarIndex r)
    (c : Fin m → k.1) (σ : Au l) (hσ : IsIsometryFixingField k σ) : Continuous (PolarSecondDifference S ζ p c σ hσ) := by
  have hσ' := galois_fixing_symm σ hσ
  refine AddMonoidHomClass.continuous_of_bound _ (4 * ∑ i, ‖(c i : ℂ_[l])‖) fun x => ?_
  rw [polarSecondDifference_apply]
  have b1 := norm_polarCombination_le S ζ p c hζn x
  have b2 := norm_polarCombination_le S ζ p c hζn (CoeffTwist S.C.toLr σ x)
  have b3 := norm_polarCombination_le S ζ p c hζn (CoeffTwist S.C.toLr σ.symm x)
  rw [norm_coeffTwist S.C.toLr σ hσ.1] at b2
  rw [norm_coeffTwist S.C.toLr σ.symm hσ'.1] at b3
  have n1 := norm_sub_le (PolarCombination S ζ p c x + PolarCombination S ζ p c x - PolarCombination S ζ p c (CoeffTwist S.C.toLr σ x))
    (PolarCombination S ζ p c (CoeffTwist S.C.toLr σ.symm x))
  have n2 := norm_sub_le (PolarCombination S ζ p c x + PolarCombination S ζ p c x) (PolarCombination S ζ p c (CoeffTwist S.C.toLr σ x))
  have n3 := norm_add_le (PolarCombination S ζ p c x) (PolarCombination S ζ p c x)
  linarith
end Ser
end PadicSections.G.LocalCurveModels
