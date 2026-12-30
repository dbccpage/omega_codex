import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.WedgeLinearTerm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Defs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.GlobalEigensections

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Top AbsoluteGrothendieck.ConstantClassPlane.Free AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ}

theorem ce_memKerY_atEveryPrime (D : ConstantClassModuloVectorDataAtEveryPrime p h R) (w : Fin (R * R) → PowerSeries D.K) :
    w ∈ D.WedgeVanishingKernel ↔ w ∈ D.Kx ∧ ∀ r, PowerSeries.coeff 1 (w r) = 0 := by
  refine ⟨fun hw => ?_, fun hw => Submodule.subset_span hw⟩
  induction hw using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨zero_mem _, fun r => by simp⟩
  | add x y _ _ hx hy => exact ⟨add_mem hx.1 hy.1, fun r => by simp [hx.2 r, hy.2 r]⟩
  | smul a x _ hx => exact ⟨Submodule.smul_mem _ _ hx.1, fun r => by simp [hx.2 r]⟩

theorem coeff_zero_cu0_atEveryPrime (D : ConstantClassModuloVectorDataAtEveryPrime p h R) (r : Fin R) : PowerSeries.coeff 0 (D.cu0 r) = 0 := by
  rw [ConstantClassModuloVectorDataAtEveryPrime.cu0, D.classVectorEqSum, map_sum, map_sum]
  simp only [map_mul, restrictYZero_planeConst, PBAtEveryPrime.br, restrictYZero_planeExp, PowerSeries.coeff_C_mul, coeff_expSeries_eq_pow_div_factorial₂, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
  rw [← map_sum, ← map_sum, D.nn_0, map_zero, map_zero]

theorem exists_coeff_one_cu0_ne_zero_atEveryPrime (D : ConstantClassModuloVectorDataAtEveryPrime p h R) : ∃ r, PowerSeries.coeff 1 (D.cu0 r) ≠ 0 := by
  classical
  by_contra h0
  push Not at h0
  have hβ : ∀ s : Finset (Fin h → ℤ_[p]), ∀ c : (Fin h → ℤ_[p]) → ℤ_[p],
      D.β (∑ a ∈ s, c a • a) = ∑ a ∈ s, D.io (GaussFieldAbelConverse.zc p (c a)) * D.β a := by
    intro s c
    induction s using Finset.induction_on with
    | empty => simpa using fr_β0_atEveryPrime D.toPBAtEveryPrime
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, D.lp_βa, ih, (D.β_smul _ _).1]
  refine D.omegaLinearIndependent.ne_zero ⟨0, D.h_pos⟩ (funext fun r => ?_)
  have h1 := h0 r
  rw [ConstantClassModuloVectorDataAtEveryPrime.cu0, D.classVectorEqSum, map_sum, map_sum] at h1
  simp only [map_mul, restrictYZero_planeConst, PBAtEveryPrime.br, restrictYZero_planeExp, PowerSeries.coeff_C_mul, coeff_expSeries_eq_pow_div_factorial₂, pow_one,
    Nat.factorial_one, Nat.cast_one, div_one] at h1
  have h2 := congrFun (D.β_inj ((hβ _ _).trans (h1.trans (fr_β0_atEveryPrime D.toPBAtEveryPrime).symm))) ⟨0, D.h_pos⟩
  simpa [Finset.sum_apply] using h2

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
