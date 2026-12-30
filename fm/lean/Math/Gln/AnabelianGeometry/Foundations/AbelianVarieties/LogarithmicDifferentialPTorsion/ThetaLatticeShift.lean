import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.ClosedFieldReduction

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ThetaLatticeShift

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem chi_add (T : ThetaVarietyData K Ω) (y : T.Λ) (X X' : T.M) : T.χv y (X + X') = T.χv y X * T.χv y X' := by
  unfold ThetaVarietyData.χv; rw [map_add, toMul_add, Units.val_mul]

theorem chi_zpow (T : ThetaVarietyData K Ω) (y : T.Λ) (n : ℤ) (X : T.M) : T.χv y X ^ n = T.χv (n • y) X := by
  unfold ThetaVarietyData.χv
  rw [map_zsmul, AddMonoidHom.smul_apply, toMul_zsmul, Units.val_zpow_eq_zpow_val]

theorem chi_prod (T : ThetaVarietyData K Ω) {m : ℕ} (y : Fin m → T.Λ) (X : T.M) :
    ∏ k, T.χv (y k) X = T.χv (∑ k, y k) X := by
  unfold ThetaVarietyData.χv
  rw [map_sum, AddMonoidHom.finset_sum_apply, toMul_sum, Units.coe_prod]

theorem chi_zero (T : ThetaVarietyData K Ω) (X : T.M) : T.χv 0 X = 1 := by
  unfold ThetaVarietyData.χv; simp

theorem shift {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {h : ℕ}
    (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) {m : ℕ} (n : Fin m → ℤ) (D y : Fin m → T.M) (hy : ∀ q, y q ∈ T.Λ)
    (hsum : ∑ q, n q • y q = 0) :
    ∃ Q : Ω, Q ≠ 0 ∧ ∀ Y, ∏ q, T.ϑ (Y + (D q + y q)) ^ n q = Q * ∏ q, T.ϑ (Y + D q) ^ n q := by
  let yl : Fin m → T.Λ := fun q => ⟨y q, hy q⟩
  have hyl : ∑ q, n q • yl q = 0 := by
    apply Subtype.ext; simp [yl, hsum]
  refine ⟨∏ q, (((T.c (yl q) : Ωˣ) : Ω) * T.χv (yl q) (D q)) ^ n q, ?_, fun Y => ?_⟩
  · refine Finset.prod_ne_zero_iff.2 fun q _ => zpow_ne_zero _ (mul_ne_zero (Units.ne_zero _) ?_)
    unfold ThetaVarietyData.χv; exact Units.ne_zero _
  · have e1 : ∀ q, T.ϑ (Y + (D q + y q)) = ((T.c (yl q) : Ωˣ) : Ω) * T.χv (yl q) (Y + D q) * T.ϑ (Y + D q) := by
      intro q
      have := hT.o1 (Y + D q) (yl q)
      rw [← add_assoc]; exact this
    simp only [e1, chi_add, mul_zpow, Finset.prod_mul_distrib]
    have e2 : ∏ q, T.χv (yl q) Y ^ n q = 1 := by
      simp only [chi_zpow]
      rw [chi_prod, hyl, chi_zero]
    rw [e2]; ring

end ThetaLatticeShift

end PadicSections.G.Mv
