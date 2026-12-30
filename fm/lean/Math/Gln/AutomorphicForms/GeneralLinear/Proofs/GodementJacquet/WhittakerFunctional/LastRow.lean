import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.WhittakerFunctional.RightTranslates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.WhittakerColumnInduction₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet
open GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates (rowReplacedIdentity₂ inverseRowEntry e0)

section
variable {n l : ℕ} (L : Fin n) (hL : L.val + 1 = l) (p0 : Fin l) (hp : p0.val + 1 = l)
include hL hp

theorem gam_low (ξ : Fin l → ℝ) (h0 : ξ p0 ≠ 0) : Low l (gam n l ξ) := by
  intro a b hab
  rw [GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates.gam_val L hL p0 hp ξ h0]
  simp only [rowReplacedIdentity₂, of_apply]
  by_cases ha : a.val + 1 = l
  · rw [if_pos ha]
    rcases hab with hab | hab
    · have hb : ¬ b.val < l := by rw [Fin.lt_def] at hab; omega
      rw [if_neg (ne_of_lt hab), OscillatoryIntegralCoordinates.ext, dif_neg hb]
    · omega
  · rw [if_neg ha]

variable (hln : l ≤ n)
include hln

theorem cL_p0 : Fin.castLE hln p0 = L := Fin.ext (by simp; omega)

theorem row_gam (ξ : Fin l → ℝ) (h0 : ξ p0 ≠ 0) : ξ ᵥ* bk l hln (gam n l ξ)⁻¹ = e0 l := by
  funext b
  simp only [vecMul, dotProduct, bk, of_apply]
  rw [GeneralLinearForms.GodementJacquet.OscillatoryIntegralCoordinates.gam_inv L hL p0 hp ξ h0]
  have e : ∀ a : Fin l, ξ a * rowReplacedIdentity₂ l (inverseRowEntry p0 ξ) (Fin.castLE hln a) (Fin.castLE hln b) =
      ξ a * (if a = b then 1 else 0) + (if a = p0 then ξ p0 * (inverseRowEntry p0 ξ (Fin.castLE hln b) - if p0 = b then 1 else 0) else 0) := by
    intro a
    simp only [rowReplacedIdentity₂, of_apply, Fin.castLE_inj, Fin.val_castLE]
    by_cases ha : a = p0
    · rw [if_pos (by rw [ha]; exact hp), if_pos ha, ha]; ring
    · have ha' : ¬ a.val + 1 = l := fun e => ha (Fin.ext (by omega))
      rw [if_neg ha', if_neg ha, add_zero]
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ p0]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hb : (Fin.castLE hln b).val + 1 = l ↔ b = p0 := by
    constructor
    · intro e; exact Fin.ext (by simp at e; omega)
    · intro e; subst e; simpa using hp
  by_cases hbp : b = p0
  · subst hbp
    simp only [inverseRowEntry, if_pos (hb.mpr rfl), e0, if_pos hp, if_true]
    field_simp; ring
  · have hb' : ¬ (Fin.castLE hln b).val + 1 = l := fun e => hbp (hb.mp e)
    have hb2 : ¬ b.val + 1 = l := fun e => hbp (Fin.ext (by omega))
    simp only [inverseRowEntry, if_neg hb', if_neg (Ne.symm hbp), e0, if_neg hb2, sub_zero]
    have : OscillatoryIntegralCoordinates.ext ξ (Fin.castLE hln b) = ξ b := by simp [OscillatoryIntegralCoordinates.ext]
    rw [this]; field_simp; ring

theorem row_low (γ : GL (Fin n) ℝ) (hγ : Low (l - 1) γ) : e0 l ᵥ* bk l hln γ = e0 l := by
  funext b
  simp only [vecMul, dotProduct, bk, of_apply, e0]
  rw [Finset.sum_eq_single p0]
  · rw [if_pos hp, one_mul, cL_p0 L hL p0 hp hln, hγ L _ (Or.inr (by omega))]
    by_cases hb : b = p0
    · rw [hb, cL_p0 L hL p0 hp hln, if_pos rfl, if_pos hp]
    · have : L ≠ Fin.castLE hln b := by
        rw [← cL_p0 L hL p0 hp hln]; intro e; exact hb (Fin.castLE_injective hln e).symm
      have hb2 : ¬ b.val + 1 = l := fun e => hb (Fin.ext (by omega))
      rw [if_neg this, if_neg hb2]
  · intro a _ ha
    have : ¬ a.val + 1 = l := fun e => ha (Fin.ext (by omega))
    rw [if_neg this, zero_mul]
  · simp

theorem dotProduct_bk_mulVec_eq_lst (ξ : Fin l → ℝ) (h0 : ξ p0 ≠ 0) (γ : GL (Fin n) ℝ) (hγ : Low (l - 1) γ) (y : Fin l → ℝ) :
    ξ ⬝ᵥ (bk l hln ((gam n l ξ)⁻¹ * γ) *ᵥ y) = lastEntry y := by
  have hlt : IsLowerTriangular₂ (gam n l ξ)⁻¹ := lt_inv _ ((low_iff l _).mp (gam_low L hL p0 hp ξ h0)).2
  rw [← bk_mul_bk_of_isLowerTriangular l hln _ _ hlt, dotProduct_mulVec, ← vecMul_vecMul, row_gam L hL p0 hp hln ξ h0,
    row_low L hL p0 hp hln γ hγ]
  simp [lastEntry, dotProduct, e0]

end
end GeneralLinearForms.GodementJacquet.WhittakerColumnInduction₂
