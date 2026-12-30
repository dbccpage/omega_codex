import Gln.AnabelianGeometry.TeichmullerForms.Theta.Holomorphic.Defs
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Volume.KummerTower
import Gln.AnabelianGeometry.TeichmullerForms.Theta.ZhangInequality.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.Theta
open Filter Nil MomentField Theta.Cube Volume

variable {p : ℕ} [Fact p.Prime] {U : Type} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U]
  [FiniteDimensional ℚ_[p] U] {δ : ℚ_[p]} {F : U → Qbar}

theorem IsPureComponent.ratiosDependent (hF : IsPureComponent δ F) (hδ : IsWeilUnit δ)
    (even : ∀ᶠ y in conull U, F (-y) = F y) {I : Type} [Fintype I] (c : I → Qbar) (a : I → U)
    (h : ∀ᶠ y in conull U, F (δ • y) = ∑ i, c i * F (y + a i)) :
    Holomorphic.RatiosDependent F (Module.finrank ℚ_[p] U) := by
  obtain ⟨G, -, hG⟩ := (mem_functions_top hF.isFraction).2
  have pure := hF.of_germ hG.eq
  have G0 := pure.germ_ne_zero
  obtain ⟨s, -, hs, quad⟩ := hδ.quadratic
  have δ0 : δ ≠ 0 := fun h => by simp [h] at quad
  have germ α hα : IsGerm (dilate U α hα G) fun y => F (α • y) := ⟨by
    have onto : Function.Surjective (α • .id : U →ₗ[ℚ_[p]] U) := fun x => ⟨α⁻¹ • x, smul_inv_smul₀ hα x⟩
    filter_upwards [coe_pullback _ onto 0 G, (tendsto_affine _ onto 0).eventually hG.eq] with y h₁ h₂
    exact h₁.trans (h₂.trans (by simp))⟩
  have le := trdeg_cubeField_le G0 ⟨pure.cubeField_fg, fun a _ h => translate_mem_cubeField h a,
    IntermediateField.map_le_iff_le_comap.2 fun _ h => pure.comul_mem h,
    fun O hO _ h => pure.eventually_translate_mem hδ O hO (G.cubeField_le h)⟩ hs quad hδ.norm_lt_one (δ0 := δ0)
    ((germ _ _).unique (hG.congr (by simpa using even))) <| by
      rw [(germ δ δ0).unique ((IsGerm.sum fun i => (IsGerm.const (c i)).mul (hG.translate (a i))).congr h),
        Finset.sum_div]
      simp only [mul_div_assoc]
      exact sum_mem fun i _ => mul_mem (G.cocycleField.algebraMap_mem _) (G.cocycle_mem _)
  intro u v
  obtain ⟨P, P0, hP⟩ := exists_relation_of_trdeg_le le (fun i => G.cocycle (u i) / G.cocycle (v i))
    fun i => isAlgebraic_of_mem_cocycleField G0 (div_mem (G.cocycle_mem _) (G.cocycle_mem _))
  simp only [cocycle, div_div_div_cancel_right₀ G0] at hP
  exact ⟨P, P0, ((MomentField.coe_aeval (fun i => ((hG.translate (u i)).div (hG.translate (v i))).eq) P).and
    (MomentField.eq_zero_iff.1 hP)).mono fun _ h => h.1.symm.trans h.2⟩

end MainClauses.AnabelianReciprocity.Forms.Theta
