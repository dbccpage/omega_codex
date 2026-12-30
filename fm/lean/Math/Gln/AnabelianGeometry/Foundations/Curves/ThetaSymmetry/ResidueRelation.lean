import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSymmetry.PolarCoefficient

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {C : Cv K Ω}

theorem exists_units_residue_sum_eq_zero (hC : C.IsCurveModelWithThetaCharacteristic) (hc : C.HasLaurentCoefficients) (Φ : C.Frm) :
    ∃ u : C.CurvePlace₂ → Ωˣ, ∀ V V' : C.CurvePlace₂, V ≠ V' → ∀ f ∈ B.LSp (2 • C.κ + C.pnt V + C.pnt V'),
      (u V : Ω) * ResidueCoefficient Φ V f + (u V' : Ω) * ResidueCoefficient Φ V' f = 0 := by
  have hex : ∀ V : C.CurvePlace₂, V ≠ C.inf → ∃ f ∈ B.LSp (2 • C.κ + C.pnt V + C.pnt C.inf),
      ResidueCoefficient Φ V f ≠ 0 ∧ ResidueCoefficient Φ C.inf f ≠ 0 := fun V h => exists_residueCoefficient_ne_zero_pair hC hc Φ h
  choose! fV hfV hfV1 hfV2 using hex
  let u : C.CurvePlace₂ → Ωˣ := fun V => if h : V = C.inf then 1 else
    Units.mk0 (-(ResidueCoefficient Φ C.inf (fV V)) / ResidueCoefficient Φ V (fV V))
      (div_ne_zero (neg_ne_zero.2 (hfV2 V h)) (hfV1 V h))
  have hu1 : (u C.inf : Ω) = 1 := by simp only [u, dif_pos rfl, Units.val_one]
  have ka : ∀ V, V ≠ C.inf → ∀ f ∈ B.LSp (2 • C.κ + C.pnt V + C.pnt C.inf),
      (u V : Ω) * ResidueCoefficient Φ V f + ResidueCoefficient Φ C.inf f = 0 := by
    intro V hV f hf
    have hM := residueCoefficient_cross_mul hC hc Φ hV hf (hfV V hV)
    have h1 := hfV1 V hV
    simp only [u, dif_neg hV, Units.val_mk0]
    rw [div_mul_eq_mul_div, neg_mul, neg_div, neg_add_eq_sub, sub_eq_zero, eq_div_iff h1]
    linear_combination -hM
  refine ⟨u, fun V V' hne f hf => ?_⟩
  by_cases hV : V = C.inf
  · subst hV
    have hV' : V' ≠ C.inf := fun h => hne h.symm
    have hf' : f ∈ B.LSp (2 • C.κ + C.pnt V' + C.pnt C.inf) := by rwa [add_right_comm]
    have := ka V' hV' f hf'
    rw [hu1]
    linear_combination this
  by_cases hV' : V' = C.inf
  · subst hV'
    have := ka V hV f hf
    rw [hu1]
    linear_combination this
  have hVV' : V' ≠ V := fun h => hne h.symm
  have hVi : C.inf ≠ V := fun h => hV h.symm
  have hV'i : C.inf ≠ V' := fun h => hV' h.symm
  set E := 2 • C.κ + C.pnt V + C.pnt V' + C.pnt C.inf with hEdef
  have hEV : E V = (2 • C.κ) V + 1 := by
    rw [hEdef, divisor_add_point_apply, divisor_add_point_apply, divisor_add_point_apply, if_pos rfl, if_neg hVV', if_neg hVi]; ring
  have hEV' : E V' = (2 • C.κ) V' + 1 := by
    rw [hEdef, divisor_add_point_apply, divisor_add_point_apply, divisor_add_point_apply, if_pos rfl, if_neg hne, if_neg hV'i]; ring
  have hEi : E C.inf = (2 • C.κ) C.inf + 1 := by
    rw [hEdef, divisor_add_point_apply, divisor_add_point_apply, divisor_add_point_apply, if_pos rfl, if_neg hV, if_neg hV']; ring
  have hle1 : B.LSp (2 • C.κ + C.pnt V + C.pnt V') ≤ B.LSp E :=
    riemannRochSpace_mono_of_isFunField hC.1.1 (by intro W; rw [hEdef, divisor_add_point_apply (2 • C.κ + C.pnt V + C.pnt V')]; split_ifs <;> omega)
  have hle2 : B.LSp (2 • C.κ + C.pnt V' + C.pnt C.inf) ≤ B.LSp E := by
    rw [show E = 2 • C.κ + C.pnt V' + C.pnt C.inf + C.pnt V by rw [hEdef]; abel]
    exact riemannRochSpace_mono_of_isFunField hC.1.1 (by intro W; rw [divisor_add_point_apply (2 • C.κ + C.pnt V' + C.pnt C.inf)]; split_ifs <;> omega)
  have hfE := hle1 hf
  have hbE := hle2 (hfV V' hV')
  set c := ResidueCoefficient Φ V' f / ResidueCoefficient Φ V' (fV V') with hcdef
  have hc2 : c * ResidueCoefficient Φ V' (fV V') = ResidueCoefficient Φ V' f := by
    rw [hcdef]; field_simp [hfV1 V' hV']
  have haE : (1 : Ω) • f + (-c) • fV V' ∈ B.LSp E :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hfE) (Submodule.smul_mem _ _ hbE)
  have ha0 : ResidueCoefficient Φ V' ((1 : Ω) • f + (-c) • fV V') = 0 := by
    rw [residueCoefficient_smul_add_smul hc]; linear_combination -hc2
  have ha := (mem_sub_point_iff_residueCoefficient_eq_zero hc Φ hEV' haE).2 ha0
  rw [show E - C.pnt V' = 2 • C.κ + C.pnt V + C.pnt C.inf by rw [hEdef]; abel] at ha
  have ka1 := ka V hV _ ha
  have ka2 := ka V' hV' _ (hfV V' hV')
  have hy1 : ResidueCoefficient Φ V (fV V') = 0 := by
    refine (mem_sub_point_iff_residueCoefficient_eq_zero hc Φ hEV hbE).1 ?_
    rw [show E - C.pnt V = 2 • C.κ + C.pnt V' + C.pnt C.inf by rw [hEdef]; abel]
    exact hfV V' hV'
  have hx3 : ResidueCoefficient Φ C.inf f = 0 := by
    refine (mem_sub_point_iff_residueCoefficient_eq_zero hc Φ hEi hfE).1 ?_
    rw [show E - C.pnt C.inf = 2 • C.κ + C.pnt V + C.pnt V' by rw [hEdef]; abel]
    exact hf
  rw [residueCoefficient_smul_add_smul hc, residueCoefficient_smul_add_smul hc] at ka1
  linear_combination ka1 + c * ka2 - (u V' : Ω) * hc2 + (u V : Ω) * c * hy1 - hx3

end Cv

end PadicSections.G.ThetaVarieties
