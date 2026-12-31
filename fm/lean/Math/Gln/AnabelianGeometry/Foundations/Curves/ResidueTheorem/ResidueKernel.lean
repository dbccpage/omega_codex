import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.LeadingCoefficient

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section
variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω]

theorem residue_mul_form_eq_zero (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C)
    (D : C.Dv) (V : C.CurvePlace₂) (a h : C.F)
    (ha : V.1.valuation a ≤ V.1.valuation (un C V) ^ (-D V)) (hh : h ∈ Δ.FormsWithBoundedPoles (-D)) :
    Δ.rs V (a * h) = 0 := by
  have ht := isUnif_chosen_uniformizer hC.1 V
  have hvt := B.Voc_unif_ne_zero V ht
  apply residue_eq_zero_of_regular hp hU hC Δ V
  have hL := (PadicSections.G.FunctionsWithSameDivisor.mem_riemannRochSpace_iff₃.1 hh) V (un C V) ht
  rw [map_div₀, map_mul, Δ.hK V _ ht, div_eq_mul_inv, ← zpow_neg, neg_neg]
  have e1 : V.1.valuation a * V.1.valuation h ≤
      V.1.valuation (un C V) ^ (-D V) * V.1.valuation (un C V) ^ (-(Δ.K₀ V + (-D) V)) :=
    mul_le_mul' ha hL
  have e2 := mul_le_mul_left e1 (V.1.valuation (un C V) ^ Δ.K₀ V)
  refine e2.trans (le_of_eq ?_)
  rw [← zpow_add₀ hvt, ← zpow_add₀ hvt, Finsupp.neg_apply]
  have : -D V + -(Δ.K₀ V + -D V) + Δ.K₀ V = 0 := by ring
  rw [this, zpow_zero]

theorem valuation_le_of_residues_eq_zero (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C)
    (D : C.Dv) (V : C.CurvePlace₂) (d' : ℤ) (h : C.F) (hh : h ∈ Δ.FormsWithBoundedPoles (-D))
    (hz : ∀ j ∈ Finset.Ioc (D V) d', Δ.rs V ((un C V) ^ (-j) * h) = 0) :
    V.1.valuation h ≤ V.1.valuation (un C V) ^ (-(Δ.K₀ V - d')) := by
  have ht := isUnif_chosen_uniformizer hC.1 V
  have hvt := B.Voc_unif_ne_zero V ht
  have ht0 := uniformizer_ne_zero₄ ht
  have hd := derivation_uniformizer_ne_zero₂ Δ ht
  by_cases h0 : h = 0
  · rw [h0, map_zero]; exact zero_le
  obtain ⟨Dh, hDh⟩ := PadicSections.G.CapCntZ.div_exists hC.1 h0
  have hm := hDh V _ ht
  have hL := (PadicSections.G.FunctionsWithSameDivisor.mem_riemannRochSpace_iff₃.1 hh) V (un C V) ht
  rw [hm] at hL
  simp only [Finsupp.add_apply, Finsupp.neg_apply] at hL
  rw [valuation_uniformizer_zpow_le_zpow_iff ht] at hL
  rw [hm, valuation_uniformizer_zpow_le_zpow_iff ht]
  by_contra hlt
  push Not at hlt
  set j := Dh V + Δ.K₀ V + 1
  have hj : j ∈ Finset.Ioc (D V) d' := Finset.mem_Ioc.2 ⟨by omega, by omega⟩
  have h1 := hz j hj
  unfold CoordinateDerivation₂.rs at h1
  apply laurentCoeff_one_ne_zero_of_simple_pole hp hU hC V _ ht _ _ h1
  rw [map_div₀, map_mul, map_zpow₀, hm, Δ.hK V _ ht, div_eq_mul_inv, ← zpow_neg, ← zpow_add₀ hvt,
    ← zpow_add₀ hvt]
  congr 1
  omega

end

end PadicSections.G.Mv
