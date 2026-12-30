import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.Coefficients
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.ValuesLinear
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.Formula
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.ResidueKernel
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.LogarithmicDerivativePower
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.ResidueNondegenerate
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.Main
import Gln.AnabelianGeometry.Foundations.Curves.DerivationProperties.Main
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalDescent.CoordinateUniformizer
import Gln.AnabelianGeometry.Foundations.Curves.CoordinateReduction.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv.RegularDifferentialsPart22

open PadicSections.G.ThetaVarieties PadicSections.B

section
variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] {C : Cv K Ω}

theorem unif_shift (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) {V : C.CurvePlace₂}
    (hK0 : Δ.K₀ V = 0) {f : C.F} (hf : f ∈ V.1) (hdr : Δ.dr f = 1) :
    IsUnif V (f - algebraMap Ω C.F (C.vl V f)) := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hc := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC
  have hD2 := derivationStatementTwo_holds p K k Ω hp hU C hC Δ
  set τ := un C V with hτd
  have hτ : IsUnif V τ := PadicSections.G.Mv.isUnif_chosen_uniformizer hC.1 V
  have hdrτ : V.1.valuation (Δ.dr τ) = 1 := by
    rw [Δ.hK V τ hτ, hK0, neg_zero, zpow_zero]
  have hdr0 : Δ.dr τ ≠ 0 := PadicSections.G.Mv.derivation_uniformizer_ne_zero₂ Δ hτ
  set f' := f - algebraMap Ω C.F (C.vl V f) with hf'
  have hlt : V.1.valuation f' < 1 := C.valuation_sub_placeValue_lt_one_of_mem hC.1 hΩ V hf
  have hdf' : Δ.dr f' = 1 := by rw [hf', map_sub, Derivation.map_algebraMap, sub_zero, hdr]
  have key : V.1.valuation τ ≤ V.1.valuation f' := by
    by_contra hcon
    push Not at hcon
    have hτ0 : V.1.valuation τ ≠ 0 := Voc_unif_ne_zero V hτ
    have h1 : V.1.valuation (f' / τ) < 1 := by
      rw [map_div₀]; exact (div_lt_one₀ (zero_lt_iff.2 hτ0)).2 hcon
    have h2 := hτ.2 _ h1
    have h3 : V.1.valuation f' ≤ V.1.valuation τ ^ (-(-2 : ℤ)) := by
      have e : f' = f' / τ * τ := by field_simp [PadicSections.G.ThetaVarieties.Cv.ne_zero_of_isUnif₁₀ V hτ]
      rw [e, map_mul, neg_neg, show ((2 : ℤ)) = 1 + 1 by norm_num, zpow_add₀ hτ0, zpow_one]
      exact mul_le_mul_left h2 _
    have h4 := ((hc V τ hτ).2.2.1 f' (-2)).1 h3 (-1) (by norm_num)
    have h5 := hD2.2.2.1 V τ (-1) f' hτ
    rw [h4, mul_zero, hdf'] at h5
    norm_num at h5
    have hin : (Δ.dr τ)⁻¹ ∈ V.1 := by
      rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, hdrτ, inv_one]
    have h6 := (hc V τ hτ).2.2.2 _ hin
    rw [h5] at h6
    have h7 := C.valuation_sub_placeValue_lt_one_of_mem hC.1 hΩ V hin
    rw [h6, map_zero, sub_zero, map_inv₀, hdrτ, inv_one] at h7
    exact lt_irrefl _ h7
  exact ⟨hlt, fun a ha => le_trans (hτ.2 a ha) key⟩

theorem regularDifferentials_lemma1 (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) {V : C.CurvePlace₂} {τ : C.F}
    (hτ : IsUnif V τ) {A : C.F} (hA : A ∈ V.1) : Δ.rs V (A * Δ.dl τ) = C.vl V A := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  set c := C.vl V A with hcd
  have e : A * Δ.dl τ = c • Δ.dl τ + (A - algebraMap Ω C.F c) * Δ.dl τ := by
    rw [Algebra.smul_def]; ring
  rw [e, PadicSections.G.Mv.residue_smul_add hp hU hC Δ V c,
    PadicSections.G.Mv.residue_logDeriv_uniformizer hp hU hC Δ (cartierOperatorStatement_of_derivation derivationStatementTwo_holds) V τ hτ, mul_one]
  have hu := PadicSections.G.Mv.isUnif_chosen_uniformizer hC.1 V
  have h0 : Δ.rs V ((A - algebraMap Ω C.F c) * Δ.dl τ) = 0 := by
    apply PadicSections.G.Mv.residue_eq_zero_of_regular hp hU hC Δ V
    have hlt : V.1.valuation (A - algebraMap Ω C.F c) < 1 := C.valuation_sub_placeValue_lt_one_of_mem hC.1 hΩ V hA
    have hle := hτ.2 _ hlt
    have hτ0 : V.1.valuation τ ≠ 0 := Voc_unif_ne_zero V hτ
    have hsame : V.1.valuation τ = V.1.valuation (un C V) := PadicSections.G.Mv.valuation_uniformizer_eq₂ hτ hu
    have hd1 := Δ.hK V τ hτ
    have hd2 := Δ.hK V (un C V) hu
    have hdu0 : Δ.dr (un C V) ≠ 0 := PadicSections.G.Mv.derivation_uniformizer_ne_zero₂ Δ hu
    have hdu : V.1.valuation (Δ.dr (un C V)) ≠ 0 := (map_ne_zero _).2 hdu0
    unfold CoordinateDerivation₂.dl
    have e2 : (A - algebraMap Ω C.F c) * (Δ.dr τ / τ) / Δ.dr (un C V) =
        ((A - algebraMap Ω C.F c) / τ) * (Δ.dr τ / Δ.dr (un C V)) := by ring
    have hX : V.1.valuation τ ^ (-Δ.K₀ V) ≠ 0 := zpow_ne_zero _ hτ0
    rw [e2, map_mul, map_div₀, map_div₀, hd1, hd2, ← hsame, div_self hX, mul_one]
    exact div_le_one_of_le₀ hle zero_le'
  rw [h0, add_zero]

theorem regularDifferentials_lemma2 (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) {V : C.CurvePlace₂} {a : C.F}
    (ha : a ∈ V.1) {α : C.F} (hα : α ∈ Δ.FormsWithBoundedPoles 0) : Δ.rs V (a * α) = 0 := by
  apply PadicSections.G.Mv.residue_mul_form_eq_zero hp hU hC Δ 0 V a α
  · rw [Finsupp.zero_apply, neg_zero, zpow_zero]
    exact (ValuationSubring.valuation_le_one_iff _ _).2 ha
  · rwa [neg_zero]

end

end PadicSections.G.Mv.RegularDifferentialsPart22
