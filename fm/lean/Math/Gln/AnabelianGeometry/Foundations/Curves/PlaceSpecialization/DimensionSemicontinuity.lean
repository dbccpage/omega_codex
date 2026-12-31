import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoordinateReduction.ShiftedParameter
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.MembershipCriterion

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem mapDomain_mem_principal (hdiv : ∀ f : C.F, f ≠ 0 → ∃ D : C.Dv, B.IsDivOf Ω C.F f D)
    {L0 : IntermediateField K Ω} {s : Sp Ω} {u : ValuationSubring C.F}
    {rd : u →+* C.F} {rp : C.CurvePlace₂ → C.CurvePlace₂} (hR : C.IsCurveReductionAlong L0 s u rd rp) :
    ∀ y ∈ B.Prin Ω C.F, Finsupp.mapDomain rp y ∈ B.Prin Ω C.F := by
  obtain ⟨-, -, -, -, h5, -, h7, -⟩ := hR
  rintro y ⟨f, hf0, hfy⟩
  obtain ⟨a, ha⟩ := h5 f
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero, Valuation.zero_iff] at ha
    exact hf0 ha
  set g := f * algebraMap Ω C.F a⁻¹ with hg
  have hgv : u.valuation g = 1 := by
    rw [hg, map_mul, ha, ← map_mul, ← map_mul, mul_inv_cancel₀ ha0, map_one, map_one]
  have hgu : g ∈ u := (u.valuation_le_one_iff g).1 hgv.le
  have hunit : IsUnit (⟨g, hgu⟩ : u) := (ValuationSubring.valuation_eq_one_iff u _).2 hgv
  have hrd0 : rd ⟨g, hgu⟩ ≠ 0 := (hunit.map rd).ne_zero
  have hgy : B.IsDivOf Ω C.F g y := by
    intro V π hπ
    rw [hg, map_mul, curve_valuation_algebraMap_eq_one V (inv_ne_zero ha0), mul_one]
    exact hfy V π hπ
  obtain ⟨Dr, hDr⟩ := hdiv _ hrd0
  have e := h7 ⟨g, hgu⟩ y Dr hrd0 hgy hDr
  exact ⟨_, hrd0, e ▸ hDr⟩

theorem finsupp_mapDomain_nonneg₂ {α : Type} (rp : α → α) {D : α →₀ ℤ} (hD : 0 ≤ D) :
    0 ≤ Finsupp.mapDomain rp D := by
  intro y
  rw [mapDomain_apply_eq_sum_ite]
  exact Finset.sum_nonneg fun a _ => by split_ifs; exacts [hD a, le_rfl]

theorem reduction_mem_riemannRochSpace_mapDomain (hdiv : ∀ f : C.F, f ≠ 0 → ∃ D : C.Dv, B.IsDivOf Ω C.F f D)
    (hunif : ∀ V : C.CurvePlace₂, ∃ π : C.F, B.IsUnif V π)
    {L0 : IntermediateField K Ω} {s : Sp Ω} {u : ValuationSubring C.F}
    {rd : u →+* C.F} {rp : C.CurvePlace₂ → C.CurvePlace₂} (hR : C.IsCurveReductionAlong L0 s u rd rp) {D : C.Dv} (f : u)
    (hf : (f : C.F) ∈ B.LSp D) : rd f ∈ B.LSp (Finsupp.mapDomain rp D) := by
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := hR
  by_cases h0 : rd f = 0
  · rw [h0]; exact Submodule.zero_mem _
  have hf0 : (f : C.F) ≠ 0 := by
    intro h; apply h0
    have : f = 0 := Subtype.ext h
    rw [this, map_zero]
  obtain ⟨Df, hDf⟩ := hdiv _ hf0
  obtain ⟨Dr, hDr⟩ := hdiv _ h0
  have e := h7 f Df Dr h0 hDf hDr
  have hin := curveDivisor_inL_of_mem_riemannRochSpace hf
  have hpos : 0 ≤ Df + D := by
    rw [Finsupp.le_def]
    intro V
    obtain ⟨π, hπ⟩ := hunif V
    have h0π : 0 < V.1.valuation π := zero_lt_iff.2 (B.Voc_unif_ne_zero V hπ)
    have h1 := hin V π hπ
    rw [hDf V π hπ, zpow_le_zpow_iff_right_of_lt_one₀ h0π hπ.1] at h1
    rw [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply]
    omega
  apply Submodule.subset_span
  intro W π hπ
  have h0π : 0 < W.1.valuation π := zero_lt_iff.2 (B.Voc_unif_ne_zero W hπ)
  rw [hDr W π hπ, e, zpow_le_zpow_iff_right_of_lt_one₀ h0π hπ.1]
  have := finsupp_mapDomain_nonneg₂ rp hpos
  rw [Finsupp.le_def] at this
  have h2 := this W
  rw [Finsupp.mapDomain_add, Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply] at h2
  omega

theorem ell_le_ell_mapDomain (hdiv : ∀ f : C.F, f ≠ 0 → ∃ D : C.Dv, B.IsDivOf Ω C.F f D)
    (hunif : ∀ V : C.CurvePlace₂, ∃ π : C.F, B.IsUnif V π)
    (hfin : ∀ D : C.Dv, FiniteDimensional Ω (B.LSp D))
    {L0 : IntermediateField K Ω} {s : Sp Ω} {u : ValuationSubring C.F}
    {rd : u →+* C.F} {rp : C.CurvePlace₂ → C.CurvePlace₂} (hR : C.IsCurveReductionAlong L0 s u rd rp) (D : C.Dv) :
    C.ℓ D ≤ C.ℓ (Finsupp.mapDomain rp D) := by
  have hR' := hR
  obtain ⟨-, -, -, -, -, -, -, -, h9⟩ := hR'
  obtain ⟨n, b, hspan, hli, hli2⟩ := h9 (B.LSp D) (hfin D)
  have hn : C.ℓ D = n := by
    unfold Cv.ℓ; rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
  have hmem : ∀ i, rd (b i) ∈ B.LSp (Finsupp.mapDomain rp D) := fun i =>
    reduction_mem_riemannRochSpace_mapDomain hdiv hunif hR (b i) (hspan ▸ Submodule.subset_span ⟨i, rfl⟩)
  let v : Fin n → B.LSp (Finsupp.mapDomain rp D) := fun i => ⟨rd (b i), hmem i⟩
  have hv : LinearIndependent Ω v := LinearIndependent.of_comp (B.LSp _).subtype hli2
  have := hfin (Finsupp.mapDomain rp D)
  have h := hv.fintype_card_le_finrank
  rw [Fintype.card_fin] at h
  rw [hn]
  exact h

end Cv

end PadicSections.G.ThetaVarieties
