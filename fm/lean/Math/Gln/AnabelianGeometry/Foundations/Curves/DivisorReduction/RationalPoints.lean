import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.OrderInequality
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.Main
import Gln.AnabelianGeometry.Foundations.Curves.LaurentExpansion.Main

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

section
variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {p : ℕ} {C : Cv K Ω} {s : Sp Ω} {u : ValuationSubring C.F}
  {rd : u →+* C.F} {rp : C.CurvePlace₂ → C.CurvePlace₂}

theorem reduction_place_eq_of_hasRationalBasesOfPoleSpaces (H : IsReductionSetting k p C s u rd rp) {P : C.CurvePlace₂} (hEB : HasRationalBasesOfPoleSpaces k C P) :
    rp P = P := by
  have hF : B.IsFunField Ω C.F := H.2.2.1.1
  have hΩ : IsAlgClosed Ω := H.2.1.2.2.1
  haveI := hΩ
  have hg := H.2.2.1.2.1
  by_contra hne
  obtain ⟨n, e, he, hei, hsp⟩ := hEB (2 * C.g + 1)
  have hD : ∀ V, V ≠ P → (((2 * C.g + 1 : ℕ) : ℤ) • Finsupp.single P 1 : C.Dv) V = 0 :=
    fun V hV => by simp [Finsupp.single_apply, Ne.symm hV]
  have hex : ∃ i, e i ∉ P.1 := by
    by_contra hall
    push_neg at hall
    have hle : B.LSp (((2 * C.g + 1 : ℕ) : ℤ) • Finsupp.single P 1 : C.Dv) ≤ B.LSp (0 : C.Dv) := by
      rw [← hsp, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      show e i ∈ B.LSp (0 : C.Dv)
      rw [PadicSections.G.mem_riemannRochSpace_iff_inL₃]
      intro V t ht
      rw [Finsupp.zero_apply, neg_zero, zpow_zero, V.1.valuation_le_one_iff]
      by_cases hV : V = P
      · subst hV; exact hall i
      · exact C.mem_place_of_mem_riemannRochSpace_of_apply_eq_zero hF hΩ (hD V hV) (hsp ▸ Submodule.subset_span ⟨i, rfl⟩)
    haveI : FiniteDimensional Ω (B.LSp (0 : C.Dv)) := (hg.1 _).1
    have h1 := Submodule.finrank_mono hle
    have hc : ((2 * C.g + 1 : ℕ) : ℤ) = 2 * (C.g : ℤ) + 1 := by push_cast; ring
    have hdd : B.HDiv.deg (((2 * C.g + 1 : ℕ) : ℤ) • Finsupp.single P 1 : C.Dv) =
        ((2 * C.g + 1 : ℕ) : ℤ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one, divisor_deg_single_of_isFunField hF]
    have h2 := finrank_riemannRochSpace_of_deg_gt hF hg (D := (((2 * C.g + 1 : ℕ) : ℤ) • Finsupp.single P 1 : C.Dv))
      (by rw [hdd]; omega)
    rw [hdd] at h2
    have h3 := (PadicSections.V.CBaseT_base Ω C.F hF).2.2.2.1
    omega
  obtain ⟨i, hi⟩ := hex
  have hy : e i ∈ (rp P).1 :=
    C.mem_place_of_mem_riemannRochSpace_of_apply_eq_zero hF hΩ (hD _ hne) (hsp ▸ Submodule.subset_span ⟨i, rfl⟩)
  exact hi (H.2.2.2.2.2 P (e i) (he i) hy).1

theorem hasRationalBases_infinity (H : IsReductionSetting k p C s u rd rp) : HasRationalBasesOfPoleSpaces k C C.inf := by
  intro N
  apply exists_rational_basis_riemannRochSpace H
  apply le_antisymm
  · have h := H.2.2.1.2.2.2.2.2.2.2.2.2.2 N
    change B.LSp ((N : ℤ) • Finsupp.single C.inf 1) = _ at h
    conv_lhs => rw [h]
    apply Submodule.span_mono
    intro f hf
    exact ⟨hf.1, Subfield.subset_closure (Or.inl hf.2)⟩
  · rw [Submodule.span_le]
    intro f hf
    exact hf.1

theorem hasRationalBases_of_rational_point (H : IsReductionSetting k p C s u rd rp) {Q : C.CurvePlace₂} (hQ : C.IsRationalPointOver (k0 K k Ω) Q) :
    HasRationalBasesOfPoleSpaces k C Q := by
  intro N
  apply exists_rational_basis_riemannRochSpace H
  apply riemannRochSpaceSpannedOver_of_coefficients laurentExpansion_Cf_holds p K k Ω H.1 H.2.1 C H.2.2.1 (k0 K k Ω)
  intro V hV
  have : V = Q := by
    by_contra hne
    apply Finsupp.mem_support_iff.1 hV
    simp [Finsupp.single_apply, Ne.symm hne]
  rw [this]; exact hQ

end

end PadicSections.G.ThetaVarieties
