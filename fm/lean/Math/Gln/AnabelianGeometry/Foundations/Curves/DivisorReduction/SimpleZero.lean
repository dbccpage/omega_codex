import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.ValueSpecialization
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.LocalParameter
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.RegularOffPoint

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

section
variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {p : ℕ} {C : Cv K Ω} {s : Sp Ω} {u : ValuationSubring C.F}
  {rd : u →+* C.F} {rp : C.CurvePlace₂ → C.CurvePlace₂}

theorem exists_rational_basis_riemannRochSpace (H : IsReductionSetting k p C s u rd rp) {D : C.Dv}
    (hsp : B.LSp D = Submodule.span Ω ((B.LSp D : Set C.F) ∩ C.FunctionSubfieldOver (k0 K k Ω))) :
    ∃ (n : ℕ) (e : Fin n → C.F), (∀ i, e i ∈ C.FunctionSubfieldOver (k0 K k Ω)) ∧ LinearIndependent Ω e ∧
      Submodule.span Ω (Set.range e) = B.LSp D := by
  haveI : FiniteDimensional Ω (B.LSp D) := (H.2.2.1.2.1.1 D).1
  obtain ⟨n, e, he, hei, hs⟩ := exists_linearIndependent_mem_span_range_eq _ (B.LSp D) hsp (fun _ h => h.1)
  exact ⟨n, e, fun i => (he i).2, hei, hs⟩

theorem exists_parameter_reduction_simple_zero (H : IsReductionSetting k p C s u rd rp) {P : C.CurvePlace₂} {N : ℕ}
    (hN : 2 * (C.g : ℤ) < N) {n : ℕ} (e : Fin n → C.F) (he : ∀ i, e i ∈ C.FunctionSubfieldOver (k0 K k Ω))
    (hsp : Submodule.span Ω (Set.range e) = B.LSp ((N : ℤ) • Finsupp.single P 1))
    {x : C.CurvePlace₂} (hy : rp x ≠ P) :
    ∃ τ : u, rd τ ≠ 0 ∧ (τ : C.F) ∈ B.LSp ((N : ℤ) • Finsupp.single P 1) ∧
      (τ : C.F) ∈ x.1 ∧ C.vl x τ = 0 ∧
      rd τ ∈ B.LSp ((N : ℤ) • Finsupp.single P 1 - Finsupp.single (rp x) 1) ∧
      rd τ ∉ B.LSp ((N : ℤ) • Finsupp.single P 1 - Finsupp.single (rp x) 1 -
        Finsupp.single (rp x) 1) ∧
      ∃ c : Ω, (rd τ : C.F) - τ = algebraMap Ω C.F c := by
  have hF : B.IsFunField Ω C.F := H.2.2.1.1
  have hΩ : IsAlgClosed Ω := H.2.1.2.2.1
  have hg := H.2.2.1.2.1
  set D : C.Dv := (N : ℤ) • Finsupp.single P 1 with hDdef
  have hD0 : 0 ≤ D := by
    intro V; simp only [hDdef, Finsupp.smul_apply, Finsupp.single_apply, Finsupp.coe_zero,
      Pi.zero_apply, smul_eq_mul]; split_ifs <;> omega
  have hdeg : 2 * (C.g : ℤ) < B.HDiv.deg D := by
    rw [hDdef, show ((N : ℤ) • Finsupp.single P 1 : C.Dv) = Finsupp.single P (N : ℤ) by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one], divisor_deg_single_of_isFunField hF]; exact hN
  have hDy : D (rp x) = 0 := by
    simp only [hDdef, Finsupp.smul_apply, Finsupp.single_apply, if_neg (Ne.symm hy), smul_zero]
  obtain ⟨i, hi1, hi2⟩ := C.exists_sub_placeValue_simple_zero hF hΩ hg hD0 hdeg e hsp hDy
  have heD : e i ∈ B.LSp D := hsp ▸ Submodule.subset_span ⟨i, rfl⟩
  have hty : e i ∈ (rp x).1 := C.mem_place_of_mem_riemannRochSpace_of_apply_eq_zero hF hΩ hDy heD
  obtain ⟨htx, hw, hρ⟩ := H.2.2.2.2.2 x (e i) (he i) hty
  obtain ⟨hteu, hter⟩ := exists_mem_reduction_eq_self_of_rational H (he i)
  let τ : u := ⟨e i, hteu⟩ - ⟨_, (algebraMap_mem_iff_of_reductionSetting H _).2 hw⟩
  have hrdτ : rd τ = e i - algebraMap Ω C.F (C.vl (rp x) (e i)) := by
    simp only [τ, map_sub, hter, reduction_algebraMap_const H _ hw, hρ]
  refine ⟨τ, ?_, sub_mem heD (C.algebraMap_mem_riemannRochSpace_of_nonneg hF hD0 _), sub_mem htx (x.2.1 _), ?_, ?_, ?_, ?_⟩
  · rw [hrdτ]; intro h0; apply hi2; rw [h0]; exact zero_mem _
  · apply C.placeValue_eq_of_valuation_sub_lt_one_of_isAlgClosed hF hΩ x
    rw [map_zero, sub_zero]
    exact C.valuation_sub_placeValue_lt_one_of_mem hF hΩ x htx
  · rw [hrdτ]; exact hi1
  · rw [hrdτ]; exact hi2
  · refine ⟨C.vl x (e i) - C.vl (rp x) (e i), ?_⟩
    rw [hrdτ, map_sub]
    show _ - ((e i) - algebraMap Ω C.F (C.vl x (e i))) = _
    ring

end

end PadicSections.G.ThetaVarieties
