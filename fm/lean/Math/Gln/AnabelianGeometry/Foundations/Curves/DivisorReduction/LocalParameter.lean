import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.Vanishing

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

theorem exists_spanning_placeValue_ne_of_ne (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) {g : ℕ}
    (hg : B.IsGenus Ω C.F g) {D : C.Dv} (hD : 0 ≤ D) (hdeg : 2 * (g : ℤ) < B.HDiv.deg D)
    {n : ℕ} (e : Fin n → C.F) (hsp : Submodule.span Ω (Set.range e) = B.LSp D)
    {V V' : C.CurvePlace₂} (hV : D V = 0) (hV' : D V' = 0) (hne : V ≠ V') :
    ∃ i, C.vl V (e i) ≠ C.vl V' (e i) := by
  haveI := hΩ
  have hdeg1 : 2 * (g : ℤ) - 1 < B.HDiv.deg (D - Finsupp.single V 1) := by
    rw [PadicSections.G.RiemannRochInterpolation.deg_sub, divisor_deg_single_of_isFunField hF]; omega
  obtain ⟨f, hf, hfn⟩ := exists_mem_riemannRochSpace_notMem_sub_single hF hg V' hdeg1
  have hfD : f ∈ B.LSp D := riemannRochSpace_mono_of_isFunField hF (by simp) hf
  have hv0 := (C.value_eq_zero_of_mem_riemannRochSpace_sub_single hF hΩ hV hf).2
  have hD1V' : (D - Finsupp.single V 1 : C.Dv) V' = 0 := by
    rw [Finsupp.sub_apply, Finsupp.single_apply, if_neg hne, hV', sub_zero]
  have hfV' : f ∈ V'.1 := C.mem_place_of_mem_riemannRochSpace_of_apply_eq_zero hF hΩ hD1V' hf
  have hv1 : C.vl V' f ≠ 0 := fun h => hfn (C.mem_riemannRochSpace_sub_single_of_value_eq_zero hF hΩ hD1V' hf hfV' h)
  by_contra hall
  push_neg at hall
  rw [← hsp] at hfD
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hfD
  have hreg : ∀ W : C.CurvePlace₂, D W = 0 → ∀ i, e i ∈ W.1 := fun W hW i =>
    C.mem_place_of_mem_riemannRochSpace_of_apply_eq_zero hF hΩ hW (hsp ▸ Submodule.subset_span ⟨i, rfl⟩)
  have hs : ∑ i, c i • e i = ∑ i, algebraMap Ω C.F (c i) * e i := by simp [Algebra.smul_def]
  rw [hs] at hv0 hv1
  rw [(C.placeValue_sum_algebraMap_mul hF hΩ V c e (hreg V hV)).2] at hv0
  rw [(C.placeValue_sum_algebraMap_mul hF hΩ V' c e (hreg V' hV')).2] at hv1
  apply hv1
  rw [← hv0]
  exact Finset.sum_congr rfl fun i _ => by rw [hall i]

theorem exists_sub_placeValue_simple_zero (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) {g : ℕ}
    (hg : B.IsGenus Ω C.F g) {D : C.Dv} (hD : 0 ≤ D) (hdeg : 2 * (g : ℤ) < B.HDiv.deg D)
    {n : ℕ} (e : Fin n → C.F) (hsp : Submodule.span Ω (Set.range e) = B.LSp D)
    {V : C.CurvePlace₂} (hV : D V = 0) :
    ∃ i, (e i - algebraMap Ω C.F (C.vl V (e i))) ∈ B.LSp (D - Finsupp.single V 1) ∧
      (e i - algebraMap Ω C.F (C.vl V (e i))) ∉
        B.LSp (D - Finsupp.single V 1 - Finsupp.single V 1) := by
  haveI := hΩ
  have hdeg1 : 2 * (g : ℤ) - 1 < B.HDiv.deg (D - Finsupp.single V 1) := by
    rw [PadicSections.G.RiemannRochInterpolation.deg_sub, divisor_deg_single_of_isFunField hF]; omega
  obtain ⟨f, hf, hfn⟩ := exists_mem_riemannRochSpace_notMem_sub_single hF hg V hdeg1
  have hfD : f ∈ B.LSp D := riemannRochSpace_mono_of_isFunField hF (by simp) hf
  have hv0 := (C.value_eq_zero_of_mem_riemannRochSpace_sub_single hF hΩ hV hf).2
  have heD : ∀ i, e i ∈ B.LSp D := fun i => hsp ▸ Submodule.subset_span ⟨i, rfl⟩
  have hreg : ∀ i, e i ∈ V.1 := fun i => C.mem_place_of_mem_riemannRochSpace_of_apply_eq_zero hF hΩ hV (heD i)
  have hgm : ∀ i, (e i - algebraMap Ω C.F (C.vl V (e i))) ∈ B.LSp (D - Finsupp.single V 1) := by
    intro i
    refine C.mem_riemannRochSpace_sub_single_of_value_eq_zero hF hΩ hV (sub_mem (heD i) (C.algebraMap_mem_riemannRochSpace_of_nonneg hF hD _))
      (sub_mem (hreg i) (V.2.1 _)) ?_
    apply C.placeValue_eq_of_valuation_sub_lt_one_of_isAlgClosed hF hΩ V
    rw [map_zero, sub_zero]
    exact C.valuation_sub_placeValue_lt_one_of_mem hF hΩ V (hreg i)
  by_contra hall
  push_neg at hall
  apply hfn
  rw [← hsp] at hfD
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hfD
  have hs : f = ∑ i, algebraMap Ω C.F (c i) * e i := by rw [← hc]; simp [Algebra.smul_def]
  have hvl := (C.placeValue_sum_algebraMap_mul hF hΩ V c e hreg).2
  rw [← hs, hv0] at hvl
  have hf2 : f = ∑ i, c i • (e i - algebraMap Ω C.F (C.vl V (e i))) := by
    have h3 : ∑ i, c i • (e i - algebraMap Ω C.F (C.vl V (e i))) =
        ∑ i, algebraMap Ω C.F (c i) * e i - algebraMap Ω C.F (∑ i, c i * C.vl V (e i)) := by
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_mul]; ring
    rw [h3, ← hvl, map_zero, sub_zero, hs]
  rw [hf2]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hall i (hgm i))

end Cv

end PadicSections.G.ThetaVarieties
