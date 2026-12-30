import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.FiniteSumRepresentation

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem exists_sum_smul_mul_eq_one_of_coeff_eq_one {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L0 : IntermediateField K Ω) (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F)
    (rp : C.CurvePlace₂ → C.CurvePlace₂) (hR : C.IsCurveReductionAlong L0 s u rd rp) {ι : Type} [Fintype ι] (o : ι → Ω)
    (d : ι → C.F) (ho : ∀ i, o i ∈ s.w) (hd : ∀ i, d i ∈ C.FunctionSubfieldOver L0)
    (hli : LinearIndependent Ω d) (i₀ : ι) (hi : o i₀ = 1) :
    ∃ v ∈ u, (∑ i, o i • d i) * v = 1 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hR
  have hm : ∀ i, algebraMap Ω C.F (o i) ∈ u := fun i => (h3 (o i) (ho i)).1
  have hdm : ∀ i, d i ∈ u := fun i => (h4 (d i) (hd i)).1
  let Y : u := ∑ i, (⟨algebraMap Ω C.F (o i), hm i⟩ : u) * ⟨d i, hdm i⟩
  have hY : (Y : C.F) = ∑ i, o i • d i := by
    simp only [Y, Algebra.smul_def]
    push_cast
    rfl
  have hrdY : rd Y = ∑ i, s.ρ ⟨o i, ho i⟩ • d i := by
    simp only [Y, map_sum, map_mul, Algebra.smul_def]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [(h3 (o i) (ho i)).2, (h4 (d i) (hd i)).2]
  have hne : rd Y ≠ 0 := by
    intro h0
    rw [hrdY] at h0
    have := (Fintype.linearIndependent_iff.1 hli) _ h0 i₀
    have h1' : (⟨o i₀, ho i₀⟩ : s.w) = 1 := Subtype.ext hi
    rw [h1', map_one] at this
    exact one_ne_zero this
  have := h2
  have hu : IsUnit Y := isUnit_of_map_unit rd Y (isUnit_iff_ne_zero.2 hne)
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  refine ⟨w, w.2, ?_⟩
  rw [← hY]
  have := congrArg (fun z : u => (z : C.F)) hw
  simpa using this

theorem coeff_mem_of_sum_smul_mem {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L0 : IntermediateField K Ω) (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F)
    (rp : C.CurvePlace₂ → C.CurvePlace₂) (hR : C.IsCurveReductionAlong L0 s u rd rp) {ι : Type} [Fintype ι] (a : ι → Ω)
    (d : ι → C.F) (hd : ∀ i, d i ∈ C.FunctionSubfieldOver L0) (hli : LinearIndependent Ω d)
    (hy : (∑ i, a i • d i) ∈ u) : ∀ i, a i ∈ s.w := by
  by_cases hall : ∀ i, a i = 0
  · intro i; rw [hall i]; exact s.w.zero_mem
  push Not at hall
  obtain ⟨j, hj⟩ := hall
  have : Nonempty ι := ⟨j⟩
  obtain ⟨i₀, hmax⟩ := Finite.exists_max (fun i => s.w.valuation (a i))
  set c := a i₀ with hc
  have hc0 : c ≠ 0 := by
    intro h0
    have := hmax j
    simp only [h0, map_zero] at this
    exact hj ((Valuation.zero_iff _).1 (le_antisymm this zero_le))
  have ho : ∀ i, a i / c ∈ s.w := by
    intro i
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
    have hvc : s.w.valuation c ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
    rw [div_le_one₀ (zero_lt_iff.2 hvc)]
    exact hmax i
  obtain ⟨v, hv, hyv⟩ := exists_sum_smul_mul_eq_one_of_coeff_eq_one C L0 s u rd rp hR (fun i => a i / c) d ho hd hli i₀
    (div_self hc0)
  have hsc : (∑ i, a i • d i) = algebraMap Ω C.F c * ∑ i, (a i / c) • d i := by
    rw [← Algebra.smul_def, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [smul_smul, mul_div_cancel₀ _ hc0]
  have hcu : algebraMap Ω C.F c ∈ u := by
    have : algebraMap Ω C.F c = (∑ i, a i • d i) * v := by
      rw [hsc, mul_assoc, hyv, mul_one]
    rw [this]; exact u.mul_mem _ _ hy hv
  have hcw : c ∈ s.w := by
    obtain ⟨h1, -⟩ := hR
    rw [← h1]; exact hcu
  intro i
  have : a i = (a i / c) * c := (div_mul_cancel₀ _ hc0).symm
  rw [this]; exact s.w.mul_mem _ _ (ho i) hcw

end PadicSections.G.Mv
