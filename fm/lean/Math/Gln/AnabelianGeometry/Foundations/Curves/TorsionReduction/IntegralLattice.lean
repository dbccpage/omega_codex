import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TorsionReduction.Units

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} {L0 : IntermediateField K Ω}
  {s : Sp Ω} {u : ValuationSubring C.F} {rd : u →+* C.F} {rp : C.CurvePlace₂ → C.CurvePlace₂}

theorem reduction_sum_algebraMap_mul (hRj : C.IsCurveReductionAlong L0 s u rd rp) {n : ℕ} (b : Fin n → u) (α : Fin n → Ω)
    (hα : ∀ i, α i ∈ s.w) :
    ∃ hy : (∑ i, algebraMap Ω C.F (α i) * (b i : C.F)) ∈ u,
      rd ⟨_, hy⟩ = ∑ i, algebraMap Ω C.F (s.ρ ⟨α i, hα i⟩) * rd (b i) := by
  have h3 := hRj.2.2.1
  choose hu hrd using fun i => h3 (α i) (hα i)
  have e : ((∑ i, (⟨_, hu i⟩ : u) * b i : u) : C.F) =
      ∑ i, algebraMap Ω C.F (α i) * (b i : C.F) := by
    push_cast; rfl
  refine ⟨e ▸ (∑ i, (⟨_, hu i⟩ : u) * b i).2, ?_⟩
  have e' : (⟨_, e ▸ (∑ i, (⟨_, hu i⟩ : u) * b i).2⟩ : u) = ∑ i, (⟨_, hu i⟩ : u) * b i :=
    Subtype.ext e.symm
  rw [e', map_sum]
  simp only [map_mul, hrd]

theorem coeff_mem_valuationRing_of_sum_mem_of_linearIndependent (hRj : C.IsCurveReductionAlong L0 s u rd rp) {n : ℕ} (b : Fin n → u)
    (hli : LinearIndependent Ω fun i => rd (b i)) (α : Fin n → Ω)
    (hy : (∑ i, algebraMap Ω C.F (α i) * (b i : C.F)) ∈ u) : ∀ i, α i ∈ s.w := by
  by_contra hne
  push_neg at hne
  obtain ⟨i1, hi1⟩ := hne
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => s.w.valuation (α i))
    ⟨i1, Finset.mem_univ _⟩
  have h1 : 1 < s.w.valuation (α i1) := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hi1
  have hjv : 1 < s.w.valuation (α j) := lt_of_lt_of_le h1 (hj i1 (Finset.mem_univ _))
  have hjw : α j ∉ s.w := by
    rw [← ValuationSubring.valuation_le_one_iff]; exact not_le.2 hjv
  have hj0 : α j ≠ 0 := by rintro h0; apply hjw; rw [h0]; exact s.w.zero_mem
  have hβ : ∀ i, α i / α j ∈ s.w := by
    intro i
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hj i (Finset.mem_univ _)) zero_le'
  have hinv : (α j)⁻¹ ∈ s.w := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀]
    exact inv_le_one_of_one_le₀ hjv.le
  have hρinv : s.ρ ⟨(α j)⁻¹, hinv⟩ = 0 := specialization_eq_zero_of_inv_notMem s hinv (by rwa [inv_inv])
  obtain ⟨hy', hrd'⟩ := reduction_sum_algebraMap_mul hRj b (fun i => α i / α j) hβ
  obtain ⟨hiu, hrdi⟩ := hRj.2.2.1 _ hinv
  rw [hρinv, map_zero] at hrdi
  have e : (⟨_, hy'⟩ : u) = ⟨_, hiu⟩ * ⟨_, hy⟩ := by
    apply Subtype.ext
    simp only [MulMemClass.coe_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_eq_mul_inv, map_mul]; ring
  rw [e, map_mul, hrdi, zero_mul] at hrd'
  have hz := (Fintype.linearIndependent_iff.1 hli) (fun i => s.ρ ⟨α i / α j, hβ i⟩)
    (by simp only [Algebra.smul_def]; exact hrd'.symm) j
  have h11 : (⟨α j / α j, hβ j⟩ : s.w) = 1 := Subtype.ext (div_self hj0)
  rw [h11, map_one] at hz
  exact one_ne_zero hz

end PadicSections.G.ThetaVarieties
