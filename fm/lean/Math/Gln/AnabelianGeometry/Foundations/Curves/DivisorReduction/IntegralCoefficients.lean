import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.ReductionData

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

section
variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {p : ℕ} {C : Cv K Ω} {s : Sp Ω} {u : ValuationSubring C.F}
  {rd : u →+* C.F} {rp : C.CurvePlace₂ → C.CurvePlace₂}

theorem gauss_coeff_mem_of_sum_algebraMap_mul_mem (H : IsReductionSetting k p C s u rd rp) {n : ℕ} (e : Fin n → C.F)
    (he : ∀ i, e i ∈ C.FunctionSubfieldOver (k0 K k Ω)) (hei : LinearIndependent Ω e) (c : Fin n → Ω)
    (hmem : (∑ i, algebraMap Ω C.F (c i) * e i) ∈ u) : ∀ i, c i ∈ s.w := by
  by_contra hall
  push_neg at hall
  obtain ⟨i0, hi0⟩ := hall
  have hnon : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i0, Finset.mem_univ _⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => s.w.valuation (c i)) hnon
  have hjw : c j ∉ s.w := by
    intro h
    apply hi0
    rw [← ValuationSubring.valuation_le_one_iff] at h ⊢
    exact le_trans (hj i0 (Finset.mem_univ _)) h
  have hj0 : c j ≠ 0 := fun h => hjw (h ▸ zero_mem _)
  let c' : Fin n → Ω := fun i => c i / c j
  have hc' : ∀ i, c' i ∈ s.w := by
    intro i
    rw [← ValuationSubring.valuation_le_one_iff]
    simp only [c', map_div₀]
    exact div_le_one_of_le₀ (hj i (Finset.mem_univ _)) zero_le'
  obtain ⟨hm, hrm⟩ := gauss_reduction_sum_algebraMap_mul_of_coeff_mem H e he c' hc'
  have hrm0 : rd ⟨_, hm⟩ ≠ 0 := by
    rw [hrm]
    intro h0
    have := (Fintype.linearIndependent_iff.1 hei)
      (fun i => s.ρ ⟨c' i, hc' i⟩) (by simpa [Algebra.smul_def] using h0) j
    have h1 : (⟨c' j, hc' j⟩ : s.w) = 1 := Subtype.ext (by simp [c', div_self hj0])
    rw [h1, map_one] at this
    exact one_ne_zero this
  haveI := H.2.2.2.2.1.2.1
  have hmu : IsUnit (⟨_, hm⟩ : u) := isUnit_of_map_unit rd _ (isUnit_iff_ne_zero.2 hrm0)
  obtain ⟨v, hv⟩ := hmu
  have hsum : (∑ i, algebraMap Ω C.F (c i) * e i) =
      algebraMap Ω C.F (c j) * ∑ i, algebraMap Ω C.F (c' i) * e i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ hj0]
  have hcu : algebraMap Ω C.F (c j) ∈ u := by
    have h4 : (∑ i, algebraMap Ω C.F (c' i) * e i) * (((v⁻¹ : uˣ) : u) : C.F) = 1 := by
      have h5 : ((v : u) * ((v⁻¹ : uˣ) : u) : u) = 1 := v.mul_inv
      rw [hv] at h5
      exact congr_arg Subtype.val h5
    have e2 : algebraMap Ω C.F (c j) = (∑ i, algebraMap Ω C.F (c i) * e i) * ((v⁻¹ : uˣ) : u) := by
      rw [hsum, mul_assoc, h4, mul_one]
    rw [e2]
    exact mul_mem hmem ((v⁻¹ : uˣ) : u).2
  exact hjw ((algebraMap_mem_iff_of_reductionSetting H _).1 hcu)

end

end PadicSections.G.ThetaVarieties
