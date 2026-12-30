import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.QuadraticAndSpecializationDefs

noncomputable section

namespace PadicSections.G.ThetaVarieties

variable {K Ω F : Type} [Field K] [Field Ω] [Field F] [Algebra K Ω] [Algebra Ω F] [Algebra K F]
  [IsScalarTower K Ω F]

def IsCoefficientwiseReduction (F₀ : Subfield F) (s : Sp Ω) (M : Subring F) (red : M →+* F) : Prop :=
  ∀ (n : ℕ) (b : Fin n → F) (c : Fin n → Ω) (_ : ∀ i, b i ∈ F₀) (hc : ∀ i, c i ∈ s.w),
    ∃ h : (∑ i, algebraMap Ω F (c i) * b i) ∈ M,
      red ⟨_, h⟩ = ∑ i, algebraMap Ω F (s.ρ ⟨c i, hc i⟩) * b i

theorem exists_sum_eq_algebraMap_mul_reduction_ne_zero {F₀ : Subfield F} {s : Sp Ω} {M : Subring F} {red : M →+* F}
    (hH : IsCoefficientwiseReduction F₀ s M red) {n : ℕ} (b : Fin n → F) (c : Fin n → Ω)
    (hb : ∀ i, b i ∈ F₀) (hbi : LinearIndependent Ω b) (hne : ∃ i, c i ≠ 0) :
    ∃ (a : Ω) (m : M), red m ≠ 0 ∧ (∑ i, algebraMap Ω F (c i) * b i) = algebraMap Ω F a * m := by
  classical
  obtain ⟨i0, hi0⟩ := hne
  have hnon : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i0, Finset.mem_univ _⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => s.w.valuation (c i)) hnon
  have hj0 : c j ≠ 0 := by
    intro h0
    have := hj i0 (Finset.mem_univ _)
    rw [h0, Valuation.map_zero] at this
    exact hi0 ((Valuation.zero_iff _).1 (le_antisymm this zero_le'))
  let c' : Fin n → Ω := fun i => c i / c j
  have hc' : ∀ i, c' i ∈ s.w := by
    intro i
    rw [← ValuationSubring.valuation_le_one_iff]
    simp only [c', map_div₀]
    have hv : s.w.valuation (c j) ≠ 0 := by simpa using hj0
    exact div_le_one_of_le₀ (hj i (Finset.mem_univ _)) zero_le'
  obtain ⟨hm, hred⟩ := hH n b c' hb hc'
  refine ⟨c j, ⟨_, hm⟩, ?_, ?_⟩
  · rw [hred]
    intro h0
    have := (Fintype.linearIndependent_iff.1 hbi)
      (fun i => s.ρ ⟨c' i, hc' i⟩) (by simpa [Algebra.smul_def] using h0) j
    have h1 : (⟨c' j, hc' j⟩ : s.w) = 1 := Subtype.ext (by simp [c', div_self hj0])
    rw [h1, map_one] at this
    exact one_ne_zero this
  · simp only [c']
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ hj0]

end PadicSections.G.ThetaVarieties
