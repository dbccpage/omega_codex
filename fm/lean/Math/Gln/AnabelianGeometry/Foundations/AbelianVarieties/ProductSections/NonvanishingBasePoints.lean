import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ProductSections.TwoVariableNet

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem intLinearCombination_cons_cons₂ (T : ThetaVarietyData K Ω) {r : ℕ} (v : Fin (r + 2) → ℤ) (X1 X2 : T.M) (B : Fin r → T.M) :
    T.intLinearCombination v (Fin.cons X1 (Fin.cons X2 B)) = T.intLinearCombination (fun j => v j.succ.succ) B + v 1 • X2 + v 0 • X1 := by
  simp only [ThetaVarietyData.intLinearCombination, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [show ((0 : Fin (r + 1)).succ : Fin (r + 2)) = 1 from rfl]
  abel

theorem exists_galoisFixed_theta_intLinearCombination_ne_zero {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    {h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) {r : ℕ} (B : Fin r → T.M) (ν : (Fin (r + 2) → ℤ) →₀ ℤ)
    (hν : ∀ v ∈ ν.support, ¬ (p : ℤ) ∣ v 0 ∨ (v 0 = 0 ∧ ¬ (p : ℤ) ∣ v 1)) :
    ∃ Y1 Y2 : T.M, T.IsFixedOverSubfield (k0 K k Ω) Y1 ∧ T.IsFixedOverSubfield (k0 K k Ω) Y2 ∧
      ∀ v ∈ ν.support, T.ϑ (T.intLinearCombination v (Fin.cons Y1 (Fin.cons Y2 B))) ≠ 0 := by
  obtain ⟨Y2, hY2k, hY2⟩ := hT.o11 ((ν.support.filter fun v => v 0 = 0).image
      fun v => T.intLinearCombination (fun j => v j.succ.succ) B)
    ((ν.support.filter fun v => v 0 = 0).image fun v => v 1) (by
      intro n hn
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨hv, h0⟩ := Finset.mem_filter.1 hv
      rcases hν v hv with h1 | h1
      · exact absurd (by rw [h0]; exact dvd_zero _) h1
      · exact h1.2)
  obtain ⟨Y1, hY1k, hY1⟩ := hT.o11 ((ν.support.filter fun v => v 0 ≠ 0).image
      fun v => T.intLinearCombination (fun j => v j.succ.succ) B + v 1 • Y2)
    ((ν.support.filter fun v => v 0 ≠ 0).image fun v => v 0) (by
      intro n hn
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨hv, h0⟩ := Finset.mem_filter.1 hv
      rcases hν v hv with h1 | h1
      · exact h1
      · exact absurd h1.1 h0)
  refine ⟨Y1, Y2, hY1k, hY2k, fun v hv => ?_⟩
  rw [intLinearCombination_cons_cons₂]
  by_cases h0 : v 0 = 0
  · rw [h0, zero_smul, add_zero]
    exact hY2 _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hv, h0⟩)) _
      (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hv, h0⟩))
  · exact hY1 _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hv, h0⟩)) _
      (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hv, h0⟩))

end PadicSections.G.ZarhinThetaJacobians
