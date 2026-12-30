import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace QuadraticGalois

theorem exists_involution_of_quadratic {K F : Type} [Field K] [Field F] [Algebra K F] [FiniteDimensional K F]
    (h2 : Module.finrank K F = 2) [Algebra.IsSeparable K F] :
    ∃ ω : F ≃ₐ[K] F, ω ≠ 1 ∧ ω * ω = 1 ∧ (∀ τ : F ≃ₐ[K] F, τ = 1 ∨ τ = ω) ∧
      ∀ x : F, ω x = x → x ∈ Set.range (algebraMap K F) := by
  have : Algebra.IsQuadraticExtension K F := ⟨h2⟩
  have : IsGalois K F := inferInstance
  have hc : Fintype.card (F ≃ₐ[K] F) = 2 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, h2]
  obtain ⟨ω, hω⟩ : ∃ ω : F ≃ₐ[K] F, ω ≠ 1 := by
    by_contra h
    push Not at h
    have : Fintype.card (F ≃ₐ[K] F) ≤ 1 :=
      Fintype.card_le_one_iff.2 (fun a b => by rw [h a, h b])
    omega
  have hall : ∀ τ : F ≃ₐ[K] F, τ = 1 ∨ τ = ω := by
    intro τ
    by_contra h
    push Not at h
    have h3 : ({1, ω, τ} : Finset (F ≃ₐ[K] F)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [Ne.symm hω, Ne.symm h.1]),
        Finset.card_pair (Ne.symm h.2)]
    have := Finset.card_le_univ ({1, ω, τ} : Finset (F ≃ₐ[K] F))
    omega
  refine ⟨ω, hω, ?_, hall, fun x hx => ?_⟩
  · rcases hall (ω * ω) with h | h
    · exact h
    · exfalso
      apply hω
      have : ω * ω = ω * 1 := by rw [h, mul_one]
      exact mul_left_cancel this
  · have : x ∈ (⊥ : IntermediateField K F) := by
      rw [IsGalois.mem_bot_iff_fixed]
      intro f
      rcases hall f with h | h
      · rw [h]; rfl
      · rw [h, hx]
    exact IntermediateField.mem_bot.1 this

end QuadraticGalois

end PadicSections.G.Mv
