import Mathlib

noncomputable section

open Classical Polynomial

namespace PadicSections.G.ThetaVarieties
namespace FiniteOrbitMembership

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem mem_of_finite_orbit (L : IntermediateField K Ω) (hL : IsAlgClosed L)
    (hfix : ∀ b : Ω, (∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → σ b = b) → b ∈ L) (a : Ω)
    (hS : {b | ∃ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) ∧ σ a = b}.Finite) : a ∈ L := by
  set S := hS.toFinset with hSdef
  have hmemS : ∀ b, b ∈ S ↔ ∃ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) ∧ σ a = b := fun b => by
    simp [S]
  have haS : a ∈ S := (hmemS a).2 ⟨1, fun c _ => rfl, rfl⟩
  set P : Polynomial Ω := ∏ b ∈ S, (X - C b) with hP
  have himg : ∀ τ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, τ c = c) → S.image τ = S := by
    intro τ hτ
    apply Finset.eq_of_subset_of_card_le
    · intro b hb
      rw [Finset.mem_image] at hb
      obtain ⟨b', hb', rfl⟩ := hb
      obtain ⟨σ, hσ, rfl⟩ := (hmemS b').1 hb'
      exact (hmemS _).2 ⟨τ * σ, fun c hc => by simp [hσ c hc, hτ c hc], rfl⟩
    · rw [Finset.card_image_of_injective _ τ.injective]
  have hmap : ∀ τ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, τ c = c) → P.map (τ : Ω →+* Ω) = P := by
    intro τ hτ
    simp only [P, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    conv_rhs => rw [← himg τ hτ]
    rw [Finset.prod_image (fun x _ y _ h => τ.injective h)]
    rfl
  have hcoef : ∀ n, P.coeff n ∈ L := fun n => hfix _ (fun τ hτ => by
    have := congrArg (fun Q => Q.coeff n) (hmap τ hτ)
    simpa [Polynomial.coeff_map] using this)
  have hlift : P ∈ Polynomial.lifts (algebraMap L Ω) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n; exact ⟨⟨_, hcoef n⟩, rfl⟩
  obtain ⟨Q, hQ⟩ := (Polynomial.mem_lifts P).1 hlift
  have hP0 : P ≠ 0 := (Polynomial.monic_prod_of_monic _ _ fun b _ => monic_X_sub_C b).ne_zero
  have hQ0 : Q ≠ 0 := by rintro rfl; apply hP0; rw [← hQ, Polynomial.map_zero]
  have hev : aeval a Q = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hQ, hP, eval_prod]
    exact Finset.prod_eq_zero haS (by simp)
  have halg : IsAlgebraic L a := ⟨Q, hQ0, hev⟩
  have hint := halg.isIntegral
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible L (minpoly.irreducible hint)
  obtain ⟨y, hy⟩ := minpoly.mem_range_of_degree_eq_one L a hdeg
  rw [← hy]; exact y.2

end FiniteOrbitMembership
end PadicSections.G.ThetaVarieties
