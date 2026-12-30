import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LevelImages.RelationSpacesByTuples

noncomputable section

open Classical

namespace PadicSections.G.IdealFiniteness

variable {F Ω M : Type} [Field F] [Field Ω] [Algebra F Ω] {N : ℕ}

theorem scale {D : ℕ} {G : MvPolynomial (Fin N) F} (hG : G.IsHomogeneous D) (a : Ω) (v : Fin N → Ω) :
    MvPolynomial.aeval (fun j => a * v j) G = a ^ D * MvPolynomial.aeval v G := by
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ j ∈ d.support, d j = D := by
    have := hG (MvPolynomial.mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
  have : (d.prod fun j e => (a * v j) ^ e) = a ^ D * d.prod fun j e => v j ^ e := by
    simp only [mul_pow]
    rw [Finsupp.prod_mul]
    congr 1
    simp only [Finsupp.prod]
    rw [Finset.prod_pow_eq_pow_sum, hdeg]
  rw [this]
  ring

theorem fin_ideals (D : ℕ) (C : Finset M) (Θ : Finset Ω) :
    ∃ 𝒥 : Set (Set (MvPolynomial (Fin N) F)), 𝒥.Finite ∧ ∀ ψ : M → Fin N → Ω,
      (∀ G : MvPolynomial (Fin N) F, G.IsHomogeneous D →
        (∀ c ∈ C, MvPolynomial.aeval (ψ c) G = 0) → ∀ x, MvPolynomial.aeval (ψ x) G = 0) →
      (∀ c ∈ C, ∃ j₀, ψ c j₀ ≠ 0 ∧ ∀ j, ψ c j / ψ c j₀ ∈ Θ) →
      PadicSections.G.RelationSpacesByTuples.IdD F D ψ ∈ 𝒥 := by
  let Φ : (C → Fin N → Θ) → Set (MvPolynomial (Fin N) F) := fun v =>
    {G | G.IsHomogeneous D ∧ ∀ c : C, MvPolynomial.aeval (fun j => (v c j : Ω)) G = 0}
  refine ⟨Set.range Φ, Set.finite_range Φ, fun ψ hdet hval => ?_⟩
  choose j₀ hj₀ hΘ using hval
  refine ⟨fun c j => ⟨ψ c j / ψ c (j₀ c c.2), hΘ c c.2 j⟩, ?_⟩
  ext G
  simp only [Φ, PadicSections.G.RelationSpacesByTuples.IdD, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hG, h0⟩
    refine ⟨hG, hdet G hG fun c hc => ?_⟩
    have e := scale hG (ψ c (j₀ c hc))⁻¹ (ψ c)
    have h1 := h0 ⟨c, hc⟩
    simp only [div_eq_inv_mul] at h1
    rw [e] at h1
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (inv_ne_zero (hj₀ c hc)))
  · rintro ⟨hG, h0⟩
    refine ⟨hG, fun c => ?_⟩
    have e := scale hG (ψ c (j₀ c c.2))⁻¹ (ψ c)
    simp only [div_eq_inv_mul]
    rw [e, h0, mul_zero]

end PadicSections.G.IdealFiniteness
