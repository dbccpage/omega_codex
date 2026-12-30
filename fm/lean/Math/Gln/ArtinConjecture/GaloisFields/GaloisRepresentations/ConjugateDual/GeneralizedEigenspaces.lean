import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateDual.ComplexConjugateData
set_option autoImplicit false
open Module Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_b41

section
variable {M M' : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
  [AddCommGroup M'] [Module ℂ M'] [FiniteDimensional ℂ M']

theorem count_roots_charpoly_eq_finrank_maxGenEigenspace (T : Module.End ℂ M) (μ : ℂ) :
    T.charpoly.roots.count μ = finrank ℂ (T.maxGenEigenspace μ) := by
  rw [Polynomial.count_roots, LinearMap.finrank_maxGenEigenspace_eq]

theorem roots_map_of_gen (T : Module.End ℂ M) (T' : Module.End ℂ M') (σ : ℂ ≃ ℂ)
    (h : ∀ μ, finrank ℂ (T'.maxGenEigenspace (σ μ)) = finrank ℂ (T.maxGenEigenspace μ)) :
    T'.charpoly.roots = T.charpoly.roots.map σ := by
  ext ν
  obtain ⟨μ, rfl⟩ := σ.surjective ν
  rw [Multiset.count_map_eq_count' _ _ σ.injective, count_roots_charpoly_eq_finrank_maxGenEigenspace, count_roots_charpoly_eq_finrank_maxGenEigenspace, h]

theorem gen_smul (T : Module.End ℂ M) {c : ℂ} (hc : c ≠ 0) (μ : ℂ) :
    (c • T).maxGenEigenspace (c * μ) = T.maxGenEigenspace μ := by
  ext v
  simp only [Module.End.mem_maxGenEigenspace]
  have e : ∀ k : ℕ, (c • T - (c * μ) • (1 : Module.End ℂ M)) ^ k = c ^ k • (T - μ • 1) ^ k := fun k => by
    rw [show c • T - (c * μ) • (1 : Module.End ℂ M) = c • (T - μ • 1) by rw [smul_sub, smul_smul]]
    exact _root_.smul_pow c (T - μ • 1) k
  simp only [e, LinearMap.smul_apply, smul_eq_zero, pow_eq_zero_iff', hc, false_and, false_or, ne_eq]

theorem roots_smul (T : Module.End ℂ M) {c : ℂ} (hc : c ≠ 0) :
    (c • T).charpoly.roots = T.charpoly.roots.map (c * ·) := by
  have := roots_map_of_gen T (c • T) ⟨(c * ·), (c⁻¹ * ·), fun z => by field_simp, fun z => by field_simp⟩
    fun μ => by
      show finrank ℂ ((c • T).maxGenEigenspace (c * μ)) = _
      rw [gen_smul T hc]
  simpa using this

theorem gen_inv (A B : Module.End ℂ M) (hAB : A * B = 1) (hBA : B * A = 1) {μ : ℂ} (hμ : μ ≠ 0) :
    B.maxGenEigenspace μ⁻¹ = A.maxGenEigenspace μ := by
  have key : B - μ⁻¹ • 1 = (-μ⁻¹) • (B * (A - μ • 1)) := by
    rw [mul_sub, hBA, mul_smul_comm, mul_one, smul_sub, smul_smul]
    rw [show -μ⁻¹ * μ = -1 by field_simp]
    simp [sub_eq_add_neg, add_comm]
  have comm : Commute B (A - μ • 1) := by
    show B * (A - μ • 1) = (A - μ • 1) * B
    rw [mul_sub, sub_mul, hBA, hAB, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  ext v
  simp only [Module.End.mem_maxGenEigenspace]
  have hB : Function.Injective B := fun a b h => by
    have := congrArg A h
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, hAB] at this
    simpa using this
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [key, _root_.smul_pow, comm.mul_pow, LinearMap.smul_apply, Module.End.mul_apply] at hk
    have h1 : (B ^ k) (((A - μ • 1) ^ k) v) = 0 := by
      rcases smul_eq_zero.1 hk with h | h
      · exact absurd h (pow_ne_zero _ (neg_ne_zero.2 (inv_ne_zero hμ)))
      · exact h
    exact (hB.iterate k) (by simpa [Module.End.coe_pow] using h1)
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [key, _root_.smul_pow, comm.mul_pow, LinearMap.smul_apply, Module.End.mul_apply, hk, map_zero, smul_zero]

theorem gen_zero_inv (A B : Module.End ℂ M) (hBA : B * A = 1) : A.maxGenEigenspace 0 = ⊥ := by
  ext v
  simp only [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero, Submodule.mem_bot]
  constructor
  · rintro ⟨k, hk⟩
    have hA : Function.Injective A := fun a b h => by
      have := congrArg B h
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, hBA] at this
      simpa using this
    exact (hA.iterate k) (by simpa [Module.End.coe_pow] using hk)
  · rintro rfl; exact ⟨0, by simp⟩

theorem roots_inv (A B : Module.End ℂ M) (hAB : A * B = 1) (hBA : B * A = 1) :
    B.charpoly.roots = A.charpoly.roots.map (·⁻¹) := by
  have := roots_map_of_gen A B ⟨(·⁻¹), (·⁻¹), inv_inv, inv_inv⟩ fun μ => by
    show finrank ℂ (B.maxGenEigenspace μ⁻¹) = _
    by_cases hμ : μ = 0
    · subst hμ
      rw [inv_zero, gen_zero_inv B A hAB, gen_zero_inv A B hBA]
    · rw [gen_inv A B hAB hBA hμ]
  simpa using this

end
end ArtinGaloisProofs.a12_b41
