import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaAndFrobenius.Places.GaloisAction

namespace AbsoluteGrothendieck.FrobeniusInertiaGalois
open NumberField

variable {A : Type} [Field A]

theorem exists_residue_ringEquiv_frobenius_pow [IsAlgClosed A] (P : Ideal (𝓞 A)) [hP : P.IsPrime] {p : ℕ} (h0 : p.Prime)
    (hp : (p : 𝓞 A) ∈ P) (i : ℕ) : ∃ φ : (𝓞 A ⧸ P) ≃+* (𝓞 A ⧸ P), ∀ x, φ x = x ^ p ^ i := by
  have : Fact p.Prime := ⟨h0⟩
  have : CharP (𝓞 A ⧸ P) p := (CharP.charP_iff_prime_eq_zero h0).2 (by
    rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]; exact hp)
  refine ⟨RingEquiv.ofBijective (iterateFrobenius (𝓞 A ⧸ P) p i) ⟨iterateFrobenius_inj _ p i, ?_⟩,
    fun x => rfl⟩
  intro y
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hq : 0 < p ^ i := pow_pos h0.pos i
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (b : A) hq
  have hi : IsIntegral ℤ z := IsIntegral.of_pow hq (hz ▸ RingOfIntegers.isIntegral_coe b)
  obtain ⟨w, hw⟩ : ∃ w : 𝓞 A, (w : A) = z := ⟨⟨z, hi⟩, rfl⟩
  refine ⟨Ideal.Quotient.mk P w, ?_⟩
  rw [iterateFrobenius_def, ← map_pow]
  congr 1
  ext
  rw [← hz, ← hw]
  simp

theorem exists_residue_ringEquiv_of_stabilizes {K : Type} [Field K] [Algebra K A] (P : Ideal (𝓞 A)) (σ : A ≃ₐ[K] A)
    (h : ∀ b, σ • b ∈ P ↔ b ∈ P) : ∃ ρ : (𝓞 A ⧸ P) ≃+* (𝓞 A ⧸ P),
      ∀ b, ρ (Ideal.Quotient.mk P b) = Ideal.Quotient.mk P (σ • b) := by
  refine ⟨Ideal.quotientEquiv P P (MulSemiringAction.toRingEquiv (A ≃ₐ[K] A) (𝓞 A) σ) ?_, fun b => rfl⟩
  ext b
  rw [Ideal.map_comap_of_equiv, Ideal.mem_comap, ← h (_ : 𝓞 A), ← h ((MulSemiringAction.toRingEquiv _ _ σ).symm b)]
  have : σ • (MulSemiringAction.toRingEquiv (A ≃ₐ[K] A) (𝓞 A) σ).symm b = b :=
    (MulSemiringAction.toRingEquiv (A ≃ₐ[K] A) (𝓞 A) σ).apply_symm_apply b
  rw [this, h]

end AbsoluteGrothendieck.FrobeniusInertiaGalois
