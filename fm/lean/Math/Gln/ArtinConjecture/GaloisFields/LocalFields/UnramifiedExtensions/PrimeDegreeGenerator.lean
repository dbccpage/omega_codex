import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.InducingCharacter
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.GaloisGroupGenerator

theorem gen {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ} (hd : Module.finrank K L = n)
    (hn : n.Prime) (t t' : L ≃ₐ[K] L) (ht : t ≠ 1) : ∃ k : ℕ, t ^ k = t' := by
  have hf : FiniteDimensional K L := FiniteDimensional.of_finrank_pos (by rw [hd]; exact hn.pos)
  have h1 := IntermediateField.finrank_fixedField_eq_card (⊤ : Subgroup (L ≃ₐ[K] L))
  rw [Subgroup.card_top] at h1
  have h2 : Nat.card (L ≃ₐ[K] L) ∣ n := by
    rw [← h1, ← hd, ← Module.finrank_mul_finrank K
      (IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L))) L]
    exact dvd_mul_left _ _
  have h3 : Nat.card (L ≃ₐ[K] L) = n := by
    rcases hn.eq_one_or_self_of_dvd _ h2 with h | h
    · have := (Nat.card_eq_one_iff_unique.mp h).1
      exact absurd (Subsingleton.elim t 1) ht
    · exact h
  have : Fact n.Prime := ⟨hn⟩
  have h4 : t' ∈ Submonoid.powers t :=
    mem_powers_of_prime_card h3 ht
  obtain ⟨k, hk⟩ := h4
  exact ⟨k, hk⟩

end ArtinGaloisProofs.GaloisGroupGenerator

theorem ArtinGalois.EllipticWhittakerLocal.e3GalGen_holds : ArtinGalois.EllipticWhittakerLocal.E3GalGen := by
  unfold ArtinGalois.EllipticWhittakerLocal.E3GalGen ArtinGalois.EllipticWhittakerLocal.GalGenSt
  intro x y j n hj hn t t' ht ht' hne
  let := j.f.toAlgebra
  let T : y.K ≃ₐ[x.K] y.K := AlgEquiv.ofRingEquiv (f := t) ht
  let T' : y.K ≃ₐ[x.K] y.K := AlgEquiv.ofRingEquiv (f := t') ht'
  have hd : Module.finrank x.K y.K = n := hj.1
  have hT : T ≠ 1 := fun h => hne (RingEquiv.ext fun b => DFunLike.congr_fun h b)
  obtain ⟨k, hk⟩ := ArtinGaloisProofs.GaloisGroupGenerator.gen hd hn T T' hT
  refine ⟨k, fun b => ?_⟩
  have h := DFunLike.congr_fun hk b
  rw [AlgEquiv.coe_pow] at h
  exact h.symm
