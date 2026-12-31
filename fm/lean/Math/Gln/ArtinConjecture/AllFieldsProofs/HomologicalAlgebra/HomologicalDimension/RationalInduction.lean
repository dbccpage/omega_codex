import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.HomologicalDimension.Statement

set_option autoImplicit false

namespace ArtinAllFieldsLemmas.RationalDimensionInduction

open ArtinAllFieldsProofs.Dim

theorem hDim_mono {Γ : Type} [Group Γ] {b b' : ℕ} (h : b ≤ b') (hb : HomologicalDimensionLEOnAcyclic Γ b) : HomologicalDimensionLEOnAcyclic Γ b' :=
  fun A _ ρ hA i hi => hb A ρ hA i (by omega)

theorem hasStabResolution_mono {Γ : Type} [Group Γ] {D : ℕ} {P Q : Subgroup Γ → Prop}
    (hPQ : ∀ H, P H → Q H) (h : HasStabResolution Γ D P) : HasStabResolution Γ D Q := by
  obtain ⟨X, ρ, hP, rest⟩ := h
  exact ⟨X, ρ, fun i x => hPQ _ (hP i x), rest⟩

theorem hDim_away (hL : Lattice) (hA : ActionFin) (hI : OfInjective) (hO : AwayOne)
    (N b0 : ℕ) (h0 : HomologicalDimensionLEOnAcyclic (GL (Fin N) ℤ) b0) :
    ∀ r n : ℕ, n ≠ 0 → n.primeFactors.card ≤ r →
      HomologicalDimensionLEOnAcyclic (GL (Fin N) (Localization.Away (n : ℤ))) (b0 + r * N) := by
  intro r
  induction r with
  | zero =>
    intro n hn hc
    have he : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain rfl : n = 1 := (Nat.primeFactors_eq_empty.mp he).resolve_left hn
    obtain ⟨f, hf⟩ := hO N
    simpa using hI _ _ b0 h0 f hf
  | succ r ih =>
    intro n hn hc
    by_cases h1 : n = 1
    · subst h1
      obtain ⟨f, hf⟩ := hO N
      exact hDim_mono (Nat.le_add_right _ _) (hI _ _ b0 h0 f hf)
    obtain ⟨ℓ, hℓ, hdvd⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨k, n', hndvd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn ℓ hℓ.ne_one
    have hn' : n' ≠ 0 := right_ne_zero_of_mul hn
    have hk : 1 ≤ k := by
      by_contra hk0
      obtain rfl : k = 0 := by omega
      simp at hdvd
      exact hndvd hdvd
    have hsub : n'.primeFactors ⊆ (ℓ ^ k * n').primeFactors.erase ℓ := by
      intro p hp
      refine Finset.mem_erase.mpr ⟨?_, Nat.primeFactors_mono (dvd_mul_left _ _) hn hp⟩
      rintro rfl
      exact hndvd (Nat.dvd_of_mem_primeFactors hp)
    have hmem : ℓ ∈ (ℓ ^ k * n').primeFactors := Nat.mem_primeFactors.mpr ⟨hℓ, hdvd, hn⟩
    have hcard : n'.primeFactors.card ≤ r := by
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hmem] at h2
      omega
    have hres := hL N n' ℓ k hn' hℓ hndvd hk
    have hstep := hA _ N (b0 + r * N) (hasStabResolution_mono
      (fun H ⟨f, hf⟩ => hI _ _ _ (ih n' hn' hcard) f hf) hres)
    have key : ∀ m : ℕ, m = n' * ℓ ^ k →
        HomologicalDimensionLEOnAcyclic (GL (Fin N) (Localization.Away (m : ℤ))) (b0 + r * N + N) := by
      rintro _ rfl
      exact hstep
    rw [Nat.succ_mul, ← add_assoc]
    exact key _ (mul_comm _ _)

end ArtinAllFieldsLemmas.RationalDimensionInduction

theorem ArtinAllFieldsProofs.Dim.ratStep_holds : ArtinAllFieldsProofs.Dim.RatStep := by
  unfold ArtinAllFieldsProofs.Dim.RatStep
  intro h0 hL hA hI hO
  unfold ArtinAllFieldsProofs.Dim.Rat
  intro N r
  obtain ⟨b0, hb⟩ := h0 N
  exact ⟨b0 + r * N, fun n hn hc => ArtinAllFieldsLemmas.RationalDimensionInduction.hDim_away hL hA hI hO N b0 hb r n hn hc⟩
