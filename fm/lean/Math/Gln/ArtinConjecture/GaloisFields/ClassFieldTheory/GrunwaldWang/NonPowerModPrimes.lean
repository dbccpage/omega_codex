import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.GrunwaldWang.ChebotarevNonresidue
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField CharactersWithLocalConditions IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.GrunwaldWangTheorem

theorem localGlobalPower {F : Type} [Field F] [NumberField F] {p : ℕ} (hp : p.Prime) (f : 𝓞 F) (hf0 : f ≠ 0)
    (hf : ∀ y : F, y ^ p ≠ (f : F)) (B : Finset ℕ) (hB : ∀ l ∈ B, l.Prime) :
    ∃ v : HeightOneSpectrum (𝓞 F), (∀ l ∈ B, (l : 𝓞 F) ∉ v.asIdeal) ∧ f ∉ v.asIdeal ∧
      ∀ r : 𝓞 F, r ^ p - f ∉ v.asIdeal := by
  let ι : F →ₐ[ℚ] Qb := IsAlgClosed.lift
  let k : Fld := ι.fieldRange
  let e : F ≃ₐ[ℚ] k := AlgEquiv.ofInjectiveField ι
  have : FiniteDimensional ℚ k := LinearEquiv.finiteDimensional e.toLinearEquiv
  have : NumberField k := nf k
  let eO : 𝓞 F ≃+* 𝓞 k := RingOfIntegers.mapRingEquiv e.toRingEquiv
  have heO : ∀ x : 𝓞 F, ((eO x : 𝓞 k) : k) = e (x : F) := fun x => rfl
  obtain ⟨P, hPm, hPB, haP, hr⟩ := exists_prime_not_pth_power_mod hp k (eO f) (by simpa using hf0) (fun y hy => hf (e.symm y) (by
      rw [← map_pow, hy, heO, AlgEquiv.symm_apply_apply])) B hB
  have : P.IsMaximal := hPm
  let I : Ideal (𝓞 F) := (P.under (𝓞 k)).comap (eO : 𝓞 F →+* 𝓞 k)
  have memI : ∀ x, x ∈ I ↔ algebraMap (𝓞 k) Zb (eO x) ∈ P := fun x => Iff.rfl
  have hI : I.IsPrime := Ideal.comap_isPrime _ _
  have hI0 : I ≠ ⊥ := fun h => under_ne_bot k P (by
    rw [eq_bot_iff] at h ⊢
    intro x hx
    have h1 : eO.symm x ∈ I := by rw [memI, RingEquiv.apply_symm_apply]; exact hx
    have h2 := h h1
    rw [Ideal.mem_bot] at h2 ⊢
    simpa using h2)
  refine ⟨⟨I, hI, hI0⟩, fun l hl h => hPB l hl ?_, fun h => haP ((memI f).1 h), fun r h => hr (eO r) ?_⟩
  · have := (memI _).1 h
    simpa using this
  · have := (memI _).1 h
    simpa using this

end ArtinGaloisProofs.GrunwaldWangTheorem
