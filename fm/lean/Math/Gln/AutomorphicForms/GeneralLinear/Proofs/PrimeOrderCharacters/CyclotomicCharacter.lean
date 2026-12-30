import Gln.AutomorphicForms.GeneralLinear.Proofs.PrimeOrderCharacters.FrobeniusRootsOfUnity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.CyclotomicCharacterImage

theorem main : GeneralLinearForms.PrimeOrderCharacters.St_dirCyc := by
  intro k _ _ m _
  have hζ := IsCyclotomicExtension.zeta_spec m k (CyclotomicField m k)
  haveI : IsGalois k (CyclotomicField m k) := IsCyclotomicExtension.isGalois {m} k (CyclotomicField m k)
  refine ⟨CyclotomicField m k, inferInstance, inferInstance, inferInstance, inferInstance, hζ.autToPow k,
    hζ.autToPow_injective k, ?_, ?_⟩
  · have h1 := (hζ.autToPow k).range.index_mul_card
    have h2 : Nat.card (hζ.autToPow k).range = Module.finrank k (CyclotomicField m k) := by
      rw [← IsGalois.card_aut_eq_finrank]
      exact Nat.card_congr (MonoidHom.ofInjective (hζ.autToPow_injective k)).toEquiv.symm
    have h3 : Nat.card (ZMod m)ˣ = m.totient := by rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    have h4 : m.totient ≤ Module.finrank ℚ (CyclotomicField m k) := by
      have := IsPrimitiveRoot.lcm_totient_le_finrank (K := ℚ) hζ hζ
        (by rw [Nat.lcm_self]; exact Polynomial.cyclotomic.irreducible_rat (NeZero.pos m))
      rwa [Nat.lcm_self] at this
    have h5 : Module.finrank ℚ (CyclotomicField m k) = Module.finrank ℚ k * Module.finrank k (CyclotomicField m k) :=
      (Module.finrank_mul_finrank ℚ k (CyclotomicField m k)).symm
    have h6 : 0 < Module.finrank k (CyclotomicField m k) := Module.finrank_pos
    rw [h2, h3] at h1
    rw [h5, ← h1] at h4
    exact Nat.le_of_mul_le_mul_right h4 h6
  · intro W hW
    set ζ := IsCyclotomicExtension.zeta m k (CyclotomicField m k)
    let z : 𝓞 (CyclotomicField m k) := ⟨ζ, hζ.isIntegral (NeZero.pos m)⟩
    have hz : z ^ m = 1 :=
      RingOfIntegers.coe_injective (by rw [map_pow, map_one]; exact hζ.pow_eq_one)
    have hmW : ((m : ℕ) : 𝓞 (CyclotomicField m k)) ∉ W.asIdeal := by
      intro h
      apply hW
      show (m : 𝓞 k) ∈ W.asIdeal.comap (algebraMap (𝓞 k) (𝓞 (CyclotomicField m k)))
      rw [Ideal.mem_comap, map_natCast]
      exact h
    have key : ∀ (s : Gal(CyclotomicField m k/k)) (e : ℕ),
        (∀ x, MulSemiringAction.toAlgHom (𝓞 k) (𝓞 (CyclotomicField m k)) s x - x ^ e ∈ W.asIdeal) →
        ((hζ.autToPow k s : (ZMod m)ˣ) : ZMod m) = e := by
      intro s e hs
      have h1 := pow_root (MulSemiringAction.toAlgHom (𝓞 k) (𝓞 (CyclotomicField m k)) s) W.asIdeal e hs hz hmW
      have h2 : s ζ = ζ ^ e := by
        have := congrArg (algebraMap (𝓞 (CyclotomicField m k)) (CyclotomicField m k)) h1
        rw [map_pow] at this
        exact this
      rw [← hζ.autToPow_spec k s] at h2
      rw [← ZMod.natCast_zmod_val ((hζ.autToPow k s : ZMod m)), ZMod.natCast_eq_natCast_iff]
      have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.2 ⟨m, NeZero.pos m, hζ.pow_eq_one⟩
      have := hfin.pow_eq_pow_iff_modEq.1 h2
      rwa [← hζ.eq_orderOf] at this
    refine ⟨fun s hs => Units.ext ?_, fun σ hσ => ?_⟩
    · rw [key s 1 (fun x => by rw [pow_one]; exact hs x)]
      simp
    · rw [key σ _ hσ]
      congr 1

end GeneralLinearForms.Proofs₂.CyclotomicCharacterImage
