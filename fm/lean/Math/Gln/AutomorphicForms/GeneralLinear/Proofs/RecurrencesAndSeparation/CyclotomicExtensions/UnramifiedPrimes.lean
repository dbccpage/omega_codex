import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.PlacesInTowers
import Gln.AutomorphicForms.GeneralLinear.InducedSystems.RootsOfUnityInertia

open NumberField IsDedekindDomain RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.Proofs₂.CyclotomicUnramifiedPrimes
open GeneralLinearForms.Proofs₂.CyclotomicInertiaOrder

theorem cyclotomic_inertia_trivial {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] [IsGalois K L] (W : Pl L) (hm : (m : 𝓞 L) ∉ W.asIdeal) :
    W.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot K L (Set.mem_singleton m) (NeZero.ne m)
  obtain ⟨z, hz, hzζ⟩ := int_root hm0 hζ
  rw [← card_inertia_eq_ramificationIdx₂ W]
  have hsub : Subsingleton (W.asIdeal.inertia Gal(L/K)) := by
    refine ⟨fun a b => ?_⟩
    have key : ∀ s : W.asIdeal.inertia Gal(L/K), s = 1 := by
      rintro ⟨σ, hσ⟩
      set a := ((hζ.autToPow K σ : (ZMod m)ˣ) : ZMod m).val with ha
      have hspec : ζ ^ a = σ ζ := hζ.autToPow_spec K σ
      have hsz : σ • z = z ^ a := by
        apply RingOfIntegers.ext
        rw [GeneralLinearForms.Proofs₂.TowerIntegers.coe_smul, hzζ, show ((z ^ a : 𝓞 L) : L) = (z : L) ^ a from SubmonoidClass.coe_pow z a, hzζ]
        exact hspec.symm
      have hmem : z ^ a - z ∈ W.asIdeal := by
        have := hσ z
        rwa [hsz] at this
      have hz1 : z ^ (m - 1) * z = 1 := by
        rw [← pow_succ, Nat.sub_add_cancel hm0, hz.pow_eq_one]
      have h2 : z ^ (a + (m - 1)) - 1 ∈ W.asIdeal := by
        have e : z ^ (a + (m - 1)) - 1 = (z ^ a - z) * z ^ (m - 1) := by
          rw [pow_add]; linear_combination hz1
        rw [e]
        exact Ideal.mul_mem_right _ _ hmem
      have h3 := pow_eq_one_of_mem W.asIdeal hm0 hz hm _ h2
      have h4 : z ^ a = z := by
        rw [pow_add] at h3
        calc z ^ a = z ^ a * (z ^ (m - 1) * z) := by rw [hz1, mul_one]
          _ = (z ^ a * z ^ (m - 1)) * z := by ring
          _ = z := by rw [h3, one_mul]
      have h5 : σ ζ = ζ := by
        rw [← hspec, ← hzζ, show (z : L) ^ a = ((z ^ a : 𝓞 L) : L) from (SubmonoidClass.coe_pow z a).symm, h4]
      have hs1 : σ = 1 := by
        have : σ.toAlgHom = (AlgEquiv.refl : L ≃ₐ[K] L).toAlgHom := by
          apply (hζ.powerBasis K).algHom_ext
          simpa using h5
        ext x
        exact DFunLike.congr_fun this x
      exact Subtype.ext hs1
    rw [key a, key b]
  exact Nat.card_unique

theorem main : GeneralLinearForms.RecurrencesAndSeparation.CyclotomicDiscriminantPrimes := by
  intro K K' _ _ _ _ _ m _ _ p hp hK hm
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hG : IsGalois K K' := IsCyclotomicExtension.isGalois {m} K K'
  rw [NumberField.not_dvd_discr_iff_forall_mem K (𝓞 K) hpZ] at hK
  rw [NumberField.not_dvd_discr_iff_forall_mem K' (𝓞 K') hpZ]
  intro P hP hpP
  have hb : P ≠ ⊥ := by
    rintro rfl
    have h0 : ((p : ℤ) : 𝓞 K') = 0 := by simpa using hpP
    exact hpZ.ne_zero (by exact_mod_cast h0)
  let W : Pl K' := ⟨P, hP, hb⟩
  have hmW : (m : 𝓞 K') ∉ P := by
    intro h
    have hc : IsCoprime (p : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hm)
    obtain ⟨a, b, hab⟩ := hc
    apply hP.ne_top
    rw [Ideal.eq_top_iff_one]
    have e : (1 : 𝓞 K') = (a : 𝓞 K') * ((p : ℤ) : 𝓞 K') + (b : 𝓞 K') * (m : 𝓞 K') := by
      have := congrArg (Int.cast : ℤ → 𝓞 K') hab
      push_cast at this ⊢
      exact this.symm
    rw [e]
    exact P.add_mem (P.mul_mem_left _ hpP) (P.mul_mem_left _ h)
  have he : P.ramificationIdx (𝓞 K) = 1 := cyclotomic_inertia_trivial (K := K) m W hmW
  have hlo : P.LiesOver (P.under (𝓞 K)) := ⟨rfl⟩
  have hpr : (P.under (𝓞 K)).IsPrime := inferInstance
  have h1 : Algebra.IsUnramifiedAt ℤ (P.under (𝓞 K)) := hK _ hpr (by
    show algebraMap (𝓞 K) (𝓞 K') ((p : ℤ) : 𝓞 K) ∈ P
    rwa [map_intCast])
  have h2 : Algebra.IsUnramifiedAt (𝓞 K) P := Ideal.ramificationIdx_eq_one_iff.1 he
  exact Algebra.IsUnramifiedAt.comp (P.under (𝓞 K)) P

end GeneralLinearForms.Proofs₂.CyclotomicUnramifiedPrimes
