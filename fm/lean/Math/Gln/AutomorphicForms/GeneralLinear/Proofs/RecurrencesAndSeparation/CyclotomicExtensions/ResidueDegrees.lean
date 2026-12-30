import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.CyclotomicExtensions.RootsOfUnity

open NumberField IsDedekindDomain RamanujanSelberg
open scoped Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.CyclotomicExtensionPlaces
open GeneralLinearForms.SatakeSystemBackground

theorem lift_res {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (p : Ideal A) [p.IsMaximal] [Finite (A ⧸ p)]
    (P : Ideal B) [P.IsMaximal] (h : p ≤ P.comap (algebraMap A B)) (z : B) (hz : z ^ Nat.card (A ⧸ p) - z ∈ P) :
    ∃ a, algebraMap A B a - z ∈ P := by
  let _ := Ideal.Quotient.field p
  let _ := Ideal.Quotient.field P
  obtain ⟨a, ha⟩ := in_range (Ideal.quotientMap P (algebraMap A B) h) (Ideal.Quotient.mk P z)
    (by rw [← map_pow, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]; exact hz)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨a, ?_⟩
  rw [Ideal.quotientMap_mk, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem] at ha
  exact ha

theorem card_q {K : Type} [Field K] [NumberField K] (v : Pl K) : Nat.card (𝓞 K ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem fin_q {K : Type} [Field K] [NumberField K] (v : Pl K) : Finite (𝓞 K ⧸ v.asIdeal) :=
  Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot

theorem m_out {K : Type} [Field K] [NumberField K] (v : Pl K) (m : ℕ) (h : ((m + 1 : ℕ) : 𝓞 K) ∈ v.asIdeal) :
    (m : 𝓞 K) ∉ v.asIdeal := by
  intro h2
  apply v.isPrime.ne_top
  rw [Ideal.eq_top_iff_one]
  have := v.asIdeal.sub_mem h h2
  simpa using this

theorem nat_up {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K'] (v' : Pl K') (n : ℕ) :
    (n : 𝓞 K) ∈ (v'.under (𝓞 K)).asIdeal ↔ (n : 𝓞 K') ∈ v'.asIdeal := by
  show (n : 𝓞 K) ∈ v'.asIdeal.comap (algebraMap (𝓞 K) (𝓞 K')) ↔ _
  rw [Ideal.mem_comap, map_natCast]

theorem deg_one {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K K'] (v' : Pl K')
    (hq : Ideal.absNorm (v'.under (𝓞 K)).asIdeal = m + 1) : v'.asIdeal.inertiaDeg (𝓞 K) = 1 := by
  have hζ := IsCyclotomicExtension.zeta_spec m K K'
  have : IsGalois K K' := IsCyclotomicExtension.isGalois {m} K K'
  set ζ := IsCyclotomicExtension.zeta m K K'
  let z : 𝓞 K' := ⟨ζ, hζ.isIntegral (NeZero.pos m)⟩
  have hz : z ^ m = 1 := RingOfIntegers.coe_injective (by rw [map_pow, map_one]; exact hζ.pow_eq_one)
  have hm1 : ((m + 1 : ℕ) : 𝓞 K') ∈ v'.asIdeal := by
    rw [← nat_up (K := K), ← hq]; exact Ideal.absNorm_mem _
  have hm := m_out v' m hm1
  have : v'.asIdeal.LiesOver (v'.under (𝓞 K)).asIdeal := ⟨rfl⟩
  have : v'.asIdeal.IsPrime := v'.isPrime
  have : (v'.under (𝓞 K)).asIdeal.IsPrime := (v'.under (𝓞 K)).isPrime
  have : v'.asIdeal.IsMaximal := v'.isMaximal
  have : (v'.under (𝓞 K)).asIdeal.IsMaximal := (v'.under (𝓞 K)).isMaximal
  have := fin_q (v'.under (𝓞 K))
  obtain ⟨a, ha⟩ := lift_res (v'.under (𝓞 K)).asIdeal v'.asIdeal le_rfl z (by
    rw [card_q, hq, pow_succ, hz, one_mul, sub_self]; exact zero_mem _)
  have hst : MulAction.stabilizer Gal(K'/K) v'.asIdeal = ⊥ := by
    rw [eq_bot_iff]
    intro σ hσ
    rw [MulAction.mem_stabilizer_iff] at hσ
    have h1 : σ • (algebraMap (𝓞 K) (𝓞 K') a - z) ∈ v'.asIdeal := by
      have := Ideal.smul_mem_pointwise_smul σ _ _ ha
      rwa [hσ] at this
    rw [smul_sub, smul_algebraMap] at h1
    have h2 : σ • z - z ∈ v'.asIdeal := by
      have := v'.asIdeal.sub_mem ha h1
      simpa using this
    have h3 : σ • z = z := root_eq v'.asIdeal (NeZero.ne m) (by rw [← smul_pow', hz, smul_one]) hz h2 hm
    have h4 : σ ζ = ζ := congrArg (algebraMap (𝓞 K') K') h3
    rw [Subgroup.mem_bot]
    apply AlgEquiv.coe_toAlgHom_injective
    apply AlgHom.ext_of_adjoin_eq_top (IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ)
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact h4
  have h := Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G := Gal(K'/K)) (v'.under (𝓞 K)).asIdeal v'.asIdeal
  rw [hst, Subgroup.card_bot] at h
  exact Nat.eq_one_of_mul_eq_one_left h.symm

theorem big_q {F F' : Type} [Field F] [NumberField F] [Field F'] [NumberField F'] [Algebra F F']
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} F F'] (w : Pl F') (hm : (m : 𝓞 F') ∉ w.asIdeal) :
    2 ≤ Ideal.absNorm w.asIdeal ∧ m + 1 ≤ Ideal.absNorm w.asIdeal := by
  have hζ := IsCyclotomicExtension.zeta_spec m F F'
  set ζ := IsCyclotomicExtension.zeta m F F'
  let z : 𝓞 F' := ⟨ζ, hζ.isIntegral (NeZero.pos m)⟩
  have hz : z ^ m = 1 := RingOfIntegers.coe_injective (by rw [map_pow, map_one]; exact hζ.pow_eq_one)
  have : w.asIdeal.IsMaximal := w.isMaximal
  have := fin_q w
  have h2 : 2 ≤ Ideal.absNorm w.asIdeal := by
    have h0 : Ideal.absNorm w.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
    have h1 : Ideal.absNorm w.asIdeal ≠ 1 := by rw [Ne, Ideal.absNorm_eq_one_iff]; exact w.isPrime.ne_top
    omega
  refine ⟨h2, ?_⟩
  have hzw : z ∉ w.asIdeal := by
    intro h
    apply w.isPrime.ne_top
    rw [Ideal.eq_top_iff_one, ← hz]
    exact Ideal.pow_mem_of_mem _ h _ (NeZero.pos m)
  have h3 := pow_card_sub w.asIdeal z hzw
  rw [card_q] at h3
  have h4 : z ^ (Ideal.absNorm w.asIdeal - 1) = 1 :=
    one_of w.asIdeal (m := m) (by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]) h3 hm
  have h5 : ζ ^ (Ideal.absNorm w.asIdeal - 1) = 1 := by
    have := congrArg (algebraMap (𝓞 F') F') h4
    rw [map_pow, map_one] at this
    exact this
  have h6 := Nat.le_of_dvd (by omega) (hζ.dvd_of_pow_eq_one _ h5)
  omega

end GeneralLinearForms.Proofs₂.CyclotomicExtensionPlaces
