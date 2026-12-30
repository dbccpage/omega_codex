import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ConjugateSelfDualCharacters
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobalAtP.CyclotomicRamification
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AlgebraicCharacterExistence.Defs

set_option autoImplicit false

open scoped NumberField Pointwise
open NumberField IsDedekindDomain DworkFamily.St ArtinGalois.Data
noncomputable section
namespace ArtinGaloisProofs.AlgebraicCharacterExistence₂

theorem frob_not (K : Fld) [NumberField K] (p : ℕ) [Fact p.Prime] (Q : Ideal Zb) [hQ : Q.IsMaximal]
    (hpQ : (p : Zb) ∉ Q) (g : AbsGaloisRat) (hgD : g ∈ DecompositionGroupAt Q) (hgK : g ∈ Gal K) (ζ : Qb) (hζ : IsPrimitiveRoot ζ p)
    (hg : g ζ ≠ ζ) : ¬ p ∣ Nat.card (𝓞 K ⧸ (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ K Q).asIdeal) - 1 := by
  classical
  intro hdiv
  have hp : p.Prime := Fact.out
  let z : Zb := ⟨ζ, hζ.isIntegral hp.pos⟩
  have hz : IsPrimitiveRoot z p := hζ.of_map_of_injective (f := algebraMap Zb Qb) RingOfIntegers.coe_injective
  let π := Ideal.Quotient.mk Q
  letI : Field (Zb ⧸ Q) := Ideal.Quotient.field Q
  have zp : (π z) ^ p = 1 := by rw [← map_pow, hz.pow_eq_one, map_one]
  have z1 : π z ≠ 1 := by
    intro e
    have hmem : (1 : Zb) - z ∈ Q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one]
      exact sub_eq_zero.2 e.symm
    apply hpQ
    have hev := congrArg (Polynomial.eval 1) (Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hz)
    rw [Polynomial.eval_one_cyclotomic_prime, Polynomial.eval_prod] at hev
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hev
    rw [hev]
    exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem (fun μ => (1 : Zb) - μ)
      ((mem_primitiveRoots hp.pos).2 hz)) hmem
  have hz' : IsPrimitiveRoot (π z) p := by
    have := IsPrimitiveRoot.orderOf (π z)
    rwa [orderOf_eq_prime zp z1] at this
  let v := (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ K Q).asIdeal
  have hvne : v ≠ ⊥ := (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ K Q).ne_bot
  have : Finite (𝓞 K ⧸ v) := Ideal.finiteQuotientOfFreeOfNeBot v hvne
  letI : Fintype (𝓞 K ⧸ v) := Fintype.ofFinite _
  have hvmax : v.IsMaximal := (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ K Q).isMaximal
  letI : Field (𝓞 K ⧸ v) := Ideal.Quotient.field v
  have hcard : p ∣ Fintype.card (𝓞 K ⧸ v)ˣ := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card]; exact hdiv
  obtain ⟨η, hη⟩ := exists_prime_orderOf_dvd_card p hcard
  let ι : (𝓞 K ⧸ v) →+* (Zb ⧸ Q) := Ideal.quotientMap Q (algebraMap (𝓞 K) Zb) le_rfl
  have ηp : (ι (η : 𝓞 K ⧸ v)) ^ p = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, ← hη, pow_orderOf_eq_one, Units.val_one, map_one]
  have η1 : ι (η : 𝓞 K ⧸ v) ≠ 1 := by
    intro e
    have e' : (η : 𝓞 K ⧸ v) = 1 := ι.injective (e.trans (map_one ι).symm)
    have : η = 1 := Units.ext e'
    rw [this, orderOf_one] at hη
    exact hp.one_lt.ne hη
  obtain ⟨i, hip, hi⟩ := hz'.eq_pow_of_pow_eq_one ηp
  have hi0 : i ≠ 0 := by
    rintro rfl; exact η1 (by rw [← hi, pow_zero])
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (η : 𝓞 K ⧸ v)
  have hA : π (algebraMap (𝓞 K) Zb a) = π z ^ i := by
    rw [hi, ← ha]; rfl
  have gfix : g • (algebraMap (𝓞 K) Zb a) = algebraMap (𝓞 K) Zb a := by
    apply RingOfIntegers.coe_injective
    change g ((a : K) : Qb) = ((a : K) : Qb)
    exact hgK ⟨_, (a : K).2⟩
  have gQ : ∀ x ∈ Q, g • x ∈ Q := fun x hx => by
    have : g • x ∈ g • Q := Ideal.smul_mem_pointwise_smul g x Q hx
    rwa [hgD] at this
  have hsub : algebraMap (𝓞 K) Zb a - z ^ i ∈ Q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hA, map_pow, sub_self]
  have hsub' : algebraMap (𝓞 K) Zb a - (g • z) ^ i ∈ Q := by
    have := gQ _ hsub
    rwa [smul_sub, gfix, smul_pow'] at this
  have hgz : (g • z) ^ p = 1 := by rw [← smul_pow', hz.pow_eq_one, smul_one]
  obtain ⟨k, hkp, hk⟩ := hz.eq_pow_of_pow_eq_one hgz
  have hw : IsPrimitiveRoot (π z ^ i) p := hz'.pow_of_coprime i (Nat.coprime_of_lt_prime hi0 hip hp).symm
  have e1 : (π z ^ i) ^ k = (π z ^ i) ^ 1 := by
    have : π ((g • z) ^ i) = π (z ^ i) := Ideal.Quotient.eq.2 (by
      have := Q.sub_mem hsub hsub'
      rwa [sub_sub_sub_cancel_left] at this)
    rw [← hk, ← pow_mul, map_pow, map_pow] at this
    rw [pow_one, ← pow_mul, mul_comm i k, this]
  have k1 : k = 1 := hw.pow_inj hkp hp.one_lt e1
  apply hg
  have : g • z = z := by rw [← hk, k1, pow_one]
  exact congrArg (fun x : Zb => (x : Qb)) this

theorem zeta_notin (K : Fld) (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (hu : UnrIn K p) (ζ : Qb)
    (hζ : IsPrimitiveRoot ζ p) : ζ ∉ K := by
  intro hK
  have hp : p.Prime := Fact.out
  let F : Fld := IntermediateField.adjoin ℚ {ζ}
  haveI hc : IsCyclotomicExtension {p} ℚ F := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  haveI : NumberField F := IsCyclotomicExtension.numberField {p} ℚ _
  have hFK : F ≤ K := IntermediateField.adjoin_simple_le_iff.2 hK
  have hker : RingHom.ker (algebraMap ℤ Zb) ≤ Ideal.span {(p : ℤ)} := by
    intro x hx
    have : (algebraMap ℤ Zb) x = 0 := hx
    have hx0 : x = 0 := by
      have := congrArg (fun y : Zb => (y : Qb)) this
      simpa using this
    simp [hx0]
  haveI : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨Q, hQ, hQc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) (Ideal.span {(p : ℤ)}) hker
  haveI := hQ
  have hpQ : (p : Zb) ∈ Q := by
    have : (p : ℤ) ∈ Q.comap (algebraMap ℤ Zb) := hQc ▸ Ideal.mem_span_singleton_self _
    simpa using this
  have hUn : CharactersWithLocalConditions.UnramAt Q F := fun g hg => by
    change g ∈ F.fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    simpa using hu Q hQ hpQ g hg 1 x (hFK hx)
  rw [CharactersWithLocalConditions.unramAt_iff] at hUn
  haveI : (Q.under (𝓞 F)).IsPrime := Ideal.IsPrime.under _ _
  haveI lo : (Q.under (𝓞 F)).LiesOver (Ideal.span {(p : ℤ)}) := by
    rw [Ideal.liesOver_iff]
    refine Ideal.IsMaximal.eq_of_le (Int.ideal_span_isMaximal_of_prime p) Ideal.IsPrime.ne_top' ?_
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, algebraMap_int_eq, map_natCast]
    show algebraMap _ Zb (p : 𝓞 F) ∈ Q
    rw [map_natCast]
    exact hpQ
  have e1 := IsCyclotomicExtension.Rat.ramificationIdx_eq_of_prime (p := p) (K := F) (Q.under (𝓞 F))
  rw [RegularReciprocity.RamifiedCyclicExtension.ram_z, hUn] at e1
  omega

theorem v0P : V0P := by
  intro K _ _ p _ hp7 hu
  have hp : p.Prime := Fact.out
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb p
  have hζK := zeta_notin K p (by omega) hu ζ hζ
  obtain ⟨Q, hQ, hQB, hQD, hφ⟩ := LocalLanglandsCorrespondence.ch.exists_t1 (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) (k := K) (N := K) le_rfl {p}
    (by simpa using hp) ζ
  obtain ⟨φ, hφ1, hφ2⟩ := hφ hζK
  haveI := hQ
  have hpQ : (p : Zb) ∉ Q := hQB p (Finset.mem_singleton_self p)
  obtain ⟨s, hs, hsk⟩ := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.exists_s K
  have hcv := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.conjPlace_place K Q hs hsk
  haveI hQ' : (s • Q).IsMaximal := WeilDeligneTheory.max_smul s hQ
  have hpQ' : (p : Zb) ∉ s • Q := by
    intro h
    apply hpQ
    have := (Ideal.mem_pointwise_smul_iff_inv_smul_mem).1 h
    rwa [show s⁻¹ • (p : Zb) = p from map_natCast (MulSemiringAction.toRingHom _ Zb s⁻¹) p] at this
  have notin : ∀ (P : Ideal Zb) [P.IsMaximal], (p : Zb) ∉ P → (p : 𝓞 K) ∉ (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ K P).asIdeal :=
    fun P _ h h' => h (by
      have := Ideal.mem_comap.1 h'
      simpa using this)
  have hdec : s * φ * s⁻¹ ∈ DecompositionGroupAt (s • Q) := by
    change (s * φ * s⁻¹) • (s • Q) = s • Q
    rw [mul_smul, mul_smul, inv_smul_smul, show φ • Q = Q from hφ1.1]
  have hmove : (s * φ * s⁻¹) (s ζ) ≠ s ζ := by
    have e : s⁻¹ (s ζ) = ζ := by rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    change s (φ (s⁻¹ (s ζ))) ≠ s ζ
    rw [e]
    exact fun h => hφ2 (s.injective h)
  refine ⟨CharactersWithLocalConditions.placeUnderMaximalIdeal₃ K Q, notin Q hpQ, ?_, frob_not K p Q hpQ φ hφ1.1 hφ1.2 ζ hζ hφ2, ?_⟩
  · rw [hcv]; exact notin _ hpQ'
  · rw [hcv]
    exact frob_not K p (s • Q) hpQ' (s * φ * s⁻¹) hdec (LocalLanglandsCorrespondence.ch.nml hs hφ1.2) (s ζ)
      (hζ.map_of_injective (f := (s : Qb →+* Qb)) s.injective) hmove

end ArtinGaloisProofs.AlgebraicCharacterExistence₂
