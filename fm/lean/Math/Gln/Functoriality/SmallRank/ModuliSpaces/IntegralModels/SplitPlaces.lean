import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.UnramifiedCMExtension
section
open NumberField IsDedekindDomain
open scoped Pointwise
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryShimuraModels
namespace GenericFibreUniqueness
open CharactersWithLocalConditions AutomorphyLiftingStatement

theorem rat_place (v : HeightOneSpectrum (𝓞 ℚ)) {p : ℕ} (hp : p.Prime) (hv : (p : 𝓞 ℚ) ∈ v.asIdeal) :
    v.asIdeal = Ideal.span {(p : 𝓞 ℚ)} := by
  have h0 : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hprime : Prime (p : 𝓞 ℚ) := by
    have := (MulEquiv.prime_iff (Rat.ringOfIntegersEquiv.symm.toMulEquiv)).2 h0
    simpa using this
  have h1 : (Ideal.span {(p : 𝓞 ℚ)}).IsPrime := (Ideal.span_singleton_prime hprime.ne_zero).2 hprime
  have h2 : (Ideal.span {(p : 𝓞 ℚ)}).IsMaximal :=
    h1.isMaximal (by simpa [Ideal.span_singleton_eq_bot] using hprime.ne_zero)
  exact (h2.eq_of_le v.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).2 hv)).symm

theorem rat_val (v : HeightOneSpectrum (𝓞 ℚ)) {p : ℕ} (hp : p.Prime) (hv : (p : 𝓞 ℚ) ∈ v.asIdeal) :
    v.valuation ℚ (p : ℚ) = WithZero.exp (-1 : ℤ) := by
  have e : (p : ℚ) = algebraMap (𝓞 ℚ) ℚ (p : 𝓞 ℚ) := by simp
  have h0 : (p : 𝓞 ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [e, HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_singleton h0 (rat_place v hp hv)]

theorem rat_norm (v : HeightOneSpectrum (𝓞 ℚ)) {p : ℕ} (hp : p.Prime) (hv : (p : 𝓞 ℚ) ∈ v.asIdeal) :
    Ideal.absNorm v.asIdeal = p := by
  rw [rat_place v hp hv, Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]

theorem deg_one (k : Fld) [NumberField k] (P : Ideal Zb) [P.IsMaximal] (hD : Dec P ≤ Gal k) {p : ℕ} (hp : p.Prime)
    (hpP : (p : Zb) ∈ P) : qw (placeUnderMaximalIdeal₃ k P) = p ∧
      Valued.v ((p : ℕ) : Kw (placeUnderMaximalIdeal₃ k P)) = WithZero.exp (-1 : ℤ) := by
  have hd : Dec P ⊓ GaloisFixingSubgroupOfAlgebra ℚ ≤ GaloisFixingSubgroupOfAlgebra k := by rw [galoisFixingSubgroupOfAlgebra_eq_gal]; exact inf_le_left.trans hD
  obtain ⟨he, hf⟩ := (CharactersWithLocalConditions.dict ℚ k P).2.2 hd
  set w : HeightOneSpectrum (𝓞 k) := placeUnderMaximalIdeal₃ k P with hw
  have hpw : (p : 𝓞 k) ∈ w.asIdeal := (CharactersWithLocalConditions.nat_mem_under k P p).2 hpP
  let v : HeightOneSpectrum (𝓞 ℚ) := ⟨w.asIdeal.under (𝓞 ℚ), inferInstance, fun h => by
    have h1 : (p : 𝓞 ℚ) ∈ w.asIdeal.under (𝓞 ℚ) := by simpa [Ideal.under, Ideal.mem_comap] using hpw
    rw [h] at h1
    exact hp.ne_zero (by exact_mod_cast Ideal.mem_bot.1 h1)⟩
  have hpv : (p : 𝓞 ℚ) ∈ v.asIdeal := by
    change _ ∈ w.asIdeal.under (𝓞 ℚ)
    simpa [Ideal.under, Ideal.mem_comap] using hpw
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  constructor
  · have h := Ideal.absNorm_pow_inertiaDeg (R := 𝓞 ℚ) v.asIdeal w.asIdeal
    have hf' : w.asIdeal.inertiaDeg (𝓞 ℚ) = 1 := hf
    rw [hf', pow_one, rat_norm v hp hpv] at h
    rw [qw, ← AutomorphicTensorProduct.absNorm_eq_card, ← h]
  · have he' : w.asIdeal.ramificationIdx (𝓞 ℚ) = 1 := he
    haveI : Algebra.IsUnramifiedAt (𝓞 ℚ) w.asIdeal := (Ideal.ramificationIdx_eq_one_iff).1 he'
    have h := HeightOneSpectrum.valuation_liesOver k v w (p : ℚ)
    rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ v.ne_bot, Ideal.ramificationIdx_eq_one, pow_one,
      rat_val v hp hpv] at h
    have e : ((p : ℕ) : Kw w) = algebraMap k (Kw w) (algebraMap ℚ k (p : ℚ)) := by simp
    rw [e]
    exact (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w _).trans h.symm

end GenericFibreUniqueness
end UnitaryShimuraModels
end
end
section
open NumberField IsDedekindDomain
open scoped Pointwise
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryShimuraModels
open CharactersWithLocalConditions AutomorphyLiftingStatement
namespace GenericFibreUniqueness

theorem cc_not_fix {k E₀ : Fld} [NumberField k] [IsCMField k] (hb : UnitarySimilitudeShimura.Base k E₀) (c : G)
    (hck : ∀ x : k, c (x : Qb) = ((IsCMField.complexConj k x : k) : Qb)) : c ∉ Gal E₀ := by
  intro hc
  obtain ⟨d, δ, hd, hδ, hsq⟩ := hb.two
  have hk : δ ∈ k := hb.le hδ
  let y : k := ⟨δ, hk⟩
  have h1 : IsCMField.complexConj k y = y := Subtype.ext ((hck y).symm.trans (CharactersWithLocalConditions.mem_Gal.1 hc δ hδ))
  let φ : k →+* ℂ := Classical.choice inferInstance
  have h2 : (starRingEnd ℂ) (φ y) = φ y := by
    rw [← IsCMField.complexEmbedding_complexConj, h1]
  have h3 : (φ y).im = 0 := Complex.conj_eq_iff_im.1 h2
  have h4 : φ y ^ 2 = -(d : ℂ) := by
    have : y ^ 2 = -(d : k) := Subtype.ext (by simpa using hsq)
    rw [← map_pow, this]; simp
  have hd0 : 0 < d := by omega
  have h5 := congrArg Complex.re h4
  have h6 : (φ y).re ^ 2 = -(d : ℝ) := by
    simpa [pow_two, h3] using h5
  have h7 : (0 : ℝ) < d := by exact_mod_cast hd0
  nlinarith [sq_nonneg (φ y).re]

theorem split_of_dec {k E₀ : Fld} [NumberField k] [IsCMField k] (hb : UnitarySimilitudeShimura.Base k E₀) (P : Ideal Zb) [P.IsMaximal]
    (hD : Dec P ≤ Gal k) : UnitarySimilitudeShimura.SplitE E₀ (placeUnderMaximalIdeal₃ k P) := by
  obtain ⟨c, -, hck⟩ := AutomorphicTensorProduct.exists_cc k
  have hcE := cc_not_fix hb c hck
  have : FiniteDimensional ℚ E₀ :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hb.le).toLinearMap (RingHom.injective _)
  haveI : NumberField E₀ := CharactersWithLocalConditions.nf E₀
  have hne : P.under (𝓞 E₀) ≠ (c⁻¹ • P).under (𝓞 E₀) := fun h => by
    obtain ⟨g, hg, e2⟩ := CharactersWithLocalConditions.trans_primes E₀ P (c⁻¹ • P) h
    have hd : g⁻¹ * c⁻¹ ∈ Dec P := by rw [CharactersWithLocalConditions.mem_Dec, mul_smul, e2, inv_smul_smul]
    have : c⁻¹ ∈ Gal E₀ := by
      have := mul_mem hg (CharactersWithLocalConditions.Gal_anti hb.le (hD hd))
      rwa [mul_inv_cancel_left] at this
    exact hcE (by simpa using inv_mem this)
  have hnle : ¬ P.under (𝓞 E₀) ≤ (c⁻¹ • P).under (𝓞 E₀) := fun hle =>
    hne ((CharactersWithLocalConditions.under_max E₀ P).eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle)
  obtain ⟨y, hyP, hyQ⟩ := SetLike.not_le_iff_exists.1 hnle
  let x : 𝓞 k := ⟨IntermediateField.inclusion hb.le (y : E₀),
    y.2.map (IntermediateField.inclusion hb.le)⟩
  have hcoe : algebraMap (𝓞 k) Zb x = algebraMap (𝓞 E₀) Zb y := RingOfIntegers.ext rfl
  refine ⟨x, ?_, ?_, ?_⟩
  · change algebraMap (𝓞 k) Zb x ∈ P
    rw [hcoe]; exact hyP
  · exact (y : E₀).2
  · rw [← UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply, AutomorphicTensorProduct.conjPlace_asIdeal_eq_comap]
    intro h
    apply hyQ
    change algebraMap (𝓞 E₀) Zb y ∈ c⁻¹ • P
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, ← hcoe]
    have h' : algebraMap (𝓞 k) Zb _ ∈ P := h
    have e : c • algebraMap (𝓞 k) Zb x = algebraMap (𝓞 k) Zb
        (RingOfIntegers.mapRingHom (IsCMField.complexConj k).toRingEquiv.toRingHom x) :=
      RingOfIntegers.ext (hck (x : k))
    rw [e]; exact h'

end GenericFibreUniqueness

theorem manyW_holds : InfinitelyManySplitPlaces := by
  classical
  intro k E₀ _ _ hb R
  have hp : ∀ v : Pl k, ∃ p : ℕ, p.Prime ∧ (p : 𝓞 k) ∈ v.asIdeal := fun v => by
    obtain ⟨P, hP, e⟩ := CharactersWithLocalConditions.exists_over v
    haveI := hP
    obtain ⟨p, hp, hpP⟩ := CharactersWithLocalConditions.exists_prime_under P
    exact ⟨p, hp, e ▸ (CharactersWithLocalConditions.nat_mem_under k P p).2 hpP⟩
  choose pp hp1 hp2 using hp
  obtain ⟨P, hP, hB, hD⟩ := TameTaylorWilesSystems.UnitaryFormTowers.split_place k (R.image pp) (fun q hq => by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hq; exact hp1 v)
  haveI := hP
  obtain ⟨p, hp, hpP⟩ := CharactersWithLocalConditions.exists_prime_under P
  obtain ⟨h1, h2⟩ := GenericFibreUniqueness.deg_one k P hD hp hpP
  refine ⟨placeUnderMaximalIdeal₃ k P, fun hw => ?_, p, hp, (CharactersWithLocalConditions.nat_mem_under k P p).2 hpP, GenericFibreUniqueness.split_of_dec hb P hD, h1, h2⟩
  exact hB _ (Finset.mem_image_of_mem pp hw) ((CharactersWithLocalConditions.nat_mem_under k P _).1 (hp2 (placeUnderMaximalIdeal₃ k P)))

end UnitaryShimuraModels
end
end
