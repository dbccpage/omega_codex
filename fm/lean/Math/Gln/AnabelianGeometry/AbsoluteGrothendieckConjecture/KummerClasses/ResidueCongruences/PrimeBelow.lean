import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.ResidueCongruences.FermatLittle
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.ResidueCongruences
open NumberField IsDedekindDomain
noncomputable section
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] (σ : k →+* K)

def primeBelowAlong (R : HeightOneSpectrum (𝓞 K)) : HeightOneSpectrum (𝓞 k) where
  asIdeal := R.asIdeal.comap (RingOfIntegers.mapRingHom σ)
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := by
    intro h
    have hm : ((Ideal.absNorm R.asIdeal : ℕ) : 𝓞 k) ∈
        R.asIdeal.comap (RingOfIntegers.mapRingHom σ) := by
      rw [Ideal.mem_comap, map_natCast]; exact Ideal.absNorm_mem _
    rw [h, Ideal.mem_bot] at hm
    exact absNorm_asIdeal_ne_zero R (Nat.cast_eq_zero.mp hm)

lemma exists_valuation_eq_primeBelowAlong_pow (R : HeightOneSpectrum (𝓞 K)) : ∃ e : ℕ, 0 < e ∧ ∀ a : k,
    R.valuation K (σ a) = ((primeBelowAlong σ R).valuation k a) ^ e := by
  letI : Algebra k K := σ.toAlgebra
  haveI : R.asIdeal.LiesOver (primeBelowAlong σ R).asIdeal := ⟨rfl⟩
  refine ⟨(primeBelowAlong σ R).asIdeal.ramificationIdx' R.asIdeal,
    Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver _ (primeBelowAlong σ R).ne_bot),
    fun a => ?_⟩
  exact ((primeBelowAlong σ R).valuation_liesOver K R a).symm

lemma norm_below (R : HeightOneSpectrum (𝓞 K)) (hR : R ∈ D1 K) :
    Ideal.absNorm (primeBelowAlong σ R).asIdeal = Ideal.absNorm R.asIdeal := by
  have hp : (Ideal.absNorm R.asIdeal).Prime := hR
  let f : (𝓞 k ⧸ (primeBelowAlong σ R).asIdeal) →+* (𝓞 K ⧸ R.asIdeal) :=
    Ideal.quotientMap R.asIdeal (RingOfIntegers.mapRingHom σ) le_rfl
  have hf : Function.Injective f := Ideal.quotientMap_injective
  have hd := AddSubgroup.card_addSubgroup_dvd_card f.toAddMonoidHom.range
  rw [← Nat.card_congr (AddMonoidHom.ofInjective (f := f.toAddMonoidHom) hf).toEquiv,
    card_quotient_asIdeal_eq_absNorm, card_quotient_asIdeal_eq_absNorm] at hd
  have h2 := two_le_absNorm_asIdeal (primeBelowAlong σ R)
  rcases (Nat.dvd_prime hp).mp hd with h | h
  · omega
  · exact h

lemma ord_map_eq_mul_ord_primeBelowAlong (R : HeightOneSpectrum (𝓞 K)) (e : ℕ)
    (he : ∀ a : k, R.valuation K (σ a) = ((primeBelowAlong σ R).valuation k a) ^ e) (y : kˣ) :
    ord R (Units.map σ.toMonoidHom y) = e * ord (primeBelowAlong σ R) y := by
  show -WithZero.log (R.valuation K (σ (y : k))) = _
  unfold ord
  rw [he, WithZero.log_pow, nsmul_eq_mul]; ring

theorem residueCongruence_primeBelow_holds : DegreeOnePrimeBelowResidue := by
  intro k K _ _ _ _ σ R hR
  obtain ⟨e, he0, he⟩ := exists_valuation_eq_primeBelowAlong_pow σ R
  have hN := norm_below σ R hR
  have hiff : ∀ a : k, (primeBelowAlong σ R).valuation k a < 1 ↔ R.valuation K (σ a) < 1 := fun a => by
    rw [he a]
    constructor
    · intro h; exact pow_lt_one₀ zero_le h he0.ne'
    · intro h; by_contra h'; exact (not_lt.mpr (one_le_pow₀ (not_lt.mp h'))) h
  refine ⟨primeBelowAlong σ R, rfl, hN, hiff, fun x a hx =>
    ⟨fun M => ?_, fun h => hx.2.1 h, fun M hM => ?_⟩⟩
  · show ((M : ℕ) : ℤ) ∣ ord R (Units.map σ.toMonoidHom (x.1 M))
    rw [ord_map_eq_mul_ord_primeBelowAlong σ R e he]; exact Dvd.dvd.mul_left (hx.1 M) _
  · obtain ⟨z, hz⟩ := hx.2.2 M (hM.trans hN.symm)
    refine ⟨Units.map σ.toMonoidHom z, ?_⟩
    have e1 : ((((x.map (Units.map σ.toMonoidHom)).1 M * Units.map σ.toMonoidHom z ^ (M : ℕ) :
        Kˣ) : K) - ((RingOfIntegers.mapRingHom σ a : 𝓞 K) : K)) =
        σ (((x.1 M * z ^ (M : ℕ) : kˣ) : k) - (a : k)) := by
      simp [Hat.map, map_sub, map_mul, map_pow, RingOfIntegers.mapRingHom_apply]
    rw [e1]; exact (hiff _).mp hz
end
end AbsoluteGrothendieck.DegreeOnePrimeRigidity.ResidueCongruences
