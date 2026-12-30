import Gln.AnabelianGeometry.ReciprocityLaw.Defs
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.HeckeReciprocity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.CharactersAndWeights.WeightExistence

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong.Hecke
open NumberField ProPGrothendieck.MeasureValuedCocycles
open ProPGrothendieck.NumberFieldCase₂ (IsWeightVector₂ padicIntToPadicComplex₆ norm_padicIntToPadicComplex₃)

variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] {log : ℂ_[p] → ℂ_[p]}
  {ψ χ : GaloisGroup K →* Multiplicative ℤ_[p]} {a c : (K →+* ℂ_[p]) → ℂ_[p]}

theorem norm_units (u : ℤ_[p]ˣ) : ‖padicIntToPadicComplex₆ p u‖ = 1 := (norm_padicIntToPadicComplex₃ _).trans (PadicInt.norm_units u)

theorem type_pow_div (hc : IsWeightVector₂ p log χ c) (ha : IsWeightVector₂ p log ψ a) (n : ℕ) :
    IsWeightVector₂ p log (χ ^ n / ψ) fun τ => n * c τ - a τ := by
  obtain ⟨e, he, hc⟩ := hc
  obtain ⟨d, hd, ha⟩ := ha
  refine ⟨fun v => e v ^ n / d v, fun g w hw hpw hg => ?_, fun x hx => ?_⟩
  · exact congrArg₂ (· ^ n / ·) (he g w hw hpw hg) (hd g w hw hpw hg)
  · rw [om, Multiset.prod_map_div, Multiset.prod_map_pow, ← om, ← om]
    simp [hc x hx, ha x hx, sub_mul, mul_assoc, Finset.mul_sum]

theorem type_eq_zero (hp : p ≠ 2) (hlog : IsPadicLogOnNormOne log) (hψ : Continuous ψ) (ha : IsWeightVector₂ p log ψ a)
    {τ : K →+* ℂ_[p]} {w : Ideal (𝓞 (AlgebraicClosure K))} [w.IsMaximal] (hτ : IsPlaceOfEmbedding₃ τ (w.under (𝓞 K)))
    (h : w.inertia (GaloisGroup K) ≤ ψ.ker) : a τ = 0 := by
  obtain ⟨d, hd, ha⟩ := ha
  refine padic_log_lemma_two_holds p K log a τ _ hlog hτ fun ε hε => ?_
  obtain ⟨r, hr⟩ := PadicInt.exists_pow_neg_lt p hε
  let π := (PadicInt.toZModPow (p := p) r).toAddMonoidHom.toMultiplicative
  obtain ⟨M, hM⟩ := artin_reciprocity hp (ψ := π.comp ψ) (d := fun v => π (d v))
    ((isLocallyConstant_toZModPow₉ r).comp_continuous (continuous_toAdd.comp hψ) {0})
    fun g w hw hpw hg => congrArg π (hd g w hw hpw hg)
  refine ⟨M, fun x hx hnear => lt_of_le_of_lt ?_ hr⟩
  rw [← ha x hx, norm_algebraMap', ← PadicInt.norm_def, PadicInt.norm_le_pow_iff_mem_span_pow,
    ← PadicInt.ker_toZModPow]
  refine (idealExtension_map π d _).symm.trans (hM x hx fun w' _ hpw => ?_)
  refine (hnear (w'.under (𝓞 K)) inferInstance (by simpa using hpw)).imp_left fun e => ?_
  obtain ⟨s, rfl⟩ := gal_trans K _ w w' e.symm
  rw [gal_inertia]
  rintro _ ⟨g, hg, rfl⟩
  simp [MonoidHom.mem_ker.1 (h hg)]

theorem type_cyclotomic (hlog : IsPadicLogOnNormOne log) {f : ℤ_[p]ˣ →* Multiplicative ℤ_[p]} (hc : Continuous f)
    (hf : ∀ u, padicIntToPadicComplex₆ p (f u).toAdd = log (padicIntToPadicComplex₆ p u)) :
    IsWeightVector₂ p log (f.comp (cy p K (AlgebraicClosure K))) 1 := by
  obtain ⟨_, ⟨d, hd, -⟩, -⟩ := ProPGrothendieck.NumberFieldCase₂.existsUnique_isWeightVector hlog (f.comp (cy p K (AlgebraicClosure K)))
    (hc.comp (cyclotomicCharacter.continuous p K _))
  have key (I : Ideal (𝓞 K)) (hI : IsNonzeroCoprimeIdeal p I) : ∃ u, om d I = f u ∧ u.val = I.absNorm := by
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact absurd rfl hI.1
    | h₂ I h => exact ⟨1, by simp [Ideal.isUnit_iff.1 h, idealExtension_top₂]⟩
    | h₃ I v h0 hv ih =>
      obtain ⟨u, hu, hnorm⟩ := ih (idealCoprime_mul_iff.1 hI).2
      have hmax := (Ideal.isPrime_of_prime hv).isMaximal hv.ne_zero
      obtain ⟨w, hw, rfl⟩ := gal_over K (AlgebraicClosure K) v
      have hpw : (p : 𝓞 _) ∉ w := by simpa using (idealCoprime_iff_notMem_of_isMaximal hmax).1 (idealCoprime_mul_iff.1 hI).1
      obtain ⟨g, hg⟩ := exists_frobenius_of_isMaximal (K := K) w hw
      refine ⟨cy p K _ g * u, ?_, ?_⟩
      · rw [idealExtension_mul₂ d hv.ne_zero h0, om_of_isMaximal d hmax, hd g w hw hpw hg, hu, map_mul]
        rfl
      · rw [Units.val_mul, hnorm, ProPGrothendieck.KummerCharacters₂.E.cyclotomic_frobenius_eq_absNorm₂ hw hpw hg, map_mul, Nat.cast_mul]
  refine ⟨d, hd, fun x hx => ?_⟩
  obtain ⟨u, hu, hnorm⟩ := key _ hx
  have hsq : padicIntToPadicComplex₆ p u ^ 2 = ∏ τ : K →+* ℂ_[p], τ x ^ 2 := by
    rw [hnorm, map_natCast, Ideal.absNorm_span_singleton, ← Int.cast_natCast, ← Int.cast_pow,
      Int.natAbs_sq, Int.cast_pow, ← map_intCast (algebraMap ℚ ℂ_[p]), Algebra.coe_norm_int,
      Algebra.norm_eq_prod_embeddings, Finset.prod_pow, ← (RingHom.equivRatAlgHom _ _).prod_comp]
    rfl
  rw [coprime_span_singleton_iff_norm_embedding_eq_one] at hx
  rw [hu]
  refine (hf u).trans (mul_left_cancel₀ (Nat.cast_ne_zero.2 two_ne_zero) ?_)
  rw [← padicLog_pow_of_norm_eq_one₂ hlog (norm_units u), hsq, padicLog_prod hlog _ _ (by simp [hx])]
  simp only [padicLog_pow_of_norm_eq_one₂ hlog (hx _), Pi.one_apply, one_mul, Finset.mul_sum]

theorem exists_frobenius_pow_eq_prod (hp : p ≠ 2) {u : GaloisGroup K →* ℤ_[p]ˣ} (hu : Continuous u)
    {b : (K →+* ℂ_[p]) → ℕ} (hb : ∀ τ, ∃ w : Ideal (𝓞 (AlgebraicClosure K)), w.IsMaximal ∧
      IsPlaceOfEmbedding₃ τ (w.under (𝓞 K)) ∧ ∀ g ∈ w.inertia (GaloisGroup K), IsOfFinOrder (cy p K _ g ^ b τ / u g))
    {v : Place K} (hv : (p : 𝓞 K) ∉ v.asIdeal) {σ : GaloisGroup K} (hσ : IsFrobenius v σ) :
    ∃ n ≠ 0, ∃ x : 𝓞 K, v.asIdeal ^ n = Ideal.span {x} ∧
      padicIntToPadicComplex₆ p (u σ) ^ n = ∏ τ : K →+* ℂ_[p], τ x ^ b τ := by
  obtain ⟨log, hlog⟩ := (padic_log_existence_holds p).1
  obtain ⟨f, hc, hf⟩ := ProPGrothendieck.NumberFieldCase₂.exists_continuous_log_hom_padicInt_units hlog
  obtain ⟨a, ha, -⟩ := ProPGrothendieck.NumberFieldCase₂.existsUnique_isWeightVector hlog (f.comp u) (hc.comp hu)
  have hab (τ) : b τ = a τ := by
    obtain ⟨w, _, hτ, h⟩ := hb τ
    simpa [sub_eq_zero] using type_eq_zero hp hlog (ψ := f.comp (cy p K _) ^ b τ / f.comp u)
      (((hc.comp (cyclotomicCharacter.continuous p K _)).pow _).div' (hc.comp hu))
      (type_pow_div (type_cyclotomic hlog hc hf) ha _) hτ
      fun g hg => by simpa using (f.isOfFinOrder (h g hg)).eq_one'
  obtain ⟨d, hd, ha⟩ := ha
  have hdv : d v.asIdeal = f (u σ) := by
    obtain ⟨w, _, hw, h⟩ := hσ
    have hmax := Ideal.IsMaximal.of_liesOver_isMaximal w v.asIdeal
    rw [hw.over] at h hv ⊢
    exact hd σ w hmax (by simpa using hv) h
  obtain ⟨n, hn, x, hx⟩ : ∃ n ≠ 0, ∃ x, v.asIdeal ^ n = Ideal.span {x} := by
    obtain ⟨n, hn, h⟩ := (isOfFinOrder_of_finite
      (ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩)).exists_pow_eq_one
    rw [← map_pow, SubmonoidClass.mk_pow, ClassGroup.mk0_eq_one_iff] at h
    exact ⟨n, hn.ne', h.1⟩
  have hxp : IsNonzeroCoprimeIdeal p (Ideal.span {x}) := hx ▸ idealCoprime_pow ((idealCoprime_iff_notMem_of_isMaximal v.isMaximal).2 hv) n
  have hx1 := (coprime_span_singleton_iff_norm_embedding_eq_one x).1 hxp
  have hprod : ‖∏ τ : K →+* ℂ_[p], τ x ^ b τ‖ = 1 := by simp [hx1]
  have hζ : IsOfFinOrder (padicIntToPadicComplex₆ p ↑(u σ ^ n)⁻¹ * ∏ τ : K →+* ℂ_[p], τ x ^ b τ) := by
    rw [← ((padic_log_existence_holds p).2 log hlog).2.1 _ (by rw [norm_mul, norm_units, hprod, one_mul]),
      hlog.1 _ _ (norm_units _) hprod, ← hf, padicLog_prod hlog _ _ (by simp [hx1])]
    simp only [padicLog_pow_of_norm_eq_one₂ hlog (hx1 _), hab]
    rw [← ha x hxp, ← hx, idealExtension_pow, om_of_isMaximal d v.isMaximal, hdv, map_inv, toAdd_inv, map_neg, map_pow]
    exact neg_add_cancel _
  obtain ⟨k, hk, hζ⟩ := hζ.exists_pow_eq_one
  refine ⟨n * k, by positivity, x ^ k, by rw [pow_mul, hx, Ideal.span_singleton_pow], ?_⟩
  rw [mul_pow, map_units_inv, inv_pow, inv_mul_eq_one₀ (((u σ ^ n).isUnit.map _).pow k).ne_zero] at hζ
  simpa [pow_mul, ← Finset.prod_pow, pow_right_comm _ k] using hζ

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong.Hecke
