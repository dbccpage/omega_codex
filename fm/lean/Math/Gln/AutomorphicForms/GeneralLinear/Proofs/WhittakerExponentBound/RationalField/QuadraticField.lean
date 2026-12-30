import Gln.AutomorphicForms.GeneralLinear.Proofs.WhittakerExponentBound.RationalField.DegreeOnePlace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ExponentBoundQuadraticField
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.WhittakerExponentBound

theorem real_sqrt (z : ℂ) (r : ℝ) (hr : 0 < r) (h : z ^ 2 = r) : conj z = z := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hre him
  have hy : z.im = 0 := by
    by_contra hy
    have hx : z.re = 0 := by
      have : z.re * z.im = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · exact h'
      · exact absurd h' hy
    rw [hx] at hre
    nlinarith [mul_self_nonneg z.im]
  apply Complex.ext
  · simp
  · simp [hy]

theorem main : NumberFieldPlaces.St_q1 → WhittakerExponentBound.SqrtPrimeExtensionExists := by
  intro _ k _ _ _ v h1
  obtain ⟨p, hp, hpv, hnv, hns⟩ := exists_prime_absNorm_eq_and_not_isSquare h1 v
  set a : k := ((p : 𝓞 k) : k) with ha
  have hak : a = (p : k) := by rw [ha]; simp
  have hirr : Irreducible (X ^ 2 - C a : k[X]) := X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => hns ⟨b, by rw [← hb, pow_two]⟩
  haveI : Fact (Irreducible (X ^ 2 - C a : k[X])) := ⟨hirr⟩
  have hmon : (X ^ 2 - C a : k[X]).Monic := monic_X_pow_sub_C a (by norm_num)
  have hne : (X ^ 2 - C a : k[X]) ≠ 0 := hmon.ne_zero
  haveI : Module.Finite k (AdjoinRoot (X ^ 2 - C a : k[X])) := hmon.finite_adjoinRoot
  haveI hNF : NumberField (AdjoinRoot (X ^ 2 - C a : k[X])) := NumberField.of_module_finite k _
  set K := AdjoinRoot (X ^ 2 - C a : k[X]) with hK
  set δ : K := AdjoinRoot.root _ with hδ
  have hdeg : Module.finrank k K = 2 := by
    rw [(AdjoinRoot.powerBasis hne).finrank, AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C]
  have hsq : δ ^ 2 = algebraMap k K a := by
    have := AdjoinRoot.eval₂_root (X ^ 2 - C a : k[X])
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at this
    exact this
  have hap : algebraMap k K a = (p : K) := by
    have := congrArg (algebraMap k K) hak
    rwa [map_natCast] at this
  have hsq' : δ ^ 2 = (p : K) := hsq.trans hap
  have hrank : Module.finrank ℚ K = 2 := by
    rw [← Module.finrank_mul_finrank ℚ k K, h1, hdeg]
  have hunr : IsUnramifiedAtInfinitePlaces k K := by
    refine ⟨fun w => (NumberField.InfinitePlace.isUnramified_iff).2 (Or.inl ?_)⟩
    rw [← NumberField.InfinitePlace.mk_embedding w, NumberField.InfinitePlace.isReal_mk_iff, NumberField.ComplexEmbedding.isReal_iff]
    set φ := w.embedding
    apply AdjoinRoot.ringHom_ext
    · ext x
      have hr : NumberField.ComplexEmbedding.IsReal (φ.comp (algebraMap k K)) :=
        NumberField.InfinitePlace.isReal_mk_iff.1 (NumberField.IsTotallyReal.isReal _)
      exact RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.1 hr) x
    · show conj (φ δ) = φ δ
      refine real_sqrt _ (p : ℝ) (by exact_mod_cast hp.pos) ?_
      rw [← map_pow, hsq', map_natCast]; simp
  have hint : IsIntegral ℤ δ := by
    refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
    rw [hsq']; exact (isIntegral_natCast (R := ℤ) (B := K) (a := p))
  obtain ⟨y, hy⟩ : ∃ y : 𝓞 K, (y : K) = δ := ⟨⟨δ, hint⟩, rfl⟩
  have e : y ^ 2 = (p : 𝓞 K) := by
    apply NumberField.RingOfIntegers.ext
    rw [show ((y ^ 2 : 𝓞 K) : K) = (y : K) ^ 2 from map_pow (algebraMap (𝓞 K) K) y 2, hy, hsq']; simp
  have hny : Ideal.absNorm (Ideal.span {y}) = p := by
    have h2 : Ideal.absNorm (Ideal.span {y}) ^ 2 = p ^ 2 := by
      rw [← map_pow, Ideal.span_singleton_pow, e, norm_nat, hrank]
    exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) h2
  obtain ⟨w, hw, huq⟩ := placeOf y p hp hny
  have hund : ∀ w' : Pl K, (p : 𝓞 K) ∈ w'.asIdeal ↔ (p : 𝓞 k) ∈ (w'.under (𝓞 k)).asIdeal := fun w' => by
    rw [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, map_natCast]
  have hyw : y ∈ w.asIdeal := by rw [hw]; exact Ideal.mem_span_singleton_self y
  refine ⟨K, inferInstance, hNF, inferInstance, w, p, δ, hunr, hdeg, hp, hsq, hns, hpv, hnv, fun w' => ⟨fun h => ?_, fun h => ?_⟩, by rw [hw, hny]⟩
  · refine huq w' (w'.isPrime.mem_of_pow_mem 2 ?_)
    rw [e, hund, h]; exact (hpv v).2 rfl
  · rw [h]
    refine (hpv _).1 ((hund w).1 ?_)
    rw [← e]; exact w.asIdeal.pow_mem_of_mem hyw 2 (by norm_num)

end GeneralLinearForms.Proofs₂.ExponentBoundQuadraticField
