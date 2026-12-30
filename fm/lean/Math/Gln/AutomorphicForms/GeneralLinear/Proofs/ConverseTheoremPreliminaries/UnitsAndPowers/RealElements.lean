import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.IdeleClassCharacters

namespace GeneralLinearForms.Proofs₂.CyclotomicPowerDescent
open NumberField Polynomial

theorem minpoly_inv_eq {k K : Type} [Field k] [NumberField k] [IsTotallyReal k] [Field K]
    [NumberField K] [Algebra k K] {N : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ N) (hN : 0 < N) :
    minpoly k ζ⁻¹ = minpoly k ζ := by
  have hint : IsIntegral k ζ := Algebra.IsIntegral.isIntegral ζ
  symm
  refine minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) ?_ (minpoly.monic hint)
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  let σ : K →+* ℂ := w.embedding
  have hc : (starRingEnd ℂ).comp (σ.comp (algebraMap k K)) = σ.comp (algebraMap k K) := by
    have h := ComplexEmbedding.isReal_iff.mp
      (IsTotallyReal.complexEmbedding_isReal (σ.comp (algebraMap k K)))
    ext a
    exact congrArg (fun f : k →+* ℂ => f a) h
  have hσζ : ‖σ ζ‖ = 1 := by
    have h1 : (σ ζ) ^ N = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
    exact Complex.norm_eq_one_of_pow_eq_one h1 hN.ne'
  apply σ.injective
  rw [map_zero, aeval_def, hom_eval₂, map_inv₀, Complex.inv_eq_conj hσζ, ← hc, ← hom_eval₂,
    ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero, map_zero]

theorem exists_conj {k K : Type} [Field k] [NumberField k] [IsTotallyReal k] [Field K]
    [NumberField K] [Algebra k K] [IsGalois k K] {N : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ N)
    (hN : 0 < N) : ∃ c : K ≃ₐ[k] K, ∀ η : K, η ^ N = 1 → c η = η⁻¹ := by
  obtain ⟨c, hc⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := k) K).mp (minpoly_inv_eq hζ hN)
  refine ⟨c, fun η hη => ?_⟩
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hη
  have hc' : c • ζ = ζ⁻¹ := hc
  rw [map_pow, ← AlgEquiv.smul_def, hc', inv_pow]

theorem real_aux (k K : Type) [Field k] [NumberField k] [IsTotallyReal k] [Field K]
    [NumberField K] [Algebra k K] (N : ℕ) [IsCyclotomicExtension {N} k K] (x : k) (y : K)
    (hN : 0 < N) (hy : y ^ N = algebraMap k K x) : ∃ z : k, z ^ N = x ^ 2 := by
  have : NeZero N := ⟨hN.ne'⟩
  have hζ := IsCyclotomicExtension.zeta_spec N k K
  have := IsCyclotomicExtension.isAbelianGalois {N} k K
  have : FiniteDimensional k K := IsCyclotomicExtension.finiteDimensional {N} k K
  obtain ⟨c, hc⟩ := exists_conj (k := k) hζ hN
  by_cases hy0 : y = 0
  · refine ⟨0, ?_⟩
    subst hy0
    rw [zero_pow hN.ne'] at hy
    have hx : x = 0 := (algebraMap k K).injective (by rw [← hy, map_zero])
    simp [hx, hN.ne']
  have hfix : ∀ σ : K ≃ₐ[k] K, σ (y * c y) = y * c y := by
    intro σ
    have hcomm : σ * c = c * σ := isMulCommutative_iff.mp inferInstance σ c
    have hyN : y ^ N ≠ 0 := pow_ne_zero _ hy0
    have hη : (σ y / y) ^ N = 1 := by
      rw [div_pow, ← map_pow, hy, AlgEquiv.commutes, ← hy, div_self hyN]
    have hη0 : σ y / y ≠ 0 := by
      intro h; rw [h, zero_pow hN.ne'] at hη; exact zero_ne_one hη
    have hσy : σ y = (σ y / y) * y := (div_mul_cancel₀ _ hy0).symm
    have hcσ : σ (c y) = c (σ y) := by
      rw [← AlgEquiv.mul_apply, hcomm, AlgEquiv.mul_apply]
    have hs0 : σ y ≠ 0 := (map_ne_zero σ).mpr hy0
    rw [map_mul, hcσ, hσy, map_mul, hc _ hη]
    field_simp
  have hmem := (IsGalois.mem_bot_iff_fixed (y * c y)).mpr hfix
  obtain ⟨z, hz⟩ := IntermediateField.mem_bot.mp hmem
  refine ⟨z, (algebraMap k K).injective ?_⟩
  rw [map_pow, map_pow, hz, mul_pow, ← map_pow, hy, AlgEquiv.commutes, sq]

theorem main : GeneralLinearForms.ConverseTheoremPreliminaries.St_real := by
  intro k _ _ _ N x y hN hy
  exact real_aux k (CyclotomicField N k) N x y hN hy

end GeneralLinearForms.Proofs₂.CyclotomicPowerDescent
