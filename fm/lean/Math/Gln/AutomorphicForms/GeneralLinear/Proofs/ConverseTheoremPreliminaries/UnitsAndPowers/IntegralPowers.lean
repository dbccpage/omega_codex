import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.UnitsAndPowers.KummerExtensionTrivial

open NumberField IsDedekindDomain Filter RamanujanSelberg Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalGlobalPowers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Proofs₂.TowerIntegers

theorem loc {k : Type} [Field k] [NumberField k] (v : Pl k) (N : ℕ) (hN : 0 < N) (x0 : 𝓞 k) (a : k)
    (h : v.valuation k (a ^ N - (x0 : k)) < 1) : ∃ a0 : 𝓞 k, a0 ^ N - x0 ∈ v.asIdeal := by
  have hx : v.valuation k (x0 : k) ≤ 1 := v.valuation_le_one x0
  have h1 : v.valuation k (a ^ N) ≤ 1 := by
    have : a ^ N = (a ^ N - (x0 : k)) + x0 := by ring
    rw [this]
    exact (Valuation.map_add _ _ _).trans (max_le h.le hx)
  have ha : v.valuation k a ≤ 1 := by
    rw [map_pow] at h1
    exact (pow_le_one_iff hN.ne').1 h1
  obtain ⟨a0, ha0⟩ := v.exists_valuation_sub_lt_of_integer (K := k) ha 1
  rw [Units.val_one] at ha0
  have h0 : v.valuation k (algebraMap (𝓞 k) k a0) ≤ 1 := v.valuation_le_one a0
  have key : ∀ n : ℕ, v.valuation k ((algebraMap (𝓞 k) k a0) ^ n - a ^ n) < 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have : (algebraMap (𝓞 k) k a0) ^ (n + 1) - a ^ (n + 1)
          = algebraMap (𝓞 k) k a0 * ((algebraMap (𝓞 k) k a0) ^ n - a ^ n) + a ^ n * (algebraMap (𝓞 k) k a0 - a) := by ring
      rw [this]
      refine Valuation.map_add_lt _ ?_ ?_
      · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' h0) ih
      · rw [map_mul, map_pow]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one' ha n)) ha0
  refine ⟨a0, ?_⟩
  rw [← v.valuation_lt_one_iff_mem (K := k)]
  have : algebraMap (𝓞 k) k (a0 ^ N - x0) = ((algebraMap (𝓞 k) k a0) ^ N - a ^ N) + (a ^ N - (x0 : k)) := by
    rw [map_sub, map_pow]; ring
  change v.valuation k (algebraMap (𝓞 k) k (a0 ^ N - x0)) < 1
  rw [this]
  exact Valuation.map_add_lt _ (key N) h

section
variable {L M : Type} [Field L] [NumberField L] [Field M] [NumberField M] [Algebra L M]

theorem gen (hok : RankinSelbergIntegrals.St_ok0) (hcheb : PrimeOrderCharacters.St_cheb) (hup : NumberFieldPlaces.St_up) (hunr : NumberFieldPlaces.St_unr) (hq3 : NumberFieldPlaces.St_q3) (hgal : Hk.St_gal)
    [IsGalois L M] (N : ℕ) (hN : 0 < N) (ζ : L) (hζ : IsPrimitiveRoot ζ N) (x : 𝓞 L) (hx : x ≠ 0) (y : M)
    (hy : y ^ N = algebraMap L M (x : L))
    (hadj : Algebra.adjoin L ((X ^ N - C (x : L) : L[X]).rootSet M) = ⊤)
    (h : ∀ᶠ w : Pl L in cofinite, ∃ a : 𝓞 L, a ^ N - x ∈ w.asIdeal) : ∃ z : L, z ^ N = (x : L) := by
  have : NeZero N := ⟨hN.ne'⟩
  have hyi : IsIntegral ℤ y := by
    refine IsIntegral.of_pow hN ?_
    rw [hy]
    exact (RingOfIntegers.isIntegral_coe x).map (IsScalarTower.toAlgHom ℤ L M)
  set y0 : 𝓞 M := ⟨y, hyi⟩ with hy0
  have hxM : algebraMap L M (x : L) ≠ 0 := by
    rw [Ne, map_eq_zero]; exact fun hh => hx (RingOfIntegers.ext hh)
  have hyne : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hN.ne'] at hy; exact hxM hy.symm
  have hZ : IsPrimitiveRoot (algebraMap L M ζ) N := hζ.map_of_injective (algebraMap L M).injective
  have h1 : Module.finrank L M = 1 := by
    refine core hok hcheb hup hunr hq3 hgal N hN hζ.toInteger hζ.toInteger_isPrimitiveRoot x y0 ?_ ?_ ?_ h
    · exact fun hh => hyne (congrArg (fun t : 𝓞 M => (t : M)) hh)
    · apply RingOfIntegers.ext
      rw [coe_algebraMap, ← hy]; rfl
    · intro σ hσ
      have hσy : σ y = y := congrArg (fun t : 𝓞 M => (t : M)) hσ
      have : (σ : M →ₐ[L] M) = AlgHom.id L M := by
        refine AlgHom.ext_of_adjoin_eq_top hadj fun r hr => ?_
        rw [mem_rootSet] at hr
        have hr2 : r ^ N = algebraMap L M (x : L) := by
          have := hr.2
          simpa [sub_eq_zero] using this
        have hr3 : r ^ N - y ^ N ∈ (⊥ : Ideal M) := by rw [hr2, hy, sub_self]; exact zero_mem _
        obtain ⟨j, -, hj⟩ := root_eq hN hZ Ideal.isPrime_bot hr3
        rw [Ideal.mem_bot, sub_eq_zero] at hj
        simp [hj, hσy]
      ext t
      exact DFunLike.congr_fun this t
  have h2 : y ∈ (⊥ : Subalgebra L M) := by
    rw [Subalgebra.bot_eq_top_of_finrank_eq_one h1]; exact Algebra.mem_top
  obtain ⟨z, rfl⟩ := Algebra.mem_bot.1 h2
  refine ⟨z, (algebraMap L M).injective ?_⟩
  rw [map_pow, hy]
end

theorem int_self (hok : RankinSelbergIntegrals.St_ok0) (hcheb : PrimeOrderCharacters.St_cheb) (hup : NumberFieldPlaces.St_up) (hunr : NumberFieldPlaces.St_unr) (hq3 : NumberFieldPlaces.St_q3) (hgal : Hk.St_gal)
    {L : Type} [Field L] [NumberField L] (N : ℕ) (hN : 0 < N) (ζ : L) (hζ : IsPrimitiveRoot ζ N) (x : 𝓞 L)
    (h : ∀ᶠ w : Pl L in cofinite, ∃ a : 𝓞 L, a ^ N - x ∈ w.asIdeal) : ∃ z : L, z ^ N = (x : L) := by
  by_cases hx : x = 0
  · exact ⟨0, by rw [hx, zero_pow hN.ne']; rfl⟩
  set f : L[X] := X ^ N - C (x : L) with hf
  have : NumberField f.SplittingField := NumberField.of_module_finite L _
  have : IsGalois L f.SplittingField := {}
  have hdeg : (f.map (algebraMap L f.SplittingField)).degree ≠ 0 := by
    rw [degree_map, hf, degree_X_pow_sub_C hN]
    exact_mod_cast hN.ne'
  obtain ⟨y, hy⟩ := (SplittingField.splits f).exists_eval_eq_zero hdeg
  refine gen hok hcheb hup hunr hq3 hgal (M := f.SplittingField) N hN ζ hζ x hx y ?_ (SplittingField.adjoin_rootSet f) h
  simpa [hf, sub_eq_zero] using hy

end GeneralLinearForms.Proofs₂.LocalGlobalPowers
