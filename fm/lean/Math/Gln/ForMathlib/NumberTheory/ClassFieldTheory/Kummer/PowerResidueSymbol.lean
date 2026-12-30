import Gln.ForMathlib.NumberTheory.ClassFieldTheory.Density.SplitPrimes
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.Kummer.Extensions

noncomputable section
namespace ClassFieldTheory
open NumberField Filter AlgebraicNumberTheory
open scoped Classical IsMulCommutative

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem valuation_map_sub_pow_lt_one (w : NonzeroPrime L) (φ : L →+* L) (q : ℕ)
    (h : ∀ a : 𝓞 L, w.valuation L (φ a - (a : L) ^ q) < 1) (y : L) (hy : w.valuation L y ≤ 1) :
    w.valuation L (φ y - y ^ q) < 1 := by
  obtain ⟨a, b, hab⟩ := w.exists_primeCompl_mul_eq_of_integer y hy
  have hb : w.valuation L ((b : 𝓞 L) : L) = 1 := (w.valuation_eq_one_iff_notMem (K := L)).2 b.2
  have hb' : w.valuation L (φ ((b : 𝓞 L) : L)) = 1 := by
    have h1 := h b
    have h2 : w.valuation L (((b : 𝓞 L) : L) ^ q) = 1 := by rw [map_pow, hb, one_pow]
    rw [← h2] at h1 ⊢
    exact Valuation.map_eq_of_sub_lt _ h1
  have e : (φ y - y ^ q) * φ ((b : 𝓞 L) : L) =
      (φ a - (a : L) ^ q) - y ^ q * (φ ((b : 𝓞 L) : L) - ((b : 𝓞 L) : L) ^ q) := by
    have : (a : L) = y * ((b : 𝓞 L) : L) := hab.symm
    rw [this, map_mul]; ring
  have h3 : w.valuation L ((φ y - y ^ q) * φ ((b : 𝓞 L) : L)) < 1 := by
    rw [e]
    refine Valuation.map_sub_lt _ (h a) (valuation_mul_lt_one _ ?_ (h b))
    rw [map_pow]; exact pow_le_one₀ zero_le hy
  rwa [map_mul, hb', mul_one] at h3

theorem valuation_sub_pow_absNorm_lt_one (v : NonzeroPrime K) (y : K) (hy : v.valuation K y ≤ 1) : v.valuation K (y - y ^ Ideal.absNorm v.asIdeal) < 1 := by
  refine valuation_map_sub_pow_lt_one v (RingHom.id K) (Ideal.absNorm v.asIdeal) (fun a => ?_) y hy
  have : RingHom.id K a - (a : K) ^ Ideal.absNorm v.asIdeal = ((a - a ^ Ideal.absNorm v.asIdeal : 𝓞 K) : K) := by simp
  rw [this]
  refine (v.valuation_lt_one_iff_mem (K := K) _).2 ?_
  rw [← Ideal.Quotient.eq, map_pow, pow_absNorm_eq_self]

theorem IsFrobeniusAbove.exists_valuation_sub_pow_lt_one (v : NonzeroPrime K) (σ : Gal(L/K)) (h : IsFrobeniusAbove v σ) : ∃ w : NonzeroPrime L, w.under (𝓞 K) = v ∧
    ∀ y : L, w.valuation L y ≤ 1 → w.valuation L (σ y - y ^ Ideal.absNorm v.asIdeal) < 1 := by
  obtain ⟨w, hw, hf⟩ := h
  refine ⟨w, hw, valuation_map_sub_pow_lt_one w (σ : L →+* L) (Ideal.absNorm v.asIdeal) fun a => ?_⟩
  have h1 := hf a
  have hq : Nat.card (𝓞 K ⧸ w.asIdeal.under (𝓞 K)) = Ideal.absNorm v.asIdeal := by rw [← hw]; rfl
  rw [hq] at h1
  have h2 := (w.valuation_lt_one_iff_mem (K := L) _).2 h1
  convert h2 using 2
  simp only [map_sub, map_pow]
  rfl

theorem valuation_pow_absNorm_sub_one_lt_one (v : NonzeroPrime K) (y : K) (hy : v.valuation K y = 1) :
    v.valuation K (y ^ (Ideal.absNorm v.asIdeal - 1) - 1) < 1 := by
  have h1 := valuation_sub_pow_absNorm_lt_one v y hy.le
  have : y - y ^ Ideal.absNorm v.asIdeal = -(y * (y ^ (Ideal.absNorm v.asIdeal - 1) - 1)) := by
    obtain ⟨k, hk⟩ : ∃ k, Ideal.absNorm v.asIdeal = k + 1 := ⟨Ideal.absNorm v.asIdeal - 1, by have := HeightOneSpectrum.one_lt_absNorm v; omega⟩
    rw [hk]; simp; ring
  rwa [this, Valuation.map_neg, map_mul, hy, one_mul] at h1

theorem dvd_absNorm_sub_one (n : ℕ) (hn : 0 < n) (ζ : K) (hζ : IsPrimitiveRoot ζ n) (v : NonzeroPrime K)
    (hv : ¬ v.asIdeal ∣ Ideal.span {(n : 𝓞 K)}) : n ∣ Ideal.absNorm v.asIdeal - 1 := by
  refine (hζ.pow_eq_one_iff_dvd _).1 (eq_one_of_pow_eq_one_of_valuation_sub_lt (v.valuation K) hn (valuation_natCast_eq_one n v hv) ?_
    (valuation_pow_absNorm_sub_one_lt_one v ζ (valuation_eq_one_of_pow_eq_one _ hn hζ.pow_eq_one)))
  rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

theorem exists_powerResidueSymbol (n : ℕ) (hn : 0 < n) (ζ : K) (hζ : IsPrimitiveRoot ζ n) (v : NonzeroPrime K) :
    ∃ r : Kˣ →* rootsOfUnity n K, ¬ v.asIdeal ∣ Ideal.span {(n : 𝓞 K)} → ∀ x : Kˣ,
      v.valuation K (x : K) = 1 →
        v.valuation K ((x : K) ^ ((Ideal.absNorm v.asIdeal - 1) / n) - ((r x : Kˣ) : K)) < 1 := by
  by_cases hv : v.asIdeal ∣ Ideal.span {(n : 𝓞 K)}
  · exact ⟨1, fun h => absurd hv h⟩
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨u, hu, hu'⟩ := exists_unitPart_hom v
  have hd := dvd_absNorm_sub_one n hn ζ hζ v hv
  have key : ∀ x : Kˣ, ∃ η : rootsOfUnity n K,
      v.valuation K ((u x : K) ^ ((Ideal.absNorm v.asIdeal - 1) / n) - ((η : Kˣ) : K)) < 1 := by
    intro x
    obtain ⟨η, h1, h2⟩ := exists_pow_eq_one_valuation_sub_lt (v.valuation K) hn hζ (y := (u x : K) ^ ((Ideal.absNorm v.asIdeal - 1) / n)) (by
      rw [← pow_mul, Nat.div_mul_cancel hd]; exact valuation_pow_absNorm_sub_one_lt_one v _ (hu x))
    exact ⟨rootsOfUnity.mkOfPowEq η h1, h2⟩
  choose r hr using key
  have hp : ∀ η : rootsOfUnity n K, ((η : Kˣ) : K) ^ n = 1 := fun η => (mem_rootsOfUnity' _ _).1 η.2
  refine ⟨MonoidHom.mk' r fun x y => ?_, fun _ x hx => ?_⟩
  · apply Subtype.ext; apply Units.ext
    refine eq_of_pow_eq_one_of_valuation_sub_lt (v.valuation K) hn (valuation_natCast_eq_one n v hv) (hp _) (hp _) ?_
    have h1 := hr (x * y)
    set e := (Ideal.absNorm v.asIdeal - 1) / n
    have : ((r (x * y) : Kˣ) : K) - ((r x * r y : rootsOfUnity n K) : Kˣ) =
        ((u x : K) ^ e * ((u y : K) ^ e - (r y : Kˣ)) + (r y : Kˣ) * ((u x : K) ^ e - (r x : Kˣ)))
          - ((u (x * y) : K) ^ e - (r (x * y) : Kˣ)) := by
      simp only [map_mul, Units.val_mul, Subgroup.coe_mul]; ring
    rw [this]
    refine Valuation.map_sub_lt _ (Valuation.map_add_lt _ (valuation_mul_lt_one _ ?_ (hr y))
      (valuation_mul_lt_one _ (valuation_eq_one_of_pow_eq_one _ hn (hp _)).le (hr x))) h1
    rw [map_pow, hu, one_pow]
  · have := hr x
    rwa [hu' x hx] at this

theorem kummerCharacter_frobenius_eq_symbol (n : ℕ) (hn : 0 < n) (ζ : K) (hζ : IsPrimitiveRoot ζ n) (θ : L) (x : K)
    (h : θ ^ n = algebraMap K L x) (v : NonzeroPrime K) (hx : v.valuation K x = 1)
    (hv : ¬ v.asIdeal ∣ Ideal.span {(n : 𝓞 K)}) (σ : Gal(L/K)) (hσ : IsFrobeniusAbove v σ)
    (η η' : rootsOfUnity n K) (hη : σ θ = algebraMap K L ((η : Kˣ) : K) * θ)
    (hη' : v.valuation K (x ^ ((Ideal.absNorm v.asIdeal - 1) / n) - ((η' : Kˣ) : K)) < 1) : η = η' := by
  obtain ⟨w, hw, hf⟩ := IsFrobeniusAbove.exists_valuation_sub_pow_lt_one v σ hσ
  have hθ : w.valuation L θ = 1 := valuation_eq_one_of_pow_eq_algebraMap hn h (hw ▸ hx)
  have h1 := hf θ hθ.le
  have hq : Ideal.absNorm v.asIdeal = n * ((Ideal.absNorm v.asIdeal - 1) / n) + 1 := by
    rw [Nat.mul_div_cancel' (dvd_absNorm_sub_one n hn ζ hζ v hv)]
    have := HeightOneSpectrum.one_lt_absNorm v; omega
  set e := (Ideal.absNorm v.asIdeal - 1) / n
  have h2 : σ θ - θ ^ Ideal.absNorm v.asIdeal = algebraMap K L (((η : Kˣ) : K) - x ^ e) * θ := by
    rw [hη, hq, pow_succ, pow_mul, h, map_sub, map_pow]; ring
  rw [h2, map_mul, hθ, mul_one, valuation_algebraMap_eq_under_pow, hw] at h1
  have h3 : v.valuation K (((η : Kˣ) : K) - x ^ e) < 1 := by
    by_contra hc
    exact absurd h1 (not_lt.2 (one_le_pow₀ (not_lt.1 hc)))
  apply Subtype.ext; apply Units.ext
  refine eq_of_pow_eq_one_of_valuation_sub_lt (v.valuation K) hn (valuation_natCast_eq_one n v hv) ((mem_rootsOfUnity' _ _).1 η.2)
    ((mem_rootsOfUnity' _ _).1 η'.2) ?_
  have := Valuation.map_add_lt _ h3 hη'
  rwa [sub_add_sub_cancel] at this

theorem exists_powerResidue_character (n : ℕ) (hn : 0 < n) (ζ : K) (hζ : IsPrimitiveRoot ζ n) (ι : rootsOfUnity n K →* ℂˣ) (hι : Function.Injective ι) :
    ∃ c : Kˣ →* (NonzeroPrime K → ℂˣ), (∀ x v, c x v ^ n = 1 ) ∧
      (∀ x : Kˣ, (∀ᶠ v in cofinite, c x v = 1) → x ∈ nthPowers K n) ∧
      ∀ x : Kˣ, ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra K M) (_ : IsAbelianGalois K M)
        (θ : M) (ψ : Gal(M/K) →* ℂˣ), θ ^ n = algebraMap K M x ∧ IntermediateField.adjoin K {θ} = ⊤ ∧
        ∀ v : NonzeroPrime K, v.valuation K (x : K) = 1 → ¬ v.asIdeal ∣ Ideal.span {(n : 𝓞 K)} →
          ∀ σ : Gal(M/K), IsFrobeniusAbove v σ → ψ σ = c x v := by
  choose r hr using exists_powerResidueSymbol n hn ζ hζ
  refine ⟨MonoidHom.pi fun v => ι.comp (r v), fun x v => ?_, fun x hx => ?_, fun x => ?_⟩
  · have : r v x ^ n = 1 := Subtype.ext (r v x).2
    simp only [MonoidHom.pi_apply, MonoidHom.comp_apply]
    rw [← map_pow, this, map_one]
  · obtain ⟨M, _, _, _, _, θ, hθ, ht⟩ := exists_kummerExtension n hn ζ hζ x
    obtain ⟨ψ, hψ⟩ := exists_kummerCharacter n hn ζ hζ θ x hθ
    have hn0 : Ideal.span {(n : 𝓞 K)} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hn.ne'
    have hT := ((Filter.eventually_cofinite.1 hx).union (finite_setOf_valuation_ne_one (x : K) x.ne_zero)).union
      (Ideal.finite_factors hn0)
    have hk : ψ.ker = ⊤ := by
      rw [eq_top_iff, ← closure_isFrobeniusAbove_eq_top (L := M) _ hT, Subgroup.closure_le]
      rintro σ ⟨v, hv, hσ⟩
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, ne_eq] at hv
      obtain ⟨⟨h1, h2⟩, h3⟩ := hv
      have h4 := kummerCharacter_frobenius_eq_symbol n hn ζ hζ θ x hθ v h2 h3 σ hσ _ _ (hψ σ) (hr v h3 x h2)
      have h5 : r v x = 1 := hι (by rw [map_one]; exact h1)
      exact (MonoidHom.mem_ker).2 (h4.trans h5)
    have hfix : ∀ σ : Gal(M/K), σ θ = θ := by
      intro σ
      have : ψ σ = 1 := MonoidHom.mem_ker.1 (by rw [hk]; trivial)
      rw [hψ, this]; simp
    obtain ⟨y, hy⟩ := (IsGalois.mem_range_algebraMap_iff_fixed θ).2 hfix
    have hyx : y ^ n = x := (algebraMap K M).injective (by rw [map_pow, hy, hθ])
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [zero_pow hn.ne'] at hyx
      exact x.ne_zero hyx.symm
    exact ⟨Units.mk0 y hy0, Units.ext (by simpa using hyx)⟩
  · obtain ⟨M, _, _, _, _, θ, hθ, ht⟩ := exists_kummerExtension n hn ζ hζ x
    obtain ⟨ψ, hψ⟩ := exists_kummerCharacter n hn ζ hζ θ x hθ
    refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, θ, ι.comp ψ, hθ, ht,
      fun v h2 h3 σ hσ => ?_⟩
    exact congrArg ι (kummerCharacter_frobenius_eq_symbol n hn ζ hζ θ x hθ v h2 h3 σ hσ _ _ (hψ σ) (hr v h3 x h2))

end ClassFieldTheory
