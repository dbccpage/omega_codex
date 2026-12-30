import Gln.ArtinConjecture.AllFieldsProofs.Adeles.IdeleCharacters.PrincipalPower
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Polynomial
open scoped Classical
namespace ArtinAllFieldsLemmas.HeckeWeightUniqueness
open ArtinAllFieldsProofs.Z ArtinAllFieldsLemmas.IdeleCharacterAlgebraicValues

variable {K : Type} [Field K] [NumberField K]

def intHom : (∀ v : FinitePlaceType K, LocalIntegersAt v) →* FiniteAdeles₆ K where
  toFun z := RestrictedProduct.structureMap (fun v : FinitePlaceType K => v.adicCompletion K)
    (fun v => v.adicCompletionIntegers K) Filter.cofinite z
  map_one' := by
    refine FiniteAdeleRing.ext _ fun v => ?_
    rfl
  map_mul' a b := by
    refine FiniteAdeleRing.ext _ fun v => ?_
    rfl

variable {p : ℕ} [Fact p.Prime]

theorem exists_near {n N : ℕ} (hN : N ≠ 0) (hn : n ≤ N) (c : 𝓞 K) :
    ∃ y : (FiniteAdeles₆ K)ˣ, (∀ w : FinitePlaceType K, (p : 𝓞 K) ∈ w.asIdeal →
      y.val w = algebraMap K (w.adicCompletion K) ((1 + (p : 𝓞 K) ^ N * c : 𝓞 K) : K)) ∧
      ∀ m ≤ N, Near (p := p) m y := by
  set x : 𝓞 K := 1 + (p : 𝓞 K) ^ N * c with hx
  have hv : ∀ w : FinitePlaceType K, (p : 𝓞 K) ∈ w.asIdeal →
      Valued.v (algebraMap K (w.adicCompletion K) (x : K)) = 1 := fun w hw => by
    rw [ArtinSoluble.Z.K.Ad.v_alg]
    refine le_antisymm (w.valuation_le_one x) (not_lt.1 fun h => ?_)
    have hm : x ∈ w.asIdeal := (w.valuation_lt_one_iff_mem (K := K) x).1 h
    have hp' : (p : 𝓞 K) ^ N * c ∈ w.asIdeal :=
      Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hw _ (Nat.pos_of_ne_zero hN))
    have h1 : (1 : 𝓞 K) ∈ w.asIdeal := by simpa [hx] using sub_mem hm hp'
    exact w.isPrime.one_notMem h1
  let z : ∀ v : FinitePlaceType K, LocalIntegersAt v := fun v => if h : (p : 𝓞 K) ∈ v.asIdeal then
    ⟨algebraMap K (v.adicCompletion K) (x : K), (hv v h).le⟩ else 1
  have hz : IsUnit z := by
    refine Pi.isUnit_iff.2 fun v => ?_
    by_cases h : (p : 𝓞 K) ∈ v.asIdeal
    · simp only [z, dif_pos h]
      exact HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.2 (hv v h)
    · simp only [z, dif_neg h]
      exact isUnit_one
  refine ⟨(hz.map (intHom (K := K))).unit, fun w hw => ?_, fun m hm w => ⟨fun hw => ?_, fun hw => ?_⟩⟩
  · show ((z w : LocalIntegersAt w) : w.adicCompletion K) = _
    simp [z, hw]
  · show Valued.v (((z w : LocalIntegersAt w) : w.adicCompletion K) - 1) ≤ _
    simp only [z, dif_pos hw]
    have e : algebraMap K (w.adicCompletion K) (x : K) - 1
        = algebraMap K (w.adicCompletion K) ((p : K) ^ N * (c : K)) := by
      simp [hx]
    have ep : (p : w.adicCompletion K) ^ m = algebraMap K (w.adicCompletion K) ((p : K) ^ m) := by
      simp
    rw [e, ep, ArtinSoluble.Z.K.Ad.v_alg, ArtinSoluble.Z.K.Ad.v_alg]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [pow_add, mul_assoc, map_mul]
    refine mul_le_of_le_one_right' ?_
    have := w.valuation_le_one (K := K) ((p : 𝓞 K) ^ j * c)
    simpa using this
  · show ((z w : LocalIntegersAt w) : w.adicCompletion K) = 1
    simp [z, hw]

theorem prod_eq {S : Set (FinitePlaceType K)} {χ : Gal K S →* ℂ_[p]ˣ} {ι : ℂ →+* ℂ_[p]} {k k' : (K →+* ℂ) → ℤ}
    (hk : IsAlg ι χ k) (hk' : IsAlg ι χ k') :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ c : 𝓞 K,
      (∀ σ : K →+* ℂ, σ ((1 + (p : 𝓞 K) ^ N * c : 𝓞 K) : K) ≠ 0) ∧
      ∏ σ, σ ((1 + (p : 𝓞 K) ^ N * c : 𝓞 K) : K) ^ k σ
        = ∏ σ, σ ((1 + (p : 𝓞 K) ^ N * c : 𝓞 K) : K) ^ k' σ := by
  obtain ⟨n, hn⟩ := hk
  obtain ⟨n', hn'⟩ := hk'
  refine ⟨max n n' + 1, Nat.succ_ne_zero _, fun c => ?_⟩
  obtain ⟨y, hy, hnear⟩ := exists_near (p := p) (K := K) (n := n) (N := max n n' + 1)
    (Nat.succ_ne_zero _) (by omega) c
  have he : ∀ σ : K →+* ℂ, ArtinSoluble.Z.K.padicEmb ι σ y.val
      = ι (σ ((1 + (p : 𝓞 K) ^ (max n n' + 1) * c : 𝓞 K) : K)) ∧ ArtinSoluble.Z.K.padicEmb ι σ y.val ≠ 0 := by
    intro σ
    obtain ⟨w, hw, -⟩ := ArtinSoluble.Z.K.Ad.existsUnique_induces ι σ
    obtain ⟨e, -, he, -, he'⟩ := ArtinSoluble.Z.K.Ad.padicEmb_spec hw
    refine ⟨?_, ?_⟩
    · rw [he', hy w ((ArtinSoluble.Z.K.Ad.exists_induces ι w).1 ⟨σ, hw⟩)]
      exact he _
    · rw [he']
      exact (((y.isUnit.map (ArtinSoluble.Z.K.Ad.ev w)).map e)).ne_zero
  refine ⟨fun σ h => (he σ).2 (by rw [(he σ).1, h, map_zero]), ι.injective ?_⟩
  have h1 := hn y (hnear n (by omega))
  have h2 := hn' y (hnear n' (by omega))
  rw [h1] at h2
  simpa only [map_prod, map_zpow₀, fun σ => (he σ).1] using h2

theorem exists_sep (K : Type) [Field K] [NumberField K] :
    ∃ b : 𝓞 K, (b : K) ≠ 0 ∧ Function.Injective fun σ : K →+* ℂ => σ (b : K) := by
  let B := Field.powerBasisOfFiniteOfSeparable ℚ K
  have hext : ∀ σ τ : K →+* ℂ, σ B.gen = τ B.gen → σ = τ := fun σ τ h => by
    have := B.algHom_ext (f := σ.toRatAlgHom) (g := τ.toRatAlgHom) h
    exact RingHom.ext fun a => AlgHom.congr_fun this a
  by_cases h0 : B.gen = 0
  · exact ⟨1, by simp, fun σ τ _ => hext σ τ (by rw [h0, map_zero, map_zero])⟩
  obtain ⟨d, hd, hint⟩ :=
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (Algebra.IsAlgebraic.isAlgebraic B.gen)).exists_integral_multiple
  refine ⟨⟨d • B.gen, hint⟩, smul_ne_zero hd h0, fun σ τ h => hext σ τ ?_⟩
  have h' : σ (d • B.gen) = τ (d • B.gen) := h
  rw [zsmul_eq_mul, map_mul, map_mul, map_intCast, map_intCast] at h'
  exact mul_left_cancel₀ (Int.cast_ne_zero.2 hd) h'

theorem weight_le {S : Set (FinitePlaceType K)} {χ : Gal K S →* ℂ_[p]ˣ} {ι : ℂ →+* ℂ_[p]} {k k' : (K →+* ℂ) → ℤ}
    (hk : IsAlg ι χ k) (hk' : IsAlg ι χ k') (σ₀ : K →+* ℂ) : k σ₀ ≤ k' σ₀ := by
  by_contra hlt
  obtain ⟨N, -, h⟩ := prod_eq hk hk'
  obtain ⟨b, hb0, hb⟩ := exists_sep K
  let a : (K →+* ℂ) → ℂ := fun σ => (p : ℂ) ^ N * σ (b : K)
  have hp0 : (p : ℂ) ^ N ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have ha0 : ∀ σ, a σ ≠ 0 := fun σ => mul_ne_zero hp0 ((map_ne_zero σ).2 hb0)
  let P : ℂ[X] := ∏ σ, (1 + C (a σ) * X) ^ (k σ - k' σ).toNat
  let Q : ℂ[X] := ∏ σ, (1 + C (a σ) * X) ^ (k' σ - k σ).toNat
  have hPQ : P = Q := by
    refine eq_of_infinite_eval_eq P Q ((Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono ?_)
    rintro _ ⟨t, rfl⟩
    obtain ⟨hne, he⟩ := h ((t : 𝓞 K) * b)
    have hv : ∀ σ : K →+* ℂ, σ ((1 + (p : 𝓞 K) ^ N * ((t : 𝓞 K) * b) : 𝓞 K) : K) = 1 + a σ * t := fun σ => by
      simp [a]
      ring
    simp only [hv] at he hne
    simp only [P, Q, Set.mem_setOf_eq, eval_prod, eval_pow, eval_add, eval_one, eval_mul, eval_C, eval_X]
    have e : ∀ σ, (1 + a σ * (t : ℂ)) ^ (k σ - k' σ).toNat * (1 + a σ * t) ^ k' σ
        = (1 + a σ * t) ^ (k' σ - k σ).toNat * (1 + a σ * t) ^ k σ := fun σ => by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hne σ), ← zpow_add₀ (hne σ)]
      congr 1
      omega
    have := Finset.prod_congr (s₁ := (Finset.univ : Finset (K →+* ℂ))) rfl fun σ _ => e σ
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← he] at this
    exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun σ _ => zpow_ne_zero _ (hne σ)) this
  have hP : P.eval (-(a σ₀)⁻¹) = 0 := by
    simp only [P, eval_prod, eval_pow, eval_add, eval_one, eval_mul, eval_C, eval_X]
    refine Finset.prod_eq_zero (Finset.mem_univ σ₀) ?_
    rw [mul_neg, mul_inv_cancel₀ (ha0 σ₀), add_neg_cancel, zero_pow (by omega)]
  rw [hPQ] at hP
  simp only [Q, eval_prod, eval_pow, eval_add, eval_one, eval_mul, eval_C, eval_X] at hP
  obtain ⟨τ, -, hτ⟩ := Finset.prod_eq_zero_iff.1 hP
  obtain ⟨h1, h2⟩ := pow_eq_zero_iff'.1 hτ
  rw [mul_neg, ← sub_eq_add_neg, sub_eq_zero, eq_comm, mul_inv_eq_one₀ (ha0 σ₀)] at h1
  have : τ = σ₀ := hb (mul_left_cancel₀ hp0 h1)
  subst this
  omega

end ArtinAllFieldsLemmas.HeckeWeightUniqueness
