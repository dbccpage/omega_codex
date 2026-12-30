import Gln.AnabelianGeometry.HilbertianFields.AbsoluteValueStatements
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs.PowerSeriesNormality
open PowerSeries

theorem almost_integral_translates_of_isIntegral {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
    (a b : A) (x : K) (ha : algebraMap A K a = algebraMap A K b * x) (h : IsIntegral A x) :
    ∃ d : A, d ≠ 0 ∧ ∀ (p : A) (n : ℕ), ∃ c : A, d * (a - b * p) ^ n = b ^ n * c := by
  have hinj : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  obtain ⟨d, hd, hI⟩ := FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors A) h.fg_adjoin_singleton
  refine ⟨d, nonZeroDivisors.ne_zero hd, fun p n => ?_⟩
  have hm : (x - algebraMap A K p) ^ n ∈ Algebra.adjoin A ({x} : Set K) :=
    pow_mem (sub_mem (Algebra.self_mem_adjoin_singleton A x) (Subalgebra.algebraMap_mem _ p)) n
  obtain ⟨c, hc⟩ := hI _ hm
  refine ⟨c, hinj ?_⟩
  rw [map_mul, map_mul, map_pow, map_pow, map_sub, map_mul, hc, ha, Algebra.smul_def, ← mul_sub, mul_pow]
  ring

theorem split {F : Type} [Field F] (D : F⟦X⟧) (hD : D ≠ 0) :
    ∃ (m : ℕ) (e : F⟦X⟧), D = X ^ m * e ∧ constantCoeff e ≠ 0 := by
  classical
  have hex : ∃ m, coeff m D ≠ 0 := by
    by_contra h
    push Not at h
    exact hD (PowerSeries.ext fun m => by simpa using h m)
  obtain ⟨e, he⟩ : (X : F⟦X⟧) ^ Nat.find hex ∣ D :=
    X_pow_dvd_iff.2 fun j hj => by simpa using Nat.find_min hex hj
  refine ⟨Nat.find hex, e, he, ?_⟩
  have h1 := Nat.find_spec hex
  have h2 := coeff_X_pow_mul e (Nat.find hex) 0
  rw [zero_add, ← he, coeff_zero_eq_constantCoeff_apply] at h2
  rw [← h2]; exact h1

theorem powerSeries_dvd_of_almost_integral {F : Type} [Field F] (a b d : F⟦X⟧) (hb : b ≠ 0) (hd : d ≠ 0)
    (h : ∀ n : ℕ, ∃ c, d * a ^ n = b ^ n * c) : b ∣ a := by
  rcases ValuationRing.dvd_total b a with h1 | ⟨u, hu⟩
  · exact h1
  by_cases hun : constantCoeff u = 0
  · exfalso
    have ha : a ≠ 0 := fun h0 => hb (by rw [hu, h0, zero_mul])
    obtain ⟨w, hw⟩ := X_dvd_iff.2 hun
    refine hd (PowerSeries.ext fun m => ?_)
    obtain ⟨c, hc⟩ := h (m + 1)
    have h2 : d = X ^ (m + 1) * (w ^ (m + 1) * c) := by
      refine mul_left_cancel₀ (pow_ne_zero (m + 1) ha) ?_
      rw [mul_comm _ d, hc, hu, hw]; ring
    have h3 := X_pow_dvd_iff.1 ⟨_, h2⟩ m (Nat.lt_succ_self m)
    simpa using h3
  · have hU : IsUnit u := isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 hun)
    rw [hu]
    exact hU.mul_right_dvd.2 dvd_rfl

theorem coeff_mem_integer_of_almost_integral {F : Type} [Field F] (v : Valuation F NNReal) (D f : F⟦X⟧) (hD : D ≠ 0)
    (h : ∀ (p : (v.integer)⟦X⟧) (n : ℕ), ∃ c : (v.integer)⟦X⟧,
      D * (f - PowerSeries.map v.integer.subtype p) ^ n = PowerSeries.map v.integer.subtype c) (k : ℕ) :
    coeff k f ∈ v.integer := by
  classical
  obtain ⟨m, e, he, he0⟩ := split D hD
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    let p : (v.integer)⟦X⟧ := PowerSeries.mk fun j => if hj : j < k then ⟨coeff j f, ih j hj⟩ else 0
    obtain ⟨g, hg⟩ : (X : F⟦X⟧) ^ k ∣ f - PowerSeries.map v.integer.subtype p :=
      X_pow_dvd_iff.2 fun j hj => by simp [p, hj]
    have hg0 : constantCoeff g = coeff k f := by
      have h2 := coeff_X_pow_mul g k 0
      rw [zero_add, ← hg, coeff_zero_eq_constantCoeff_apply] at h2
      rw [← h2]; simp [p]
    have hb : ∀ n : ℕ, v (constantCoeff e) * v (coeff k f) ^ n ≤ 1 := by
      intro n
      obtain ⟨c, hc⟩ := h p n
      have h1 : PowerSeries.map v.integer.subtype c = X ^ (m + k * n) * (e * g ^ n) := by
        rw [← hc, he, hg]; ring
      have h2 := coeff_X_pow_mul (e * g ^ n) (m + k * n) 0
      rw [zero_add, ← h1, coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, hg0, coeff_map] at h2
      have h3 : v (v.integer.subtype (coeff (m + k * n) c)) ≤ 1 := (coeff (m + k * n) c).2
      rwa [h2, map_mul, map_pow] at h3
    by_contra hk
    have hk1 : 1 < v (coeff k f) := lt_of_not_ge fun h1 => hk h1
    have hv : v (constantCoeff e) ≠ 0 := (map_ne_zero v).2 he0
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (v (constantCoeff e))⁻¹ hk1
    have h4 := mul_lt_mul_of_pos_left hn (pos_iff_ne_zero.2 hv)
    rw [mul_inv_cancel₀ hv] at h4
    exact absurd (hb n) (not_le.2 h4)

end HilbertianFields.HilbertianProofs.PowerSeriesNormality

open PowerSeries in
theorem HilbertianFields.HilbertianProofs.power_series_valuation_ring_integrally_closed : HilbertianFields.PowerSeriesValuationRingIntegrallyClosed := by
  intro F _ v
  refine (isIntegrallyClosed_iff (FractionRing (v.integer)⟦X⟧)).2 ?_
  intro x hx
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := (v.integer)⟦X⟧) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hb' : algebraMap (v.integer)⟦X⟧ (FractionRing (v.integer)⟦X⟧) b ≠ 0 :=
    fun h0 => hb0 (IsFractionRing.injective _ (FractionRing (v.integer)⟦X⟧) (by simpa using h0))
  obtain ⟨d, hd, hal⟩ := HilbertianFields.HilbertianProofs.PowerSeriesNormality.almost_integral_translates_of_isIntegral a b _ (mul_div_cancel₀ _ hb').symm hx
  set ι : (v.integer)⟦X⟧ →+* F⟦X⟧ := PowerSeries.map v.integer.subtype with hι
  have hinj : Function.Injective ι := PowerSeries.map_injective _ Subtype.val_injective
  have hb1 : ι b ≠ 0 := fun h0 => hb0 (hinj (by simpa using h0))
  have hd1 : ι d ≠ 0 := fun h0 => hd (hinj (by simpa using h0))
  obtain ⟨f, hf⟩ : ι b ∣ ι a := by
    refine HilbertianFields.HilbertianProofs.PowerSeriesNormality.powerSeries_dvd_of_almost_integral _ _ _ hb1 hd1 fun n => ?_
    obtain ⟨c, hc⟩ := hal 0 n
    refine ⟨ι c, ?_⟩
    have := congrArg ι hc
    simpa using this
  have hmem : ∀ k, coeff k f ∈ v.integer := by
    refine HilbertianFields.HilbertianProofs.PowerSeriesNormality.coeff_mem_integer_of_almost_integral v (ι d) f hd1 fun p n => ?_
    obtain ⟨c, hc⟩ := hal p n
    refine ⟨c, mul_left_cancel₀ (pow_ne_zero n hb1) ?_⟩
    have := congrArg ι hc
    rw [map_mul, map_mul, map_pow, map_pow, map_sub, map_mul, hf, ← mul_sub, mul_pow] at this
    rw [← hι, ← this]; ring
  let q : (v.integer)⟦X⟧ := PowerSeries.mk fun j => ⟨coeff j f, hmem j⟩
  have hq : ι q = f := PowerSeries.ext fun j => by simp [hι, q]
  have hab : a = b * q := hinj (by rw [map_mul, hq, hf])
  refine ⟨q, ?_⟩
  rw [hab, map_mul, mul_div_cancel_left₀ _ hb']
