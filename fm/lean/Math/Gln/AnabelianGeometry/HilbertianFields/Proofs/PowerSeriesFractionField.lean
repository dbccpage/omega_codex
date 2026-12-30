import Gln.AnabelianGeometry.HilbertianFields.RootlessEquivalenceStatement
set_option autoImplicit false

theorem HilbertianFields.HilbertianProofs.hilbertianPowerSeries_of_twoGeneratedIdeals (hN : HilbertianFields.HilbertianOfRootlessHilbertian) (hK : HilbertianFields.RootlessHilbertianOfTwoGeneratedIdeals) (hA : HilbertianFields.AdicAbsoluteValueExists) (hP : HilbertianFields.PowerSeriesValuationRingIntegrallyClosed) : HilbertianFields.HilbertianPowerSeries := by
  intro A _ _ v h1 h0 ⟨π, hπ0, hπ1⟩
  have hS : nonZeroDivisors A ≤ v.supp.primeCompl := fun a ha => h0 a (nonZeroDivisors.ne_zero ha)
  obtain ⟨w, hw⟩ : ∃ w : Valuation (FractionRing A) NNReal, ∀ a, w (algebraMap A (FractionRing A) a) = v a :=
    ⟨v.extendToLocalization hS (FractionRing A), fun a =>
      Valuation.extendToLocalization_apply_map_apply v hS (FractionRing A) a⟩
  obtain ⟨φ, hφ, hv⟩ : ∃ φ : A →+* w.integer, Function.Injective φ ∧ ∀ a, w (φ a) = v a :=
    ⟨(algebraMap A (FractionRing A)).codRestrict w.integer fun a => by
      rw [Valuation.mem_integer_iff, hw]; exact h1 a,
      fun a b h => IsFractionRing.injective A (FractionRing A) (congrArg Subtype.val h), hw⟩
  have := hP _ w
  obtain ⟨u, hu1, hu2, hu3⟩ := hA (PowerSeries w.integer) PowerSeries.X PowerSeries.X_prime fun z hz =>
    PowerSeries.ext fun n => by
      rw [PowerSeries.X_pow_dvd_iff.1 (hz (n + 1)) n (Nat.lt_succ_self n), map_zero]
  refine hN _ (hK (PowerSeries A) (PowerSeries w.integer) _ Unit (PowerSeries.map φ) (fun _ => u) PowerSeries.X
    (PowerSeries.map_injective φ hφ) PowerSeries.X_ne_zero ?_ ?_ ?_)
  · intro _
    rw [PowerSeries.map_X]; exact hu1
  · intro z n
    rw [PowerSeries.map_X, hu2]
    exact ⟨fun h _ => h, fun h => h ()⟩
  · intro c hc
    obtain ⟨k, hk⟩ : ∃ k, PowerSeries.coeff k c ≠ 0 := by
      by_contra hn
      exact hc (PowerSeries.ext fun k => by
        rw [map_zero]; by_contra h; exact hn ⟨k, h⟩)
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 (h0 _ hk)) (lt_of_le_of_ne (h1 π) hπ1)
    refine ⟨k + 1, PowerSeries.C (π ^ m), fun _ => hu3 _ ?_, ?_⟩
    · rw [PowerSeries.map_C, PowerSeries.X_dvd_iff, PowerSeries.constantCoeff_C, map_eq_zero_iff φ hφ]
      exact pow_ne_zero _ hπ0
    · rw [PowerSeries.map_X, PowerSeries.map_C, Ideal.mem_span_pair]
      rintro ⟨p, q, e⟩
      have e1 := congrArg (PowerSeries.coeff k) e
      rw [map_add, PowerSeries.X_pow_dvd_iff.1 (dvd_mul_left _ p) k (Nat.lt_succ_self k), zero_add,
        PowerSeries.coeff_mul_C, PowerSeries.coeff_map] at e1
      have e2 : v (PowerSeries.coeff k c) ≤ v π ^ m := by
        rw [← hv, ← e1, Subring.coe_mul, map_mul, hv, map_pow]
        exact mul_le_of_le_one_left' (PowerSeries.coeff k q).2
      exact absurd hm (not_lt.2 e2)
