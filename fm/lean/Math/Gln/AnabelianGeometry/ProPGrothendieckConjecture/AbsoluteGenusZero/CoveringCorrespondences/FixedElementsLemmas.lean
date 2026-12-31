import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.KummerFixedField

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open IntermediateField Polynomial
variable {K F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype ι] {u z : F} {n : ℕ} {c : ι → K} {a : ι → ℕ}

theorem valuation_pow_eq_at_infinity {V : ValuationSubring F} (h : IsPlaceTrivialOnConstants K V) (hu : 1 < V.valuation u)
    (hz : z ^ n = ∏ t, (u - algebraMap K F (c t)) ^ a t) : V.valuation z ^ n = V.valuation u ^ ∑ t, a t := by
  have := valuation_isTrivialOn_of_place h
  rw [← map_pow, hz, map_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun t _ => ?_
  have := valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X (v := V.valuation) u hu (X_sub_C_ne_zero (c t))
  rw [map_pow]
  congr 1
  simpa using this

theorem isRegularDifferential_of_const (hu : Transcendental K u) (hc : Function.Injective c) (hn : 0 < n) (ha : ∀ t, a t < n) (hs : n < ∑ t, a t)
    (hz : z ^ n = ∏ t, (u - algebraMap K F (c t)) ^ a t) (b : K) : IsRegularDifferential (Ω := K) u (algebraMap K F b / z) := by
  intro V h
  have hb : V.valuation (algebraMap K F b) ≤ 1 := (V.valuation_le_one_iff _).2 (h.2 _ (isAlgebraic_algebraMap b))
  have key : ∀ w, V.valuation w ^ n < V.valuation z ^ n → V.valuation (algebraMap K F b / z * w) < 1 := fun w hw => by
    have h1 := lt_of_pow_lt_pow_left₀ n zero_le hw
    rw [div_mul_eq_mul_div, map_div₀, div_lt_one₀ (zero_le.trans_lt h1), map_mul]
    exact (mul_le_of_le_one_left zero_le hb).trans_lt h1
  refine ⟨fun x hx => key _ ?_, fun hV => key _ ?_⟩
  · have h0 : 0 < V.valuation (u - algebraMap K F x) := by
      rw [zero_lt_iff, Valuation.ne_zero_iff, sub_ne_zero]
      exact fun e => hu (e ▸ isAlgebraic_algebraMap x)
    have h1 : ∀ t, c t ≠ x → V.valuation ((u - algebraMap K F (c t)) ^ a t) = 1 := fun t ht => by
      have := valuation_aeval_eq_one_of_eval_ne_zero₅ h hx (P := X - C (c t)) (by simpa [sub_eq_zero] using ht.symm)
      rw [map_pow, show V.valuation (u - algebraMap K F (c t)) = 1 by simpa using this, one_pow]
    rw [← map_pow _ z, hz, map_prod]
    by_cases hx' : ∃ t, c t = x
    · obtain ⟨t, rfl⟩ := hx'
      rw [Finset.prod_eq_single t (fun s _ hs => h1 s (hc.ne hs)) (by simp), map_pow]
      exact pow_lt_pow_right_of_lt_one₀ h0 hx (ha t)
    · rw [Finset.prod_eq_one fun s _ => h1 s fun e => hx' ⟨s, e⟩]
      exact pow_lt_one₀ zero_le hx hn.ne'
  · have h1 : 1 < V.valuation u := lt_of_not_ge fun e => hV ((V.valuation_le_one_iff _).1 e)
    rw [valuation_pow_eq_at_infinity h h1 hz]
    exact pow_lt_pow_right₀ h1 hs

theorem const_of_isRegularDifferential [IsAlgClosed K] (hu : Transcendental K u) (hn : 0 < n) (hs : ∑ t, a t ≤ 2 * n)
    (hz : z ^ n = ∏ t, (u - algebraMap K F (c t)) ^ a t) {f : F} (hg : f * z ∈ K⟮u⟯) (hf : IsRegularDifferential (Ω := K) u f) :
    ∃ b, f * z = algebraMap K F b := by
  classical
  obtain ⟨r, s, e⟩ := (mem_adjoin_simple_iff K _).1 hg
  have inj : ∀ P : K[X], P ≠ 0 → aeval u P ≠ 0 := fun P hP h => hu ⟨P, hP, h⟩
  by_cases s0 : s = 0
  · exact ⟨0, by simp [e, s0]⟩
  obtain ⟨P, Q, hPQ, Q0, e'⟩ : ∃ P Q : K[X], IsCoprime P Q ∧ Q ≠ 0 ∧ f * z * aeval u Q = aeval u P := by
    obtain ⟨P, Q, hr, hs', hg⟩ := extract_gcd r s
    have Q0 : Q ≠ 0 := fun h => s0 (by rw [hs', h, mul_zero])
    have G0 : gcd r s ≠ 0 := fun h => s0 (by rw [hs', h, zero_mul])
    refine ⟨P, Q, (gcd_isUnit_iff _ _).1 hg, Q0, ?_⟩
    generalize gcd r s = G at *
    rw [e, hr, hs', map_mul, map_mul]
    field_simp [inj _ Q0, inj _ G0]
  have hQ : Q.degree = 0 := by
    by_contra h
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root Q h
    have hP : P.eval x ≠ 0 := fun h => by
      obtain ⟨A, B, hAB⟩ := hPQ
      simpa [h, hx.eq_zero] using congrArg (eval x) hAB
    obtain ⟨V, hV, hv⟩ := exists_place_valuation_lt_one (K := K) (t := u - algebraMap K F x) fun h =>
      hu (by simpa using h.add (isAlgebraic_algebraMap x))
    have uV := mem_place_of_valuation_sub_lt_one₂ hV hv
    have hz1 : V.valuation z ≤ 1 := by
      refine (pow_le_one_iff_of_nonneg zero_le hn.ne').1 ?_
      rw [← map_pow, hz, V.valuation_le_one_iff]
      exact prod_mem fun t _ => pow_mem (sub_mem uV (hV.2 _ (isAlgebraic_algebraMap _))) _
    obtain ⟨Q', rfl⟩ := dvd_iff_isRoot.2 hx
    have h1 := valuation_aeval_eq_one_of_eval_ne_zero₅ hV hv hP
    have e2 : aeval u P = f * (u - algebraMap K F x) * (z * aeval u Q') := by
      rw [← e']; simp only [map_mul, map_sub, aeval_X, aeval_C]; ring
    rw [e2, map_mul, map_mul _ z] at h1
    exact (mul_lt_one_of_lt_of_le ((hf V hV).1 x hv)
      (mul_le_one' hz1 ((V.valuation_le_one_iff _).2 (aeval_mem_place₂ hV uV Q')))).ne h1
  obtain ⟨R, e2⟩ : ∃ R : K[X], f * z = aeval u R := by
    rw [eq_C_of_degree_eq_zero hQ] at e' Q0
    have : algebraMap K F (Q.coeff 0) ≠ 0 := by simpa using Q0
    refine ⟨P * C (Q.coeff 0)⁻¹, ?_⟩
    rw [map_mul, ← e']; simp only [aeval_C, map_inv₀]; field_simp
  by_cases hR : R.natDegree = 0
  · exact ⟨R.coeff 0, by rw [e2, eq_C_of_natDegree_eq_zero hR]; simp⟩
  exfalso
  obtain ⟨V, hV, hv⟩ := exists_place_valuation_lt_one (K := K) (t := u⁻¹) fun h => hu (by simpa using h.inv)
  have := valuation_isTrivialOn_of_place hV
  have u0 : 0 < V.valuation u := by
    rw [zero_lt_iff, Valuation.ne_zero_iff]
    exact fun e => hu (e ▸ isAlgebraic_zero)
  have h1 : 1 < V.valuation u := by rwa [map_inv₀, inv_lt_one₀ u0] at hv
  have h2 := (hf V hV).2 fun h => h1.not_ge ((V.valuation_le_one_iff _).2 h)
  have h3 : V.valuation z ≤ V.valuation u ^ 2 := by
    refine le_of_pow_le_pow_left₀ hn.ne' zero_le ?_
    rw [valuation_pow_eq_at_infinity hV h1 hz, ← pow_mul]
    exact pow_le_pow_right₀ h1.le hs
  have h4 := valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X (v := V.valuation) u h1
    (p := R) (fun h => hR (by simp [h]))
  have h5 : V.valuation u ^ 2 ≤ V.valuation (f * u) * V.valuation z := by
    rw [← map_mul, mul_right_comm, map_mul, e2, h4, ← pow_succ]
    exact pow_le_pow_right₀ h1.le (by omega)
  have h6 : V.valuation (f * u) * V.valuation u ^ 2 < V.valuation u ^ 2 := mul_lt_of_lt_one_left (pow_pos u0 2) h2
  exact (h5.trans (mul_le_mul_right h3 _)).not_gt h6
end ProPGrothendieck.AbsoluteGenusZero.N
