import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GraphClassStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.BoundedUnramified
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Charts.Places

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open scoped Pointwise
section
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω} (g : isRationalPlace k W) (D : Derivation k Ω Ω) {u : Ω}
include g
theorem valuation_aeval_le_one₂ (c : W.valuation u < 1) (q : k[X]) : W.valuation (aeval u q) ≤ 1 :=
  (W.valuation_le_one_iff _).2 (mem_valuationSubring_of_mem_adjoin_singleton g.hk ((W.valuation_le_one_iff _).1 c.le) (aeval_mem_adjoin_singleton k u))
theorem valuation_derivation_le₂ (c : W.valuation u < 1) {r : Ω} (m : r ∈ Algebra.adjoin k {u}) : W.valuation r ≤ 1 ∧ W.valuation (D r) ≤ W.valuation (D u) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m
  obtain ⟨q, rfl⟩ := m
  refine ⟨valuation_aeval_le_one₂ g c q, ?_⟩
  change W.valuation (D (aeval u q)) ≤ _
  rw [Derivation.map_aeval, smul_eq_mul, map_mul]
  exact mul_le_of_le_one_left' (valuation_aeval_le_one₂ g c _)
theorem valuation_derivation_le_pow (c : W.valuation u < 1) (n : ℕ) : ∀ r ∈ Algebra.adjoin k {u}, W.valuation r ≤ W.valuation u ^ (n + 1) → u ≠ 0 → W.valuation (D r) ≤ W.valuation u ^ n * W.valuation (D u) := by
  induction n with
  | zero => exact fun r m _ _ => by simpa using (valuation_derivation_le₂ g D c m).2
  | succ n ih =>
    intro r m l o
    have vp : 0 < W.valuation u := (Valuation.pos_iff _).2 o
    rw [Algebra.adjoin_singleton_eq_range_aeval] at m
    obtain ⟨q, rfl⟩ := m
    change W.valuation (aeval u q) ≤ _ at l
    change W.valuation (D (aeval u q)) ≤ _
    have e : aeval u q = u * aeval u q.divX + algebraMap k Ω (q.coeff 0) := by
      conv_lhs => rw [← X_mul_divX_add q]
      rw [map_add, map_mul, aeval_X, aeval_C]
    have z : q.coeff 0 = 0 := by
      by_contra h
      have : W.valuation (aeval u q - u * aeval u q.divX) < 1 := W.valuation.map_sub_lt (l.trans_lt (pow_lt_one₀ zero_le c (by omega)))
        (by rw [map_mul]; exact (mul_le_of_le_one_right' (valuation_aeval_le_one₂ g c _)).trans_lt c)
      rw [e, add_sub_cancel_left, valuation_algebraMap_eq_one_of_rationalPlace g h] at this
      exact this.false
    rw [z, map_zero, add_zero] at e
    rw [e, map_mul, pow_succ', mul_le_mul_iff_right₀ vp] at l
    rw [e, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine W.valuation.map_add_le ?_ ?_ <;> rw [map_mul]
    · rw [pow_succ', mul_assoc]; exact mul_le_mul_right (ih _ (aeval_mem_adjoin_singleton k u) l o) _
    · exact mul_le_mul_left l _
theorem valuation_derivation_aeval_sub_le₂ (c : W.valuation u < 1) {x y : Ω} (hx : x ∈ W) (hy : y ∈ W) (P : (Algebra.adjoin k {u})[X]) : W.valuation (aeval x P - aeval y P) ≤ W.valuation (x - y) ∧
    W.valuation (D (aeval x P) - aeval x (derivative P) * D x - (D (aeval y P) - aeval y (derivative P) * D y)) ≤ W.valuation (x - y) * W.valuation (D u) := by
  induction P using Polynomial.induction_on' with
  | add a b ha hb =>
    simp only [map_add]
    exact ⟨by convert W.valuation.map_add_le ha.1 hb.1 using 2; ring, by convert W.valuation.map_add_le ha.2 hb.2 using 2; ring⟩
  | monomial n a =>
    have e : W.valuation (x ^ n - y ^ n) ≤ W.valuation (x - y) := by
      rw [← geom_sum₂_mul, map_mul]
      exact mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (sum_mem fun i _ => mul_mem (pow_mem hx _) (pow_mem hy _)))
    have d := valuation_derivation_le₂ g D c a.2
    have f : ∀ x : Ω, D (aeval x (monomial n a)) - aeval x (derivative (monomial n a)) * D x = x ^ n * D a := fun x => by
      simp [derivative_monomial, aeval_monomial, Derivation.leibniz_pow]; ring
    rw [f, f, ← sub_mul, aeval_monomial, aeval_monomial, ← mul_sub, map_mul, map_mul]
    exact ⟨(mul_le_of_le_one_left' d.1).trans e, mul_le_mul' e d.2⟩
variable {L : IntermediateField k Ω} (h : isUniformizerOn L W u)
include h
theorem exists_adjoin_approx_valuation_pow (n : ℕ) : ∀ x ∈ L, x ∈ W → ∃ q ∈ Algebra.adjoin k {u}, W.valuation (x - q) ≤ W.valuation u ^ n := by
  obtain ⟨a, b, c, d⟩ := h
  induction n with
  | zero => exact fun x _ m => ⟨0, zero_mem _, by simpa using m⟩
  | succ n ih =>
    intro x o m
    obtain ⟨z, hz⟩ := g.hr x m
    have w := sub_mem o (L.algebraMap_mem z)
    obtain ⟨q, i, l⟩ := ih _ (div_mem w a) ((W.valuation_le_one_iff _).1 (by rw [map_div₀]; exact div_le_one_of_le₀ (d _ w hz) zero_le))
    refine ⟨algebraMap k Ω z + u * q, add_mem (algebraMap_mem _ z) (mul_mem (Algebra.self_mem_adjoin_singleton k u) i), ?_⟩
    rw [pow_succ', show x - (algebraMap k Ω z + u * q) = u * ((x - algebraMap k Ω z) / u - q) by field_simp; ring, map_mul]
    exact mul_le_mul_right l _
omit g in
theorem exists_valuation_eq_pow_of_pow_le (n : ℕ) : ∀ x ∈ L, x ∈ W → W.valuation u ^ n ≤ W.valuation x → ∃ m : ℕ, W.valuation x = W.valuation u ^ m := by
  obtain ⟨a, b, c, d⟩ := h
  have vp : 0 < W.valuation u := (Valuation.pos_iff _).2 b
  induction n with
  | zero => exact fun x _ m l => ⟨0, le_antisymm (by simpa using m) l⟩
  | succ n ih =>
    intro x o m l
    rcases ((W.valuation_le_one_iff _).2 m).eq_or_lt with e | e
    · exact ⟨0, by simpa using e⟩
    obtain ⟨j, f⟩ := ih _ (div_mem o a) ((W.valuation_le_one_iff _).1 (by rw [map_div₀]; exact div_le_one_of_le₀ (d _ o e) zero_le))
      (by rwa [map_div₀, le_div_iff₀ vp, ← pow_succ])
    exact ⟨j + 1, by rwa [map_div₀, div_eq_iff vp.ne', ← pow_succ] at f⟩
variable [CharZero Ω]
theorem valuation_derivation_le_uniformizer {x : Ω} (o : x ∈ L) (m : x ∈ W) : W.valuation (D x) ≤ W.valuation (D u) := by
  have vp : 0 < W.valuation u := (Valuation.pos_iff _).2 h.2.1
  have c := h.2.2.1
  obtain ⟨P, z, n⟩ := exists_aeval_eq_zero_and_aeval_derivative_ne_zero (g.ha u h.2.1 c x)
  obtain ⟨j, l⟩ := exists_valuation_pow_le_of_isRationalPlace g h.2.1 c n
  obtain ⟨q, i, a⟩ := exists_adjoin_approx_valuation_pow g h (j + 1) x o m
  have d := valuation_derivation_le₂ g D c i
  have qm := (W.valuation_le_one_iff _).1 d.1
  have a' : W.valuation (x - q) ≤ W.valuation (aeval x (derivative P)) := (a.trans (pow_le_pow_right_of_le_one' c.le j.le_succ)).trans l
  obtain ⟨e1, e2⟩ := valuation_derivation_aeval_sub_le₂ g D c m qm P
  have e3 := (valuation_derivation_aeval_sub_le₂ g D c m qm (derivative P)).1
  rw [z, zero_sub, Valuation.map_neg] at e1
  have r : aeval q P ∈ Algebra.adjoin k {u} := by
    have := aeval_algebraMap_apply Ω (⟨q, i⟩ : Algebra.adjoin k {u}) P
    exact (this : aeval q P = _) ▸ Subtype.property _
  have e4 := valuation_derivation_le_pow g D c j _ r (e1.trans a) h.2.1
  have e5 : W.valuation (aeval q (derivative P)) ≤ W.valuation (aeval x (derivative P)) := by
    simpa using W.valuation.map_sub_le le_rfl (e3.trans a')
  rw [← mul_le_mul_iff_right₀ ((Valuation.pos_iff W.valuation).2 n), ← map_mul]
  have := W.valuation.map_sub_le (W.valuation.map_sub_le ((W.valuation.map_mul _ (D q)).le.trans (mul_le_mul' e5 d.2)) (e4.trans (mul_le_mul_left l _))) (e2.trans (mul_le_mul_left a' _))
  convert this using 2
  rw [z, map_zero]; ring
theorem valuation_logDeriv_eq_of_lt_one {w : Ω} (o : w ∈ L) (n : w ≠ 0) (l : W.valuation w < 1) (d0 : D u ≠ 0) : W.valuation w * W.valuation (D u) = W.valuation u * W.valuation (D w) := by
  have vp : 0 < W.valuation u := (Valuation.pos_iff _).2 h.2.1
  have b := h.2.1
  obtain ⟨j, e⟩ := exists_valuation_pow_le_of_isRationalPlace g b h.2.2.1 n
  obtain ⟨m, e⟩ := exists_valuation_eq_pow_of_pow_le h j w o ((W.valuation_le_one_iff _).1 l.le) e
  have m0 : m ≠ 0 := by rintro rfl; simp [e] at l
  have ve : W.valuation (w / u ^ m) = 1 := by rw [map_div₀, map_pow, e, div_self (pow_pos vp m).ne']
  have d := valuation_derivation_le_uniformizer g D h (div_mem o (pow_mem h.1 m)) ((W.valuation_le_one_iff _).1 ve.le)
  generalize hε : w / u ^ m = ε at ve d
  obtain rfl : w = u ^ m * ε := by rw [← hε]; field_simp
  have : CharZero k := (algebraMap k Ω).charZero
  have vm : W.valuation (m : Ω) = 1 := by simpa using valuation_algebraMap_eq_one_of_rationalPlace g (a := (m : k)) (Nat.cast_ne_zero.2 m0)
  have f : u * D (u ^ m * ε) = u ^ m * (m * ε * D u + u * D ε) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0
    simp [Derivation.leibniz_pow]; ring
  rw [← map_mul _ u, f, e, map_mul, map_pow, W.valuation.map_add_eq_of_lt_left, map_mul, map_mul, vm, ve, one_mul, one_mul]
  rw [map_mul, map_mul, map_mul, vm, ve, one_mul, one_mul]
  exact (mul_le_mul_right d _).trans_lt (mul_lt_of_lt_one_left ((Valuation.pos_iff _).2 d0) h.2.2.1)
theorem logDeriv_simple_pole {w : Ω} (o : w ∈ L) (n : D w ≠ 0) (l : W.valuation w ≠ 1) : D u ≠ 0 ∧ W.valuation w * W.valuation (D u) = W.valuation u * W.valuation (D w) := by
  have w0 : w ≠ 0 := by rintro rfl; simp at n
  have wp : 0 < W.valuation w := (Valuation.pos_iff _).2 w0
  have e : D w⁻¹ = -(w⁻¹ ^ 2 * D w) := by simp [Derivation.leibniz_inv]
  have d0 : D u ≠ 0 := fun z => (W.mem_or_inv_mem w).elim (fun m => n (by simpa [z] using valuation_derivation_le_uniformizer g D h o m)) fun m => n (by simpa [z, e, w0] using valuation_derivation_le_uniformizer g D h (inv_mem o) m)
  refine ⟨d0, l.lt_or_gt.elim (fun l => valuation_logDeriv_eq_of_lt_one g D h o w0 l d0) fun l => ?_⟩
  have := valuation_logDeriv_eq_of_lt_one g D h (inv_mem o) (inv_ne_zero w0) (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ l) d0
  rw [e, Valuation.map_neg, map_mul, map_pow, map_inv₀] at this
  have w1 := wp.ne'
  field_simp at this
  rw [← this]
end
end ProPGrothendieck.PadicSimpsonCocycles
