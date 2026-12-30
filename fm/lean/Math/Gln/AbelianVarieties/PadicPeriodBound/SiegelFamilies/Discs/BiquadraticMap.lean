import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaSeries.ClassicalProperties

namespace MumfordTateTateForms.LG.LevelRing.C
variable {S ι : Type} [CommRing S] [Fintype ι]

def bq (C : ι → ι × ι × ι × ι → S) (u v : ι → S) (i : ι) : S := ∑ s, C i s * (u s.1 * u s.2.1 * (v s.2.2.1 * v s.2.2.2))

theorem biquadratic_smul (C : ι → ι × ι × ι × ι → S) (a b : S) (u v : ι → S) (i) : bq C (a • u) (b • v) i = a ^ 2 * b ^ 2 * bq C u v i := by
  simp only [bq, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem biquadratic_add_sq_zero (C : ι → ι × ι × ι × ι → S) (c w : ι → S) (hw : ∀ a b, w a * w b = 0) (k : S) (i) :
    bq C (c + k • w) (c + w) i = k * (bq C (c + w) c i - bq C c c i) + bq C c (c + w) i := by
  simp only [bq, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
  refine Finset.sum_congr rfl fun ⟨p, q, s, t⟩ _ => ?_
  linear_combination (C i (p, q, s, t) * k) * ((k * (c s + w s) * (c t + w t) - c s * c t) * hw p q + c q * c t * hw p s + c q * (c s + w s) * hw p t +
    c p * c t * hw q s + c p * (c s + w s) * hw q t)

theorem biquadratic_mul_of_sq_zero (C : ι → ι × ι × ι × ι → S) (c w : ι → S) (hw : ∀ a b, w a * w b = 0) (i a) :
    bq C c (c + w) i * w a = bq C c c i * w a := by
  simp only [bq, Finset.sum_mul, Pi.add_apply]
  refine Finset.sum_congr rfl fun ⟨p, q, s, t⟩ _ => ?_
  linear_combination (C i (p, q, s, t) * c p * c q) * ((c s + w s) * hw t a + c t * hw s a)

theorem rigid (C : ι → ι × ι × ι × ι → S) (Y : ℤ → ι → S) (r t : ι → S) (l : ℕ) (hl : IsUnit (l : S)) (h0 : r ⬝ᵥ Y 0 = 1) (h1 : t ⬝ᵥ Y 1 = 1)
    (add : ∀ k k' i, Y (k + k') i * (r ⬝ᵥ Y (k - k')) = bq C (Y k) (Y k') i) (per : Y l = Y 0)
    (nil : ∀ i j i' j', (Y 1 i * Y 0 j - Y 1 j * Y 0 i) * (Y 1 i' * Y 0 j' - Y 1 j' * Y 0 i') = 0) (i j) : Y 1 i * Y 0 j - Y 1 j * Y 0 i = 0 := by
  set c := Y 0 with hc
  set μ := r ⬝ᵥ Y 1 with hμ
  let v : ι → S := Y 1 - μ • c
  have hv : ∀ i, v i = ∑ j, r j * (Y 1 i * c j - Y 1 j * c i) := fun i => by
    have : ∑ j, r j * (Y 1 i * c j - Y 1 j * c i) = Y 1 i * (r ⬝ᵥ c) - μ * c i := by
      simp only [hμ, dotProduct, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [this, h0]; simp [v]
  have vv : ∀ a b, v a * v b = 0 := fun a b => by
    rw [hv, hv, Finset.sum_mul_sum]
    exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by linear_combination r p * r q * nil a p b q
  have tv : (t ⬝ᵥ v) * (t ⬝ᵥ v) = 0 := by
    rw [dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by linear_combination t p * t q * vv p q
  have tv' : t ⬝ᵥ v = 1 - μ * (t ⬝ᵥ c) := by simp [v, h1]
  obtain ⟨ν, hν⟩ : ∃ ν, μ * ν = 1 := ⟨(t ⬝ᵥ c) * (1 + t ⬝ᵥ v), by linear_combination (1 + t ⬝ᵥ v) * tv' - tv⟩
  let w : ι → S := ν • v
  have ww : ∀ a b, w a * w b = 0 := fun a b => by simp only [w, Pi.smul_apply, smul_eq_mul]; linear_combination ν * ν * vv a b
  have rw0 : r ⬝ᵥ w = 0 := by simp [w, v, h0, ← hμ]
  have e1 : Y 1 = μ • (c + w) := by rw [smul_add, smul_smul, hν, one_smul]; simp [v]
  clear_value w
  have b0 : ∀ i, bq C c c i = c i := fun i => by simpa [← hc, h0] using (add 0 0 i).symm
  have b1 : ∀ i, bq C (c + w) c i = c i + w i := fun i => by
    have e := add 1 0 i
    have e2 := biquadratic_smul C μ 1 (c + w) c i
    rw [add_zero, sub_zero, ← hμ, ← hc, e1] at e
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, one_smul] at e e2
    linear_combination (-ν ^ 2) * e - ν ^ 2 * e2 + (c i + w i - bq C (c + w) c i) * (μ * ν + 1) * hν
  obtain ⟨ε, b2⟩ : ∃ ε, ∀ i, bq C c (c + w) i = ε * (c i + w i) := ⟨ν * (r ⬝ᵥ Y (0 - 1)), fun i => by
    have e := add 0 1 i
    have e2 := biquadratic_smul C 1 μ c (c + w) i
    rw [zero_add, ← hc, e1] at e
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, one_smul] at e e2
    linear_combination (-ν ^ 2) * e - ν ^ 2 * e2 + (ν * (r ⬝ᵥ Y (0 - 1)) * (c i + w i) - bq C c (c + w) i * (μ * ν + 1)) * hν⟩
  have dot : ∀ (x y : S) (p q : ι → S), (∀ i, x * p i = y * q i) → x * (r ⬝ᵥ p) = y * (r ⬝ᵥ q) := fun x y p q h => by
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by linear_combination r s * h s
  have εw : ∀ a, ε * w a = w a := fun a => by
    have := dot (ε * w a) (w a) c c fun i => by
      have := biquadratic_mul_of_sq_zero C c w ww i a
      rw [b2, b0] at this
      linear_combination this - ε * ww i a
    simpa [h0] using this
  have εu : IsUnit ε := by
    have e : ∀ i, (ε - 1) * bq C c (c + w) i = (ε - 1) * bq C c c i := fun i => by
      simp only [bq, Finset.mul_sum, Pi.add_apply]
      refine Finset.sum_congr rfl fun ⟨p, q, s, t⟩ _ => ?_
      linear_combination (C i (p, q, s, t) * c p * c q) * ((c s + w s) * εw t + c t * εw s)
    have := dot ((ε - 1) * ε) (ε - 1) c c fun i => by
      have := e i
      rw [b2, b0] at this
      linear_combination this - ε * εw i
    rw [h0] at this
    exact IsUnit.of_mul_eq_one (2 - ε) (by linear_combination (-1 : S) * this)
  have main : ∀ k : ℕ, ∃ a : S, IsUnit a ∧ Y k = a • (c + (k : S) • w) := fun k => by
    induction k using Nat.twoStepInduction with
    | zero => exact ⟨1, isUnit_one, by simp [hc]⟩
    | one => exact ⟨μ, IsUnit.of_mul_eq_one ν hν, by simpa using e1⟩
    | more k p q =>
      obtain ⟨a, ua, ha⟩ := p
      obtain ⟨b, ub, hb⟩ := q
      obtain ⟨a', ha'⟩ := ua.exists_right_inv
      refine ⟨a' * (b ^ 2 * μ ^ 2 * ε), (IsUnit.of_mul_eq_one a (by rw [mul_comm, ha'])).mul
        (((ub.pow 2).mul ((IsUnit.of_mul_eq_one ν hν).pow 2)).mul εu), funext fun i => ?_⟩
      have e := add ((k + 1 : ℕ) : ℤ) 1 i
      rw [show ((k + 1 : ℕ) : ℤ) + 1 = (k + 2 : ℕ) by omega, show ((k + 1 : ℕ) : ℤ) - 1 = k by omega, ha, hb, e1, biquadratic_smul, biquadratic_add_sq_zero _ _ _ ww, b0, b1, b2] at e
      simp only [dotProduct_smul, dotProduct_add, h0, rw0, smul_eq_mul, Pi.smul_apply, Pi.add_apply] at e ⊢
      generalize Y ((k + 2 : ℕ) : ℤ) i = z at e ⊢
      push_cast at e ⊢
      linear_combination a' * e - z * ha' - a' * b ^ 2 * μ ^ 2 * (k + 1) * εw i
  obtain ⟨a, -, ha⟩ := main l
  rw [per] at ha
  have a1 : a = 1 := by simpa [h0, rw0] using (congrArg (r ⬝ᵥ ·) ha).symm
  have w0 : ∀ i, w i = 0 := fun i => hl.mul_right_eq_zero.1 (by simpa [a1] using congrFun ha i)
  simp only [e1, Pi.smul_apply, smul_eq_mul, Pi.add_apply, w0]
  ring

theorem top_of {T κ : Type} [Finite κ] (φ : T → S →+* ℂ) (hφ : ∀ x, (∀ τ, φ τ x = 0) → x = 0) (f : κ → S) (nz : ∀ τ, ∃ i, φ τ (f i) ≠ 0)
    (h : ∀ i, f i ∈ Ideal.span (Set.range f) * Ideal.span (Set.range f)) : Ideal.span (Set.range f) = ⊤ := by
  obtain ⟨e, he, h0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul (Ideal.span (Set.range f)) (Ideal.span (Set.range f))
    (Submodule.fg_span (Set.finite_range f)) (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h i))
  have : e = 0 := hφ e fun τ => by
    obtain ⟨i, hi⟩ := nz τ
    have := congrArg (φ τ) (h0 (f i) (Ideal.subset_span ⟨i, rfl⟩))
    simpa [hi] using this
  rw [this, zero_sub, neg_mem_iff] at he
  exact (Ideal.eq_top_iff_one _).2 he

theorem apart {T : Type} (φ : T → S →+* ℂ) (hφ : ∀ x, (∀ τ, φ τ x = 0) → x = 0)
    (C : ι → ι × ι × ι × ι → S) (Y : ℤ → ι → S) (r : ι → S) (l : ℕ) (odd : Odd l) (hl : IsUnit (l : S)) (h0 : r ⬝ᵥ Y 0 = 1)
    (add : ∀ k k' i, Y (k + k') i * (r ⬝ᵥ Y (k - k')) = bq C (Y k) (Y k') i) (per : ∀ k j, Y (k + l * j) = Y k)
    (nz : ∀ τ, ∃ s : ι × ι, φ τ (Y 1 s.1 * Y 0 s.2 - Y 1 s.2 * Y 0 s.1) ≠ 0) :
    ∃ u : ι × ι → S, ∑ s, u s * (Y 1 s.1 * Y 0 s.2 - Y 1 s.2 * Y 0 s.1) = 1 := by
  have dbl : ∀ (J : Ideal S) k, (∀ i, Y k i ∈ J) → ∀ i, Y (k + k) i ∈ J * J := fun J k h i => by
    have e := add k k i
    rw [sub_self, h0, mul_one] at e
    rw [e]
    exact sum_mem fun s _ => Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul (J.mul_mem_left _ (h _)) (J.mul_mem_left _ (h _)))
  have pw : ∀ (e : ℕ) i, Y (2 ^ e) i ∈ Ideal.span (Set.range (Y 1)) := fun e => by
    induction e with
    | zero => exact fun i => Ideal.subset_span ⟨i, rfl⟩
    | succ e ih => rw [pow_succ, mul_two]; exact fun i => Ideal.mul_le_left (dbl _ _ ih i)
  obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.totient_pos.2 odd.pos).ne'
  obtain ⟨j, hj⟩ := (Nat.ModEq.pow_totient (Nat.coprime_two_left.2 odd)).dvd
  have t1 := top_of φ hφ (Y 1) (fun τ => by
    obtain ⟨s, hs⟩ := nz τ
    by_contra! z
    simp [z] at hs) fun i => by
      have := dbl _ _ (pw e) i
      rwa [← per (2 ^ e + 2 ^ e) j, ← hj, he, show (2 : ℤ) ^ e + 2 ^ e + (((1 : ℕ) : ℤ) - ((2 ^ e.succ : ℕ) : ℤ)) = 1 by push_cast; rw [pow_succ]; ring] at this
  obtain ⟨t, ht⟩ := Ideal.mem_span_range_iff_exists_fun.1 ((Ideal.eq_top_iff_one _).1 t1)
  refine Ideal.mem_span_range_iff_exists_fun.1 ((Ideal.eq_top_iff_one _).1 (top_of φ hφ _ nz fun s => ?_))
  set J := Ideal.span (Set.range fun s : ι × ι => Y 1 s.1 * Y 0 s.2 - Y 1 s.2 * Y 0 s.1)
  let π := Ideal.Quotient.mk (J * J)
  have := rigid (fun i s => π (C i s)) (fun k i => π (Y k i)) (fun i => π (r i)) (fun i => π (t i)) l (by simpa using hl.map π)
    (by simpa [dotProduct] using congrArg π h0) (by simpa [dotProduct] using congrArg π ht)
    (fun k k' i => by simpa [dotProduct, bq] using congrArg π (add k k' i)) (by have := per 0 1; simp only [zero_add, mul_one] at this; simp only [this])
    (fun i j i' j' => by
      simp only [← map_mul, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_mul (Ideal.subset_span ⟨(i, j), rfl⟩) (Ideal.subset_span ⟨(i', j'), rfl⟩))) s.1 s.2
  simp only [← map_mul, ← map_sub] at this
  exact Ideal.Quotient.eq_zero_iff_mem.1 this

end MumfordTateTateForms.LG.LevelRing.C
