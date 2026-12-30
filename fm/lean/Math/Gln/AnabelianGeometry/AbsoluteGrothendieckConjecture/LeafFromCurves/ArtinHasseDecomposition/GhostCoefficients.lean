import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.ArtinHasseDecomposition.Coefficients

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open PowerSeries

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NontriviallyNormedField K]

theorem b5_shift (y : ℕ → K) (N : ℕ) :
    ∑ m ∈ Finset.range N, coeff N (b5_L p (y (m + 1)) (m + 1)) =
      ∑ m ∈ Finset.range (N + 1), if m = 0 then 0 else coeff N (b5_L p (y m) m) := by
  rw [Finset.sum_range_succ']
  simp

theorem b5_low (y : ℕ → K) (c : PowerSeries K) (n : ℕ) (hc : ∀ m < n, coeff m c = 0)
    (hf : ∀ N : ℕ, coeff N c = ∑ m ∈ Finset.range N, coeff N (b5_L p (y (m + 1)) (m + 1))) :
    ∀ m : ℕ, 1 ≤ m → m < n → y m = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm1 hmn
    have h := hf m
    rw [hc m hmn] at h
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, b5_L_lead _ (by omega)] at h
    · exact h.symm
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [ih (j + 1) (by omega) (by omega) (by omega), b5_L_zero (by omega), map_zero]

theorem b5_at [CharZero K] (y : ℕ → K) (c : PowerSeries K) (n : ℕ) (hn : 1 ≤ n) (hc : ∀ m < n, coeff m c = 0)
    (hf : ∀ N : ℕ, coeff N c = ∑ m ∈ Finset.range N, coeff N (b5_L p (y (m + 1)) (m + 1)))
    (i : ℕ) : (p : K) ^ i * coeff (n * p ^ i) c =
      ∑ l ∈ Finset.range (i + 1), (p : K) ^ l * y (n * p ^ l) ^ (p ^ (i - l)) := by
  have hz := b5_low y c n hc hf
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hpos : ∀ l : ℕ, n * p ^ l ≠ 0 := fun l =>
    Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp.out.ne_zero)
  have hinj : Set.InjOn (fun l : ℕ => n * p ^ l) (Finset.range (i + 1) : Set ℕ) := by
    intro a _ b _ h
    exact Nat.pow_right_injective hp.out.two_le (Nat.eq_of_mul_eq_mul_left (by omega) h)
  set F : ℕ → K := fun m => if m = 0 then 0 else coeff (n * p ^ i) (b5_L p (y m) m) with hF
  have hsum : ∑ m ∈ Finset.range (n * p ^ i + 1), F m =
      ∑ l ∈ Finset.range (i + 1), F (n * p ^ l) := by
    rw [← Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
    symm
    apply Finset.sum_subset
    · intro x hx
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hx
      rw [Finset.mem_range] at hl ⊢
      have := Nat.mul_le_mul_left n (Nat.pow_le_pow_right hp.out.pos (Nat.lt_succ_iff.1 hl))
      omega
    · intro m _ hmi
      simp only [hF]
      split_ifs with h0
      · rfl
      rcases lt_or_ge m n with hmn | hmn
      · rw [hz m (by omega) hmn, b5_L_zero h0, map_zero]
      rw [b5_L_coeff _ h0]
      split_ifs with h1 h2
      · exfalso
        obtain ⟨l, hl, rfl⟩ := b5_exps hn hmn h1 h2
        exact hmi (Finset.mem_image_of_mem _ hl)
      · rfl
      · rfl
  rw [hf, b5_shift, hsum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have hli : l ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
  simp only [hF]
  rw [if_neg (hpos l), b5_L_at hn hli,
    show (p : K) ^ i = (p : K) ^ l * (p : K) ^ (i - l) by rw [← pow_add, Nat.add_sub_cancel' hli]]
  field_simp

end

end AbsoluteGrothendieck.TiltCurvesLeaf
