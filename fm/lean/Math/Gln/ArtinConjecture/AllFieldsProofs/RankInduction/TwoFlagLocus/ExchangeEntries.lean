import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.ExchangeMatrix
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus.LocusNewCoordinate
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂
open scoped Classical
variable {n : ℕ} {R : Type} [CommRing R] {c m : ℕ}

theorem minor_transpose (t : Fin n → R) (j : Fin n) (y : Mat n R) : minor t j y.transpose = minor t j y := by
  obtain ⟨D, _, _, f, s, hs, rfl, -, H⟩ := exists_generic t
  obtain ⟨⟨y₀, _⟩, hy⟩ := H ⟨y, 0⟩
  have hy' : y₀.map f = y := congrArg El.y hy
  rw [← hy', ← Matrix.transpose_map, ← map_minor, ← map_minor]
  congr 1
  let P : {i : Fin (n + 1) // j.1 < i.1} → D := fun i => ∏ l : Fin n, if l.1 < i.1.1 then s l else 1
  have hP : ∀ i, P i ≠ 0 := fun i => Finset.prod_ne_zero_iff.2 fun l _ => by split_ifs <;> simp [hs]
  have key : Matrix.diagonal P * (Gal.blk s j y₀).transpose = Gal.blk s j y₀.transpose * Matrix.diagonal P := by
    ext i k
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply, Gal.blk, Matrix.of_apply, toMat_apply]
    have : P i * wt s k.1 i.1 = wt s i.1 k.1 * P k := by
      simp only [P, wt, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      split_ifs <;> first | ring1 | omega
    linear_combination y₀ k.1 i.1 * this
  have := congrArg Matrix.det key
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at this
  have := mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun i _ => hP i) ((mul_comm _ _).trans this)
  exact this.symm

theorem minor_of_tri (t : Fin n → R) {b : Bool} {y : Mat n R} (hy : ∀ i k, Out b i k → triangleWeight b t i k * y i k = 0) (j : Fin n) :
    minor t j y = ∏ i : {i : Fin (n + 1) // j.1 < i.1}, y i.1 i.1 := by
  have key : ∀ z : Mat n R, (∀ i k : Fin (n + 1), k < i → wt t i k * z i k = 0) →
      minor t j z = ∏ i : {i : Fin (n + 1) // j.1 < i.1}, z i.1 i.1 := fun z hz => by
    rw [minor, Matrix.det_of_isUpperTriangular (fun i k hik => ?_)]
    · simp [Gal.blk, toMat_apply]
    · simpa [Gal.blk, toMat_apply] using hz i.1 k.1 hik
  cases b
  · rw [← minor_transpose, key y.transpose fun i k h => ?_]
    · simp
    · simpa [triangleWeight] using hy k i (out_f.2 h)
  · exact key y fun i k h => by simpa [triangleWeight] using hy i k (out_t.2 h)

def rel (c m : ℕ) (u : R) (y : Mat n R) (i k : Fin (n + 1)) : R := y (exchangeIntervalsFin c m i) (exchangeIntervalsFin c m k) - y i k - u * y i (exchangeIntervalsFin c m k)

theorem entryWeight_dvd_exchangeScalar (b : Bool) (ζ : R) (t : Fin n → R) {i k : Fin (n + 1)} (hi : c ≤ i.1 ∧ i.1 ≤ c + 2 * m + 1)
    (hk : c ≤ k.1 ∧ k.1 ≤ c + 2 * m + 1) : triangleWeight b t i k ∣ xU c m ζ t := by
  refine Dvd.dvd.mul_left ?_ ζ
  cases b
  · exact ⟨_, (wt_split t hi.1 hk.2).symm⟩
  · exact ⟨_, (wt_split t hk.1 hi.2).symm⟩
section
variable (h : c + 2 * m + 1 ≤ n) {b : Bool} {ζ : R} {t : Fin n → R} {g : El n R} (hg : g.y ∈ tri n R b)
include h hg

variable (hr : ∀ i k, InExchangeInterval c m b i → InExchangeInterval c m b k → rel c m (xU c m ζ t) g.y i k = 0)
include hr

theorem turn_diag (i : Fin (n + 1)) : (unipotentConj t (1 + xN c m b ζ t) g).y i i = g.y (exchangeIntervalsFin c m i) (exchangeIntervalsFin c m i) := by
  have e := entryWeight_mul_unipotentConj h b ζ t g hg i i
  rw [entryWeight_of_not_out t (not_out_self b i), one_mul] at e
  rw [e]
  by_cases a : InExchangeInterval c m b i
  · have := hr i i a a
    simp only [if_pos a, if_neg (not_in_both a), rel] at *
    linear_combination -this
  by_cases a' : InExchangeInterval c m (!b) i
  · have := hr _ _ ((in_exchangeIntervalsFin_iff h b i).2 a') ((in_exchangeIntervalsFin_iff h b i).2 a')
    simp only [if_pos a', if_neg a, rel, exchange_exchange_eq_self h] at *
    linear_combination this
  · have : exchangeIntervalsFin c m i = i := Fin.ext (by
      have := exchange_val_cases h i
      cases b <;> simp only [in_t, in_f, Bool.not_true, Bool.not_false] at a a' <;> omega)
    simp [a, a', this]

variable (hc : c = 0) (hn : n ≤ 2 * m + 1)
include hc hn

theorem entryWeight_mul_unipotentConj_eq_zero {i k : Fin (n + 1)} (o : Out b i k) : triangleWeight b t i k * (unipotentConj t (1 + xN c m b ζ t) g).y i k = 0 := by
  have si := exchange_val_cases h i
  have sk := exchange_val_cases h k
  have z : g.y i k = 0 := hg _ _ o
  rw [entryWeight_mul_unipotentConj h b ζ t g hg i k, z]
  by_cases a : InExchangeInterval c m b k <;> by_cases a' : InExchangeInterval c m (!b) i
  · have := hr _ _ ((in_exchangeIntervalsFin_iff h b i).2 a') a
    simp only [if_pos a, if_pos a', rel, exchange_exchange_eq_self h] at *
    linear_combination xU c m ζ t * this
  · have a'' : InExchangeInterval c m b i := by cases b <;> simp only [in_t, in_f, Bool.not_true, Bool.not_false] at a' ⊢ <;> omega
    have := hr _ _ a'' a
    have z' : g.y (exchangeIntervalsFin c m i) (exchangeIntervalsFin c m k) = 0 := hg _ _ (by cases b <;> simp only [in_t, in_f, out_t, out_f] at a a'' o ⊢ <;> omega)
    simp only [if_pos a, if_neg a', rel, z, z'] at *
    linear_combination -this
  · have a'' : InExchangeInterval c m (!b) k := by cases b <;> simp only [in_t, in_f, Bool.not_true, Bool.not_false] at a ⊢ <;> omega
    have := hr _ _ ((in_exchangeIntervalsFin_iff h b i).2 a') ((in_exchangeIntervalsFin_iff h b k).2 a'')
    have z' : g.y (exchangeIntervalsFin c m i) (exchangeIntervalsFin c m k) = 0 := hg _ _ (by
      cases b <;> simp only [in_t, in_f, out_t, out_f, Bool.not_true, Bool.not_false] at a' a'' o ⊢ <;> omega)
    simp only [if_neg a, if_pos a', rel, z, z', exchange_exchange_eq_self h] at *
    linear_combination this
  · exfalso
    cases b <;> simp only [in_t, in_f, out_t, out_f, Bool.not_true, Bool.not_false] at a a' o <;> omega

theorem turn_tri {i k : Fin (n + 1)} (o : Out b i k) : xU c m ζ t * (unipotentConj t (1 + xN c m b ζ t) g).y i k = 0 := by
  obtain ⟨w, hw⟩ := entryWeight_dvd_exchangeScalar (c := c) (m := m) b ζ t (i := i) (k := k) (by omega) (by omega)
  rw [hw]
  linear_combination w * entryWeight_mul_unipotentConj_eq_zero h hg hr hc hn o

theorem turn_e (d : ∀ i, g.y i i = 1) (j : Fin n) (e : g.e j = 0) : xU c m ζ t * (unipotentConj t (1 + xN c m b ζ t) g).e j = 0 := by
  have a := congrFun ((isUni_xN h b ζ t).a_unipotentConj t g) j
  simp only [El.a, minor_tri t hg, minor_of_tri t (fun i k o => entryWeight_mul_unipotentConj_eq_zero h hg hr hc hn o), turn_diag h hg hr, d, e,
    Finset.prod_const_one] at a
  obtain ⟨w, hw⟩ : t j ∣ xU c m ζ t := Dvd.dvd.mul_left (Finset.dvd_prod_of_mem t (by simp; omega)) ζ
  rw [hw]
  linear_combination -w * a
end

end ArtinAllFieldsProofs.TwoFlagLocus.LocusNewCoordinate
