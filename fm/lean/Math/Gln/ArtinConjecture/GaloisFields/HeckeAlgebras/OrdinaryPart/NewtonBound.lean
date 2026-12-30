import Gln.ArtinConjecture.GaloisFields.Statements.LocalLemmas.PrincipalSeriesPairs
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f42
open ArtinGalois.ParahoricJacquetModule
open DworkFamily.St (Ql)
variable {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)

theorem one_lt_p : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

theorem val_zero : val ι 0 = 0 := by simp [val]

theorem val_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) : val ι (z * w) = val ι z + val ι w := by
  have hz' : ‖ι.symm z‖ ≠ 0 := by simpa using hz
  have hw' : ‖ι.symm w‖ ≠ 0 := by simpa using hw
  rw [val, val, val, map_mul, norm_mul, Real.logb_mul hz' hw']; ring

theorem val_pow (z : ℂ) (k : ℕ) : val ι (z ^ k) = k * val ι z := by
  rw [val, val, map_pow, norm_pow, Real.logb_pow]; ring

theorem val_inv (z : ℂ) : val ι z⁻¹ = -val ι z := by
  rw [val, val, map_inv₀, norm_inv, Real.logb_inv]

theorem val_div {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) : val ι (z / w) = val ι z - val ι w := by
  rw [div_eq_mul_inv, val_mul ι hz (inv_ne_zero hw), val_inv]; ring

theorem val_sqrt (q : ℕ) : val ι ((Real.sqrt (q : ℝ) : ℝ) : ℂ) = val ι (q : ℂ) / 2 := by
  have e : ((Real.sqrt (q : ℝ) : ℝ) : ℂ) ^ 2 = (q : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; simp
  have := val_pow ι ((Real.sqrt (q : ℝ) : ℝ) : ℂ) 2
  rw [e] at this
  rw [this]; push_cast; ring

theorem norm_lt_of_val {z w : ℂ} (hw : w ≠ 0) (h : z ≠ 0 → val ι w < val ι z) : ‖ι.symm z‖ < ‖ι.symm w‖ := by
  have hw' : 0 < ‖ι.symm w‖ := by simpa using hw
  by_cases hz : z = 0
  · simpa [hz] using hw'
  have hz' : 0 < ‖ι.symm z‖ := by simpa using hz
  have := h hz
  simp only [val, neg_lt_neg_iff] at this
  exact (Real.logb_lt_logb_iff one_lt_p hz' hw').1 this

theorem newton {m : ℕ} (A : Fin m → ℂ) (hne : ∀ k, A k ≠ 0) (S : ℕ → ℝ) (t : ℝ) (h0 : S 0 = 0)
    (hS : ∀ j < m, S m - S j ≤ (m - j : ℝ) * t)
    (hj : ∀ j, 1 ≤ j → j ≤ m → (Finset.univ.val.map A).esymm j ≠ 0 → S j ≤ val ι ((Finset.univ.val.map A).esymm j))
    (hm : val ι ((Finset.univ.val.map A).esymm m) = S m) (k : Fin m) : val ι (A k) ≤ t := by
  by_contra hk
  push_neg at hk
  set a := val ι (A k)
  set s := Finset.univ.val.map A
  have hcard : s.card = m := by simp [s]
  have hem : s.esymm m ≠ 0 := by
    intro h
    have e : s.esymm s.card = s.prod := by simp [Multiset.esymm]
    rw [hcard, h] at e
    exact Multiset.prod_ne_zero (by simp only [s, Multiset.mem_map, not_exists, not_and]; exact fun i _ => hne i) e.symm
  have h1 : ∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ j * (s.esymm j * A k ^ (m - j)) = 0 := by
    have := congrArg (Polynomial.eval (A k)) (Multiset.prod_X_sub_X_eq_sum_esymm s)
    rw [Polynomial.eval_multiset_prod, hcard, Polynomial.eval_finset_sum] at this
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_X] at this
    rw [← this]
    apply Multiset.prod_eq_zero
    simp only [Multiset.map_map, Multiset.mem_map, Function.comp_apply, s]
    exact ⟨k, Finset.mem_univ_val k, by simp⟩
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at h1
  have hterm : ∀ j ∈ Finset.range m, ‖ι.symm ((-1 : ℂ) ^ j * (s.esymm j * A k ^ (m - j)))‖ < ‖ι.symm (s.esymm m)‖ := by
    intro j hj'
    rw [Finset.mem_range] at hj'
    refine norm_lt_of_val ι hem fun hz => ?_
    have hs : s.esymm j ≠ 0 := fun h => hz (by simp [h])
    have hp : A k ^ (m - j) ≠ 0 := pow_ne_zero _ (hne k)
    rw [val_mul ι (pow_ne_zero _ (by norm_num)) (mul_ne_zero hs hp), val_mul ι hs hp, val_pow ι (A k), val_pow, hm,
      show val ι (-1 : ℂ) = 0 by simp [val], mul_zero, zero_add, Nat.cast_sub hj'.le]
    have : S j ≤ val ι (s.esymm j) := by
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · simp [Multiset.esymm, val, h0]
      · exact hj j hpos hj'.le hs
    have h2 := hS j hj'
    have : ((m : ℝ) - j) * t < ((m : ℝ) - j) * a := mul_lt_mul_of_pos_left hk (by
      have : (j : ℝ) < m := by exact_mod_cast hj'
      linarith)
    linarith
  rcases (Finset.range m).eq_empty_or_nonempty with he | hne'
  · have : m = 0 := by simpa using he
    subst this; exact k.elim0
  obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finset_sum_le (Finset.range m)
    (fun j => ι.symm ((-1 : ℂ) ^ j * (s.esymm j * A k ^ (m - j))))
  have := hterm i (hi hne')
  rw [← map_sum, eq_neg_of_add_eq_zero_left h1, map_neg, norm_neg, map_mul, map_pow, map_neg, map_one, norm_mul, norm_pow,
    norm_neg, norm_one, one_pow, one_mul] at hle
  linarith
end ArtinGaloisProofs.f42
