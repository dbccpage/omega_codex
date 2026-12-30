import Mathlib
noncomputable section
open Polynomial
namespace PadicSections.G.LocalCurveModels
section D
variable {L : Type} [Field L] (W : ValuationSubring L) (Q : ℤ[X])

theorem LtL_V_mem {x : L} (hx : x ∈ W) : (Q.map (Int.castRingHom L)).eval x ∈ W := by
  have e : (Q.map (Int.castRingHom W)).map W.subtype = Q.map (Int.castRingHom L) := by
    rw [Polynomial.map_map]; congr 1
  have : (Q.map (Int.castRingHom L)).eval x = W.subtype ((Q.map (Int.castRingHom W)).eval ⟨x, hx⟩) := by
    rw [← e, Polynomial.eval_map, ← Polynomial.eval₂_at_apply]; rfl
  rw [this]; exact ((Q.map (Int.castRingHom W)).eval ⟨x, hx⟩).2

theorem LtL_V_lt (h0 : Q.coeff 0 = 0) {x : L} (hx : x ∈ W) (hv : W.valuation x < 1) :
    W.valuation ((Q.map (Int.castRingHom L)).eval x) < 1 := by
  have e : Q = X * Q.divX := by
    have := Q.X_mul_divX_add; rw [h0, map_zero, add_zero] at this; exact this.symm
  rw [e, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_X, Polynomial.eval_X, map_mul]
  have h1 := (W.valuation_le_one_iff _).2 (LtL_V_mem W Q.divX hx)
  exact (mul_le_of_le_one_right' h1).trans_lt hv

theorem LtL_V_root {x s : L} (hs : s ∈ W) (hv : W.valuation (x - s) < 1)
    (hQ : (Q.map (Int.castRingHom L)).eval s = 0) : W.valuation ((Q.map (Int.castRingHom L)).eval x) < 1 := by
  have hxs : x - s ∈ W := (W.valuation_le_one_iff _).1 hv.le
  have hx : x ∈ W := by simpa using W.add_mem _ _ hxs hs
  obtain ⟨y, hy⟩ := Polynomial.sub_dvd_eval_sub (⟨x, hx⟩ : W) ⟨s, hs⟩ (Q.map (Int.castRingHom W))
  have e : (Q.map (Int.castRingHom W)).map W.subtype = Q.map (Int.castRingHom L) := by
    rw [Polynomial.map_map]; congr 1
  have ev : ∀ z : W, (Q.map (Int.castRingHom L)).eval (z : L) = W.subtype ((Q.map (Int.castRingHom W)).eval z) := by
    intro z; rw [← e, Polynomial.eval_map, ← Polynomial.eval₂_at_apply]; rfl
  have key : (Q.map (Int.castRingHom L)).eval x = (x - s) * (y : L) := by
    have h2 := congrArg W.subtype hy
    rw [map_sub, map_mul, ← ev, ← ev] at h2
    simp only [hQ, sub_zero] at h2
    rw [h2]; rfl
  rw [key, map_mul]
  have h1 := W.valuation_le_one y
  exact (mul_le_of_le_one_right' h1).trans_lt hv

theorem LtL_V_big (hm : Q.Monic) (hd : 0 < Q.natDegree) {x : L} (hv : 1 < W.valuation x) :
    1 < W.valuation ((Q.map (Int.castRingHom L)).eval x) := by
  have hPm : (Q.map (Int.castRingHom L)).Monic := hm.map _
  have hPd : (Q.map (Int.castRingHom L)).natDegree = Q.natDegree := hm.natDegree_map _
  have hlead : (Q.map (Int.castRingHom L)).coeff Q.natDegree = 1 := by
    have := hPm.leadingCoeff; rwa [Polynomial.leadingCoeff, hPd] at this
  rw [Polynomial.eval_eq_sum_range, hPd, Finset.sum_range_succ, hlead, one_mul]
  have hx0 : x ≠ 0 := by rintro rfl; simp at hv
  have hrest : W.valuation (∑ j ∈ Finset.range Q.natDegree, (Q.map (Int.castRingHom L)).coeff j * x ^ j) <
      W.valuation (x ^ Q.natDegree) := by
    apply Valuation.map_sum_lt _ (by simp [hx0])
    intro j hj
    rw [map_mul, map_pow, map_pow]
    have hc : W.valuation ((Q.map (Int.castRingHom L)).coeff j) ≤ 1 := by
      rw [Polynomial.coeff_map]; exact (W.valuation_le_one_iff _).2 (intCast_mem W (Q.coeff j))
    calc W.valuation ((Q.map (Int.castRingHom L)).coeff j) * W.valuation x ^ j ≤ W.valuation x ^ j :=
          mul_le_of_le_one_left' hc
      _ < W.valuation x ^ Q.natDegree := pow_lt_pow_right₀ hv (Finset.mem_range.1 hj)
  rw [Valuation.map_add_eq_of_lt_right _ hrest, map_pow]
  exact one_lt_pow₀ hv hd.ne'
end D
end PadicSections.G.LocalCurveModels
