import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.PrincipalUnits.RootsOfUnityNearOne
namespace PadicSections.G.CyclicCoverCharacterSums

theorem padicComplex_norm_two_eq_one {l : ℕ} [Fact l.Prime] (hl : l ≠ 2) : ‖(2 : ℂ_[l])‖ = 1 := by
  have hp : l.Prime := Fact.out
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hl
  refine le_antisymm (by exact_mod_cast IsUltrametricDist.norm_natCast_le_one ℂ_[l] 2) ?_
  by_contra h
  push Not at h
  have e : (1 : ℂ_[l]) = 2 * ((k + 1 : ℕ) : ℂ_[l]) + -(l : ℂ_[l]) := by
    rw [congrArg (fun n : ℕ => (n : ℂ_[l])) hk]; push_cast; ring
  have := IsUltrametricDist.norm_add_le_max (2 * ((k + 1 : ℕ) : ℂ_[l])) (-(l : ℂ_[l]))
  rw [← e, norm_one, norm_neg, norm_mul] at this
  have h1 : ‖(2 : ℂ_[l])‖ * ‖((k + 1 : ℕ) : ℂ_[l])‖ < 1 :=
    calc _ ≤ ‖(2 : ℂ_[l])‖ * 1 := by gcongr; exact IsUltrametricDist.norm_natCast_le_one _ _
      _ < 1 := by rw [mul_one]; exact h
  exact absurd (this.trans_lt (max_lt h1 padicComplex_norm_prime_lt_one)) (lt_irrefl 1)

theorem trace_mul_self_fin_two {K : Type} [CommRing K] (A : Matrix (Fin 2) (Fin 2) K) :
    (A * A).trace = A.trace ^ 2 - 2 * A.det := by
  simp [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem trace_eq_det_mul_trace_inv_fin_two {K : Type} [Field K] (M : Matrix (Fin 2) (Fin 2) K) (h : M.det ≠ 0) :
    M.trace = M.det * M⁻¹.trace := by
  rw [Matrix.inv_def, Matrix.trace_smul, Matrix.adjugate_fin_two]
  simp [Matrix.trace_fin_two, Ring.inverse_eq_inv', smul_eq_mul]
  field_simp
  ring

theorem det_inv_eq_and_trace_sq_eq_key {K : Type} [Field K] (M : Matrix (Fin 2) (Fin 2) K) (θ c z s1 s2 : K)
    (h2 : (2 : K) ≠ 0) (hM : M.det ≠ 0) (hz : z ≠ 0) (h1 : M⁻¹.trace = z * s1) (hs : (M⁻¹ ^ 2).trace = z ^ 2 * s2)
    (hc : θ ^ 2 * M.det = c) :
    (s1 ^ 2 - s2) / 2 ≠ 0 ∧ M⁻¹.det = z ^ 2 * ((s1 ^ 2 - s2) / 2) ∧ (θ * M.trace) ^ 2 * ((s1 ^ 2 - s2) / 2) = c * s1 ^ 2 := by
  have hN : M⁻¹.det = z ^ 2 * ((s1 ^ 2 - s2) / 2) := by
    have t := trace_mul_self_fin_two M⁻¹
    rw [← sq, hs, h1] at t
    have t2 : 2 * M⁻¹.det = z ^ 2 * (s1 ^ 2 - s2) := by linear_combination t
    have h2' : (2 : K)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
    linear_combination (2 : K)⁻¹ * t2 - M⁻¹.det * h2'
  have hdet : M⁻¹.det * M.det = 1 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', inv_mul_cancel₀ hM]
  have hd : (s1 ^ 2 - s2) / 2 ≠ 0 := by
    intro h0; rw [hN, h0, mul_zero, zero_mul] at hdet; exact zero_ne_one hdet
  refine ⟨hd, hN, ?_⟩
  rw [trace_eq_det_mul_trace_inv_fin_two M hM, h1]
  have e : M.det * (z ^ 2 * ((s1 ^ 2 - s2) / 2)) = 1 := by rw [← hN, mul_comm]; exact hdet
  linear_combination (s1 ^ 2 * θ ^ 2 * M.det) * e + (s1 ^ 2) * hc

theorem norm_mul_sub_one_lt_one₃ {l : ℕ} [Fact l.Prime] (a b : ℂ_[l]) (ha : ‖a - 1‖ < 1) (hb : ‖b - 1‖ < 1) :
    ‖a * b - 1‖ < 1 := by
  have hna : ‖a‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (a - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le ha.le le_rfl)
  have e : a * b - 1 = a * (b - 1) + (a - 1) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ha)
  rw [norm_mul]
  calc ‖a‖ * ‖b - 1‖ ≤ 1 * ‖b - 1‖ := by gcongr
    _ < 1 := by rw [one_mul]; exact hb

theorem eq_of_sq_eq_sq_of_norm_sub_one_lt_one {l : ℕ} [Fact l.Prime] (hl : l ≠ 2) (θ w : ℂ_[l]) (hθ : ‖θ - 1‖ < 1) (hw : ‖w - 1‖ < 1)
    (h : θ ^ 2 = w ^ 2) : θ = w := by
  have h' : (θ - w) * (θ + w) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h' with h0 | h0
  · exact sub_eq_zero.1 h0
  · exfalso
    have e : (2 : ℂ_[l]) = -(θ - 1) + (-(w - 1) + (θ + w)) := by ring
    have := IsUltrametricDist.norm_add_le_max (-(θ - 1)) (-(w - 1) + (θ + w))
    rw [← e, padicComplex_norm_two_eq_one hl, norm_neg, h0, add_zero, norm_neg] at this
    exact absurd (this.trans_lt (max_lt hθ hw)) (lt_irrefl 1)

end PadicSections.G.CyclicCoverCharacterSums
